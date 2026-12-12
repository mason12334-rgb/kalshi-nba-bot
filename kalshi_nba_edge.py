#!/usr/bin/env python3
"""
kalshi_nba_edge.py
==================
Scans Kalshi NBA game-spread and player-prop markets (points, rebounds,
assists, threes) and flags contracts whose Kalshi ask price is BELOW a fair
probability derived from sportsbook consensus (vig removed), after Kalshi fees.

How "undervalued" is decided
----------------------------
1. Pull every open Kalshi market in the NBA spread / prop series (public API,
   no key needed).
2. Pull sportsbook odds for the same games from The Odds API (free key at
   https://the-odds-api.com, 500 credits/month on the free tier).
3. For each book, remove the vig from the over/under (or spread) pair, then
   average across books (sharper books weighted more).
4. Kalshi often lists ladders (10+, 15+, 20+ ...) and alternate spreads that
   don't match the book line, so the script fits a simple distribution
   (normal for game margin, mean-scaled normal for player stats) to the book
   line and reads off the probability at Kalshi's exact line. "gap" in the
   output says how far Kalshi's line is from the book line: gap 0 means a
   direct, model-free comparison; bigger gaps lean more on the model.
5. EV per $1 contract = fair_prob - ask - fee. Anything above --min-edge ROI
   is reported, best first, and saved to CSV.

Injury check
------------
Every run also pulls injury status from two sources:
  * ESPN's injury feed (JSON, picks up beat-reporter news fast)
  * the NBA's official injury report PDF (published every 15 min; needs
    pip install pypdf, otherwise it's skipped with a note)
Status is saved between runs, so each run reports what CHANGED since the last.
Prop rows get an inj column (OUT / D / Q / P / DTD); players ruled OUT are
pulled from the edge list and shown separately if Kalshi still lists them.

Watch mode (the speed play)
---------------------------
    python3 kalshi_nba_edge.py --watch 30
polls injuries + Kalshi prices every 30 s. The moment a status changes for a
player in a game Kalshi lists, it prints an alert with every Kalshi market for
that player, his teammates and the game spread, plus whether Kalshi's price
has moved since before the news. Add --ntfy my-secret-topic to get the
alert as a phone push (install the free ntfy app, subscribe to that topic).
Watch mode needs no Odds API key; with a key it also re-prices the affected
game against the books (about 5 credits per alert).

Usage
-----
    export ODDS_API_KEY=your_key_here
    python3 kalshi_nba_edge.py                  # scan everything
    python3 kalshi_nba_edge.py --markets spread points --min-edge 0.04
    python3 kalshi_nba_edge.py --watch 30 --ntfy my-topic
    python3 kalshi_nba_edge.py --list-series    # show Kalshi NBA series tickers
    python3 kalshi_nba_edge.py --demo           # offline run on sample data

Requires only Python 3.9+. Optional: pip install pypdf for the official
NBA injury report.
"""

import argparse
import csv
import io
import itertools
import json
import math
import os
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from statistics import NormalDist, median
from zoneinfo import ZoneInfo

KALSHI = "https://api.elections.kalshi.com/trade-api/v2"
ODDS = "https://api.the-odds-api.com/v4"
ET = ZoneInfo("America/New_York")
N = NormalDist()

# Kalshi series tickers (auto-discovery below can override these).
KALSHI_SERIES = {
    "spread": "KXNBASPREAD",
    "moneyline": "KXNBAGAME",
    "points": "KXNBAPTS",
    "rebounds": "KXNBAREB",
    "assists": "KXNBAAST",
    "threes": "KXNBA3PT",
}
DISCOVERY_WORDS = {
    "rebounds": ["rebound"],
    "assists": ["assist"],
    "threes": ["three", "3-point", "3pt", "threes"],
    "points": ["player points"],
}
ODDS_MARKET = {
    "spread": "spreads",
    "moneyline": "h2h",
    "points": "player_points",
    "rebounds": "player_rebounds",
    "assists": "player_assists",
    "threes": "player_threes",
}
# sd(stat) ~= k * sqrt(mean). Rough NBA game-to-game dispersion.
STAT_SD_K = {"points": 1.35, "rebounds": 1.10, "assists": 1.10, "threes": 1.05}
BOOK_WEIGHT = {"pinnacle": 3.0, "circasports": 2.0, "betonlineag": 1.5, "lowvig": 1.5}

TEAMS = {
    "Atlanta Hawks": ["ATL"], "Boston Celtics": ["BOS"], "Brooklyn Nets": ["BKN", "BRK"],
    "Charlotte Hornets": ["CHA", "CHO"], "Chicago Bulls": ["CHI"], "Cleveland Cavaliers": ["CLE"],
    "Dallas Mavericks": ["DAL"], "Denver Nuggets": ["DEN"], "Detroit Pistons": ["DET"],
    "Golden State Warriors": ["GSW", "GS"], "Houston Rockets": ["HOU"], "Indiana Pacers": ["IND"],
    "Los Angeles Clippers": ["LAC"], "Los Angeles Lakers": ["LAL"], "Memphis Grizzlies": ["MEM"],
    "Miami Heat": ["MIA"], "Milwaukee Bucks": ["MIL"], "Minnesota Timberwolves": ["MIN"],
    "New Orleans Pelicans": ["NOP", "NO"], "New York Knicks": ["NYK", "NY"],
    "Oklahoma City Thunder": ["OKC"], "Orlando Magic": ["ORL"], "Philadelphia 76ers": ["PHI"],
    "Phoenix Suns": ["PHX", "PHO"], "Portland Trail Blazers": ["POR"], "Sacramento Kings": ["SAC"],
    "San Antonio Spurs": ["SAS", "SA"], "Toronto Raptors": ["TOR"], "Utah Jazz": ["UTA", "UTAH"],
    "Washington Wizards": ["WAS", "WSH"],
}
CODE_TO_TEAM = {c: t for t, codes in TEAMS.items() for c in codes}
MONTHS = {m: i for i, m in enumerate(
    ["JAN", "FEB", "MAR", "APR", "MAY", "JUN", "JUL", "AUG", "SEP", "OCT", "NOV", "DEC"], 1)}


# --------------------------------------------------------------------------- utils
def http_get(url, params=None, retries=3, accept="application/json", data=None, headers=None):
    if params:
        url = url + "?" + urllib.parse.urlencode({k: v for k, v in params.items() if v is not None})
    h = {"User-Agent": "Mozilla/5.0 (kalshi-nba-edge/1.1)", "Accept": accept}
    h.update(headers or {})
    req = urllib.request.Request(url, headers=h, data=data)
    for attempt in range(retries):
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                return r.read(), dict(r.headers)
        except urllib.error.HTTPError as e:
            if e.code in (429, 500, 502, 503) and attempt < retries - 1:
                time.sleep(2 * (attempt + 1))
                continue
            body = e.read().decode(errors="replace")[:300]
            raise RuntimeError(f"HTTP {e.code} for {url.split('?')[0]}: {body}") from None
        except (urllib.error.URLError, TimeoutError) as e:
            if attempt < retries - 1:
                time.sleep(2)
                continue
            raise RuntimeError(f"Network error for {url.split('?')[0]}: {getattr(e, 'reason', e)}") from None


def http_json(url, params=None, retries=3):
    b, h = http_get(url, params, retries)
    return json.loads(b.decode()), h


def num(x):
    if x is None or x == "":
        return None
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def norm_name(s):
    s = unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode().lower()
    s = re.sub(r"[^a-z ]", " ", s)
    s = re.sub(r"\b(jr|sr|ii|iii|iv|v)\b", " ", s)
    return " ".join(s.split())


def american_to_prob(a):
    a = float(a)
    return 100 / (a + 100) if a > 0 else -a / (-a + 100)


def devig(p1, p2):
    t = p1 + p2
    return (p1 / t, p2 / t) if t > 0 else (None, None)


def wavg(pairs):
    tw = sum(w for _, w in pairs)
    return sum(v * w for v, w in pairs) / tw if tw else None


# ------------------------------------------------------------------ Kalshi side
def kalshi_markets(series):
    out, cursor = [], None
    while True:
        data, _ = http_json(f"{KALSHI}/markets", {"series_ticker": series, "status": "open",
                                                   "limit": 1000, "cursor": cursor})
        out.extend(data.get("markets", []))
        cursor = data.get("cursor")
        if not cursor:
            return out


def discover_series(verbose=False):
    """Find NBA single-game series tickers from Kalshi's series list."""
    try:
        data, _ = http_json(f"{KALSHI}/series", {"category": "Sports"})
    except RuntimeError as e:
        if verbose:
            print(f"  (series discovery failed: {e})")
        return []
    return [s for s in data.get("series", []) if str(s.get("ticker", "")).upper().startswith("KXNBA")]


def apply_discovery(series_list):
    found = {}
    for s in series_list:
        t, title = s["ticker"].upper(), (s.get("title") or "").lower()
        if any(b in title for b in ("protected", "series", "season", "leader", "finals", "every game",
                                    "first", "quarter", "half", "combo", "draft", "wnba")):
            continue
        for stat, words in DISCOVERY_WORDS.items():
            if any(w in title for w in words) and stat not in found:
                found[stat] = t
    for stat, t in found.items():
        if KALSHI_SERIES[stat] not in {x["ticker"].upper() for x in series_list}:  # keep defaults that exist
            KALSHI_SERIES[stat] = t


def kalshi_price(m, side):
    d = num(m.get(f"{side}_ask_dollars"))
    if d is None:
        c = num(m.get(f"{side}_ask"))
        d = c / 100 if c is not None else None
    return d if d is not None and 0 < d < 1 else None


def parse_event(event_ticker):
    """KXNBASPREAD-26DEC09LALOKC -> (date, 'LALOKC')"""
    part = event_ticker.split("-")[1] if "-" in event_ticker else event_ticker
    m = re.match(r"^(\d{2})([A-Z]{3})(\d{2})([A-Z]+)$", part.upper())
    if not m or m.group(2) not in MONTHS:
        return None, None
    d = datetime(2000 + int(m.group(1)), MONTHS[m.group(2)], int(m.group(3))).date()
    return d, m.group(4)


def parse_spread_market(m, game):
    """Return (team_full_name, K) meaning 'team wins by more than K'."""
    team = None
    suf = re.search(r"-([A-Z]+)\d*$", m.get("ticker", "").upper())
    if suf and suf.group(1) in CODE_TO_TEAM and CODE_TO_TEAM[suf.group(1)] in (game["home"], game["away"]):
        team = CODE_TO_TEAM[suf.group(1)]
    text = m.get("yes_sub_title") or m.get("subtitle") or m.get("title") or ""
    if team is None:
        tl = text.lower()
        for t in (game["home"], game["away"]):
            city, nick = t.rsplit(" ", 1)
            if nick.lower() in tl or (city.lower() in tl and "los angeles" not in city.lower()):
                team = t
        if team is None and "los angeles" in tl:  # 'Los Angeles L' / 'Los Angeles C'
            for t in (game["home"], game["away"]):
                if t.startswith("Los Angeles") and re.search(r"los angeles " + t.split()[-1][0].lower() + r"\b", tl):
                    team = t
    k = num(m.get("floor_strike"))
    if k is None:
        mm = re.search(r"over\s+([\d.]+)", text, re.I)
        k = float(mm.group(1)) if mm else None
    return team, k


def parse_prop_market(m):
    """Return (player_name, k) meaning 'player records k or more'."""
    text = m.get("yes_sub_title") or m.get("subtitle") or m.get("title") or ""
    mm = re.match(r"^\s*(?:Yes\s*·\s*)?(.+?):\s*(\d+)\+", text)
    if mm:
        return mm.group(1).strip(), int(mm.group(2))
    mm = re.search(r"Will (.+?) record (?:at least |over )?([\d.]+)", m.get("title") or "")
    fs = num(m.get("floor_strike"))
    if mm:
        name = mm.group(1)
        if fs is not None:
            st = (m.get("strike_type") or "").lower()
            k = math.floor(fs) + 1 if st == "greater" else math.ceil(fs)
            return name, k
        v = float(mm.group(2))
        return name, math.ceil(v) if v != int(v) else int(v)
    return None, None


# --------------------------------------------------------------- odds side
def odds_events(key):
    data, _ = http_json(f"{ODDS}/sports/basketball_nba/events", {"apiKey": key})
    return data


def odds_for_event(key, event_id, markets, regions, bookmakers):
    data, hdr = http_json(f"{ODDS}/sports/basketball_nba/events/{event_id}/odds",
                          {"apiKey": key, "regions": regions, "markets": ",".join(markets),
                           "oddsFormat": "american", "bookmakers": bookmakers})
    remaining = hdr.get("x-requests-remaining") or hdr.get("X-Requests-Remaining")
    return data, remaining


def match_game(event_ticker, games):
    d, codes = parse_event(event_ticker)
    if not d:
        return None
    for g in games:
        if g["date"] != d:
            continue
        ha, aa = TEAMS.get(g["home"], []), TEAMS.get(g["away"], [])
        combos = {a + h for a in aa for h in ha} | {h + a for a in aa for h in ha}
        if codes in combos:
            return g
    return None


# --------------------------------------------------------------- injuries
ESPN = "https://site.api.espn.com/apis/site/v2/sports/basketball/nba"
ESPN_ABBR = {"Golden State Warriors": "gs", "New York Knicks": "ny", "San Antonio Spurs": "sa",
             "New Orleans Pelicans": "no", "Utah Jazz": "utah", "Washington Wizards": "wsh",
             "Brooklyn Nets": "bkn", "Phoenix Suns": "phx", "Charlotte Hornets": "cha"}
STATE_FILE = ".kalshi_nba_injury_state.json"
SHORT = {"out": "OUT", "doubtful": "D", "questionable": "Q", "probable": "P",
         "available": "AVL", "day-to-day": "DTD", "game time decision": "GTD", "suspension": "OUT"}
_roster_cache = {}


INJURY_WORDS = {"OUT": "OUT", "D": "Doubtful", "Q": "Questionable", "P": "Probable", "AVL": "Available",
                "DTD": "Day-to-day", "GTD": "Game-time decision"}


def injury_word(s):
    """Plain-English status for phone alerts."""
    if not s or s == "not listed" or str(s).startswith("cleared"):
        return "Available" if s and str(s).startswith("cleared") else "not listed"
    return INJURY_WORDS.get(short_status(s), s)


def short_status(s):
    if not s:
        return ""
    s = s.strip().lower()
    return SHORT.get(s, s.upper()[:4])


def canon_team(name):
    if not name:
        return None
    if name in TEAMS:
        return name
    n = name.replace("LA ", "Los Angeles ").strip()
    if n in TEAMS:
        return n
    last = name.split()[-1].lower()
    for t in TEAMS:
        if t.lower().endswith(last):
            return t
    return None


def espn_injuries():
    data, _ = http_json(f"{ESPN}/injuries")
    out = {}
    for team in data.get("injuries", []):
        tname = canon_team(team.get("displayName") or "")
        for inj in team.get("injuries", []):
            a = inj.get("athlete") or {}
            name = a.get("displayName") or a.get("fullName")
            if not name:
                continue
            t = tname or canon_team(((a.get("team") or {}).get("displayName")) or "")
            status = inj.get("status") or (inj.get("type") or {}).get("description") or ""
            out[norm_name(name)] = {"name": name, "team": t, "status": status,
                                    "note": (inj.get("shortComment") or "")[:220]}
    return out


_TEAM_RE = re.compile("|".join(re.escape(t) for t in sorted(TEAMS, key=len, reverse=True)))
_WORD = r"[A-Z][A-Za-z'\.\-]+"
_PLAYER_RE = re.compile(rf"({_WORD}(?: {_WORD}){{0,2}}), ({_WORD}(?: {_WORD})?)\s+"
                        r"(Out|Doubtful|Questionable|Probable|Available)\b")


def parse_official_text(text):
    out, team = {}, None
    for line in text.splitlines():
        # split the line at team names so the matchup prefix can't bleed into a player name
        parts = _TEAM_RE.split(line)
        teams = _TEAM_RE.findall(line)
        for i, seg in enumerate(parts):
            if i > 0:
                team = teams[i - 1]
            for m in _PLAYER_RE.finditer(seg):
                last, first, status = m.groups()
                name = f"{first} {last}"
                out[norm_name(name)] = {"name": name, "team": team, "status": status, "note": ""}
    return out


def official_injuries():
    try:
        from pypdf import PdfReader
    except ImportError:
        return None, "official report skipped (pip install pypdf to enable)"
    now = datetime.now(ET)
    slot = now.replace(minute=now.minute - now.minute % 15, second=0, microsecond=0)
    for i in range(16):
        t = slot - timedelta(minutes=15 * i)
        url = ("https://ak-static.cms.nba.com/referee/injury/"
               f"Injury-Report_{t:%Y-%m-%d}_{t:%I_%M%p}.pdf")
        try:
            b, _ = http_get(url, retries=1, accept="application/pdf")
        except RuntimeError:
            continue
        try:
            reader = PdfReader(io.BytesIO(b))
            text = "\n".join(p.extract_text() or "" for p in reader.pages)
        except Exception as e:  # noqa: BLE001
            return None, f"official report unreadable: {e}"
        return parse_official_text(text), f"official report {t:%I:%M %p} ET"
    return None, "official report not found for the last 4 hours"


def snapshot_injuries(verbose=True):
    snap = {"time": datetime.now(timezone.utc).isoformat(), "espn": None, "official": None}
    try:
        snap["espn"] = espn_injuries()
    except RuntimeError as e:
        if verbose:
            print(f"  ! ESPN injuries: {e}")
    off, msg = official_injuries()
    snap["official"] = off
    snap["official_msg"] = msg
    return snap


def load_state():
    try:
        with open(STATE_FILE) as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def save_state(snap=None, changes_log=None, **extra):
    """Merge into the state file (injury snapshot, change log, prices, alert history)."""
    st = load_state() or {}
    if snap is not None:
        st.update({k: v for k, v in snap.items() if k in ("time", "espn", "official", "official_msg")})
    if changes_log is not None:
        st["changes"] = changes_log[-300:]
    st.update(extra)
    try:
        with open(STATE_FILE, "w") as f:
            json.dump(st, f)
    except OSError:
        pass


def diff_injuries(prev, cur):
    """List of status changes between two snapshots, per source."""
    if not prev:
        return []
    changes = []
    for src in ("espn", "official"):
        p, c = prev.get(src), cur.get(src)
        if p is None or c is None:
            continue
        for k in set(p) | set(c):
            old = (p.get(k) or {}).get("status")
            new = (c.get(k) or {}).get("status")
            if old == new:
                continue
            if new is None and src == "official":
                continue  # players drop off the PDF once their game is played
            info = c.get(k) or p.get(k)
            changes.append({"time": cur["time"], "src": src, "key": k, "name": info["name"],
                            "team": info.get("team"), "old": old or "not listed",
                            "new": new or "cleared (off report)", "note": info.get("note", "")})
    return changes


def merged_status(snap, key):
    """'Q' / 'OUT' / 'Q·OUT' (official·ESPN when they disagree)."""
    o = short_status(((snap.get("official") or {}).get(key) or {}).get("status"))
    e = short_status(((snap.get("espn") or {}).get(key) or {}).get("status"))
    if o and e and o != e:
        return f"{o}·{e}"
    return o or e


def is_out(snap, key):
    return "OUT" in merged_status(snap, key).split("·")


def espn_roster(team):
    if team in _roster_cache:
        return _roster_cache[team]
    names = set()
    try:
        data, _ = http_json(f"{ESPN}/teams/{ESPN_ABBR.get(team, TEAMS[team][0].lower())}/roster")
        for a in data.get("athletes", []):
            for x in (a.get("items") if isinstance(a.get("items"), list) else [a]):
                n = x.get("displayName") or x.get("fullName")
                if n:
                    names.add(norm_name(n))
    except RuntimeError:
        pass
    _roster_cache[team] = names
    return names


def notify(topic, title, body):
    """Phone push via ntfy. Logs ntfy's reply so a silent failure shows up in the run log."""
    if not topic:
        print(f"  ! ntfy push skipped (no topic set): {title}")
        return False
    try:
        b, _ = http_get(f"https://ntfy.sh/{urllib.parse.quote(topic)}", retries=2, accept="*/*",
                        data=body.encode("utf-8")[:3900],
                        headers={"Title": title.encode("ascii", "ignore").decode(),
                                 "Priority": "high", "Tags": "basketball",
                                 "Content-Type": "text/plain; charset=utf-8"})
        reply = json.loads(b.decode() or "{}")
        print(f"  ntfy ok: id={reply.get('id')} event={reply.get('event')} title={title!r}")
        return True
    except (RuntimeError, ValueError) as e:
        print(f"  ! ntfy push failed: {e}")
        return False


# --------------------------------------------------------------- fair models
def spread_model(odds_event, sd):
    """Weighted mean of home-team margin implied by each book's spread pair."""
    home, away = odds_event["home_team"], odds_event["away_team"]
    means, pts = [], []
    for b in odds_event.get("bookmakers", []):
        for mk in b.get("markets", []):
            if mk["key"] != "spreads":
                continue
            o = {x["name"]: x for x in mk["outcomes"]}
            if home not in o or away not in o or o[home].get("point") is None:
                continue
            ph, _ = devig(american_to_prob(o[home]["price"]), american_to_prob(o[away]["price"]))
            ph = min(max(ph, 0.01), 0.99)
            point = float(o[home]["point"])
            means.append((-point + sd * N.inv_cdf(ph), BOOK_WEIGHT.get(b["key"], 1.0)))
            pts.append(point)
    if not means:
        return None
    return {"mean_home": wavg(means), "home_point": median(pts), "books": len(means)}


def ml_model(odds_event):
    """Weighted, vig-free chance the home team wins, from each book's moneyline pair."""
    home, away = odds_event["home_team"], odds_event["away_team"]
    probs = []
    for b in odds_event.get("bookmakers", []):
        for mk in b.get("markets", []):
            if mk["key"] != "h2h":
                continue
            o = {x["name"]: x for x in mk["outcomes"]}
            if home in o and away in o:
                ph, _ = devig(american_to_prob(o[home]["price"]), american_to_prob(o[away]["price"]))
                probs.append((ph, BOOK_WEIGHT.get(b["key"], 1.0)))
    return {"p_home": wavg(probs), "books": len(probs)} if probs else None


def prob_spread(model, team, home, K, sd):
    mu = model["mean_home"] if team == home else -model["mean_home"]
    return 1 - N.cdf((K - mu) / sd)


def stat_sd(mu, stat):
    return max(0.8, STAT_SD_K[stat] * math.sqrt(max(mu, 0.01)))


def solve_mean(L, p_over, stat):
    lo, hi = 0.01, 90.0
    for _ in range(60):
        mid = (lo + hi) / 2
        p = 1 - N.cdf((L - mid) / stat_sd(mid, stat))
        lo, hi = (mid, hi) if p < p_over else (lo, mid)
    return (lo + hi) / 2


def prop_models(odds_event, stat):
    """{norm_player: {'mu', 'line', 'books', 'name'}} from each book's O/U pair."""
    acc = {}
    mkey = ODDS_MARKET[stat]
    for b in odds_event.get("bookmakers", []):
        for mk in b.get("markets", []):
            if mk["key"] != mkey:
                continue
            pairs = {}
            for x in mk["outcomes"]:
                player, side, pt = x.get("description"), x.get("name"), x.get("point")
                if not player or pt is None:
                    continue
                pairs.setdefault((player, float(pt)), {})[side] = x["price"]
            for (player, L), sides in pairs.items():
                if "Over" not in sides or "Under" not in sides:
                    continue
                po, _ = devig(american_to_prob(sides["Over"]), american_to_prob(sides["Under"]))
                po = min(max(po, 0.01), 0.99)
                e = acc.setdefault(norm_name(player), {"name": player, "mus": [], "lines": []})
                e["mus"].append((solve_mean(L, po, stat), BOOK_WEIGHT.get(b["key"], 1.0)))
                e["lines"].append(L)
    return {k: {"name": v["name"], "mu": wavg(v["mus"]), "line": median(v["lines"]),
                "books": len(v["mus"])} for k, v in acc.items()}


def prob_atleast(mu, k, stat):
    return 1 - N.cdf((k - 0.5 - mu) / stat_sd(mu, stat))


# --------------------------------------------------------------- evaluation
def evaluate(fair_yes, m, fee_rate):
    rows = []
    for side, fair in (("YES", fair_yes), ("NO", 1 - fair_yes)):
        price = kalshi_price(m, "yes" if side == "YES" else "no")
        if price is None:
            continue
        fee = fee_rate * price * (1 - price)
        cost = price + fee
        ev = fair - cost
        rows.append({"side": side, "price": price, "fee": fee, "fair": fair, "ev": ev,
                     "roi": ev / cost, "qkelly": max(0.0, ev / (1 - cost)) / 4 if cost < 1 else 0.0})
    return rows


def scan(kalshi_by_stat, odds_events_full, args, inj=None, hot_teams=frozenset()):
    games = []
    now = datetime.now(timezone.utc)
    for ev in odds_events_full:
        start = datetime.fromisoformat(ev["commence_time"].replace("Z", "+00:00"))
        if start <= now and not args.demo:
            continue
        games.append({"id": ev["id"], "home": ev["home_team"], "away": ev["away_team"],
                      "date": start.astimezone(ET).date(), "start": start, "odds": ev})
    results, unmatched, out_listed = [], 0, []
    for stat, markets in kalshi_by_stat.items():
        model_cache = {}
        for m in markets:
            g = match_game(m.get("event_ticker", ""), games)
            if not g:
                unmatched += 1
                continue
            if g["id"] not in model_cache:
                model_cache[g["id"]] = (spread_model(g["odds"], args.spread_sd) if stat == "spread"
                                        else ml_model(g["odds"]) if stat == "moneyline"
                                        else prop_models(g["odds"], stat))
            model = model_cache[g["id"]]
            if not model:
                continue
            opp = None
            if stat == "moneyline":
                team, _ = parse_spread_market(m, g)
                if team is None:
                    continue
                opp = g["away"] if team == g["home"] else g["home"]
                fair = model["p_home"] if team == g["home"] else 1 - model["p_home"]
                gap, books = 0.0, model["books"]
                label = f"{team.split()[-1]} to win vs {opp.split()[-1]}"
            elif stat == "spread":
                team, K = parse_spread_market(m, g)
                if team is None or K is None:
                    continue
                fair = prob_spread(model, team, g["home"], K, args.spread_sd)
                book_line = model["home_point"] if team == g["home"] else -model["home_point"]
                gap = abs(K - (-book_line))
                label = f"{team.split()[-1]} wins by {K:g}+"
                books = model["books"]
            else:
                player, k = parse_prop_market(m)
                if not player:
                    continue
                if inj and is_out(inj, norm_name(player)):
                    out_listed.append({"player": player, "k": k, "stat": stat, "ticker": m.get("ticker", ""),
                                       "yes": kalshi_price(m, "yes"), "no": kalshi_price(m, "no"),
                                       "status": merged_status(inj, norm_name(player))})
                    continue
                pm = model.get(norm_name(player))
                if not pm:
                    continue
                fair = prob_atleast(pm["mu"], k, stat)
                gap = abs((k - 0.5) - pm["line"])
                label = f"{player} {k}+ {stat} (book {pm['line']:g})"
                books = pm["books"]
            if gap > args.max_gap or not (0.03 < fair < 0.97):
                continue
            for r in evaluate(fair, m, args.fee_rate):
                if r["roi"] >= args.min_edge:
                    is_prop = stat not in ("spread", "moneyline")
                    flag = merged_status(inj, norm_name(player)) if (inj and is_prop) else ""
                    if g["home"] in hot_teams or g["away"] in hot_teams:
                        flag = (flag + " ⚡").strip()
                    r.update({"gid": g["id"], "inj": flag, "market": stat, "player": player if is_prop else None, "opp": opp, "game": f"{g['away'].split()[-1]} @ {g['home'].split()[-1]}",
                              "tip_et": g["start"].astimezone(ET).strftime("%m/%d %I:%M%p"),
                              "bet": label, "gap": gap, "books": books, "ticker": m.get("ticker", ""),
                              "ask_size": num(m.get(f"{r['side'].lower()}_ask_size_fp"))})
                    results.append(r)
    results.sort(key=lambda r: r["roi"], reverse=True)
    return results, unmatched, out_listed


# --------------------------------------------------------------- bet grading
UNCERTAIN = {"Q", "D", "GTD"}
GRADE_NOTE = ("A = clear edge, no injury doubt (sent first) · "
              "B = decent, something to watch (fills alerts to 3) · C = wait/skip, never sent")


def _statuses(inj, key):
    o = short_status((((inj or {}).get("official") or {}).get(key) or {}).get("status"))
    e = short_status((((inj or {}).get("espn") or {}).get(key) or {}).get("status"))
    return o, e


def grade_rows(rows, odds_events_full, inj, log, args):
    """Grade each edge A/B/C using injury context, not just the price gap."""
    events = {ev["id"]: ev for ev in odds_events_full}
    now = datetime.now(timezone.utc)
    fresh, new_out = {}, {}
    for c in log or []:
        try:
            age = now - datetime.fromisoformat(c["time"])
        except (KeyError, ValueError, TypeError):
            continue
        if not c.get("team"):
            continue
        if age < timedelta(minutes=args.fresh_news_min):
            fresh[c["team"]] = c["name"]
        if age < timedelta(hours=24) and short_status(c.get("new")) == "OUT":
            new_out.setdefault(c["team"], {})[c["key"]] = c["name"]
    cache = {}
    for r in rows:
        ev = events.get(r.get("gid"))
        grade, why = "A", []

        def down(g, msg):
            nonlocal grade
            grade = max(grade, g)
            why.append(msg)

        if r["roi"] < 0.05:
            down("B", "edge under 5%")
        if r["gap"] > 1.5:
            down("B", "Kalshi line far from book line")
        if r["books"] < 2:
            down("B", "only 1 sportsbook")
        if r["market"] != "spread":
            bm = re.search(r"\(book ([\d.]+)\)", r.get("bet", ""))
            if bm and float(bm.group(1)) < 4.5 and r["gap"] > 0:
                down("C", "small-number stat off the book line, model not trusted")
        if r["fair"] < 0.15:
            down("C", "long shot, model unreliable at the extremes")
        elif r["fair"] > 0.90:
            down("B", "heavy favorite, little upside")
        if ev is None:
            r["grade"], r["why"] = grade, "; ".join(why)
            continue
        home, away = ev["home_team"], ev["away_team"]
        if ev["id"] not in cache:
            cache[ev["id"]] = (spread_model(ev, args.spread_sd), prop_models(ev, "points"),
                               {t: espn_roster(t) for t in (home, away)})
        sm, pts, rosters = cache[ev["id"]]
        for t in (home, away):
            if t in fresh:
                down("C", f"injury news ({fresh[t]}) under {args.fresh_news_min:g} min ago, books may lag")
        if r["market"] in ("spread", "moneyline"):
            for t in (home, away):
                for key in rosters[t]:
                    o, e = _statuses(inj, key)
                    if (o or e) in UNCERTAIN and key in pts and pts[key]["line"] >= 17.5:
                        down("C", f"{pts[key]['name']} {injury_word(o or e)}, line could move")
        else:
            key = norm_name(r.get("player") or "")
            o, e = _statuses(inj, key)
            if (o or e) in UNCERTAIN:
                down("C", f"{r['player']} {injury_word(o or e)}, wait for his status")
            elif e == "DTD" and not o:
                down("B", f"{r['player']} day-to-day")
            team = next((t for t in (home, away) if key in rosters[t]), None)
            r["team"] = team.split()[-1] if team else ""
            if team:
                for mk in rosters[team] - {key}:
                    o2, e2 = _statuses(inj, mk)
                    if (o2 or e2) in UNCERTAIN and mk in pts and pts[mk]["line"] >= 14.5:
                        down("B", f"teammate {pts[mk]['name']} {injury_word(o2 or e2)}")
                if r["side"] == "YES":
                    for mk, nm in new_out.get(team, {}).items():
                        if mk != key:
                            why.append(f"boost: {nm} out")
            if sm and abs(sm["home_point"]) >= 10 and r["side"] == "YES":
                down("B", f"blowout risk (spread {abs(sm['home_point']):g})")
        r["grade"], r["why"] = grade, "; ".join(why)
    return rows


def print_table(rows, top):
    if not rows:
        print("\nNo lines cleared the edge threshold. Try --min-edge 0.02 or --max-gap 6.")
        return
    hdr = f"{'#':>2} {'mkt':<8} {'game':<20} {'bet':<46} {'side':<4} {'ask':>5} {'fair':>5} {'EV¢':>5} {'ROI':>6} {'gap':>4} {'bks':>3} {'¼K':>5} {'inj':<7} {'grd':<3}"
    print("\n" + hdr + "\n" + "-" * len(hdr))
    for i, r in enumerate(rows[:top], 1):
        print(f"{i:>2} {r['market']:<8} {r['game'][:20]:<20} {r['bet'][:46]:<46} {r['side']:<4} "
              f"{r['price']*100:>4.0f}¢ {r['fair']*100:>4.1f} {r['ev']*100:>5.1f} {r['roi']*100:>5.1f}% "
              f"{r['gap']:>4.1f} {r['books']:>3} {r['qkelly']*100:>4.1f}% {r.get('inj', ''):<7} {r.get('grade', ''):<3}")
        if r.get("why"):
            print(f"{'':>3}  ↳ {r['why']}")


def write_csv(rows, path):
    cols = ["market", "game", "tip_et", "bet", "side", "price", "fee", "fair", "ev", "roi",
            "gap", "books", "qkelly", "inj", "ask_size", "ticker", "grade", "why", "team", "opp", "pick"]
    with open(path, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
        w.writeheader()
        for r in rows:
            w.writerow({c: (round(r[c], 4) if isinstance(r.get(c), float) else r.get(c)) for c in cols})


def print_injury_summary(snap, changes, playing, out_listed=None):
    print("\nInjuries:", " · ".join(x for x in (
        "ESPN ok" if snap.get("espn") is not None else "ESPN unavailable",
        snap.get("official_msg") or "") if x))
    rel = [c for c in (changes or []) if c.get("team") in playing]
    if rel:
        print("  Changes since last run (games Kalshi lists):")
        for c in rel:
            print(f"   ⚡ [{c['src']}] {c['name']} ({(c['team'] or '?').split()[-1]}): {c['old']} → {c['new']}")
    elif changes is not None:
        print("  No status changes since last run for teams with Kalshi markets.")
    if out_listed:
        print("\n  Kalshi still lists props for players ruled OUT. Books have usually pulled these; check the\n"
              "  contract's did-not-play rule before touching them:")
        for o in out_listed:
            y = f"{o['yes']*100:.0f}¢" if o["yes"] else "--"
            n = f"{o['no']*100:.0f}¢" if o["no"] else "--"
            print(f"   {o['player']:<26} {o['stat']:<8} {o['k']}+   YES {y:>4}  NO {n:>4}   [{o['status']}]  {o['ticker']}")


# --------------------------------------------------------------- parlays
def american(p):
    if not p or p <= 0 or p >= 1:
        return ""
    return f"{-100 * p / (1 - p):.0f}" if p >= 0.5 else f"+{100 * (1 - p) / p:.0f}"


def fee_of(p, fee_rate):
    return fee_rate * p * (1 - p)


def max_price_for(fair, min_edge, fee_rate):
    """Highest combo price where fair / (price + fee) - 1 >= min_edge."""
    lo, hi = 0.0, 1.0
    for _ in range(50):
        mid = (lo + hi) / 2
        if fair / (mid + fee_of(mid, fee_rate)) - 1 >= min_edge:
            lo = mid
        else:
            hi = mid
    return lo


def is_out_of_credits(msg):
    m = msg.lower()
    return "quota" in m or "out_of_usage" in m or "usage credits" in m or "http 401" in m


def credit_alert(args, title, body):
    """Phone push about Odds API credits, at most once per title per day."""
    st = load_state() or {}
    sent = st.get("credit_alerts", {})
    today = datetime.now(ET).strftime("%Y-%m-%d")
    if sent.get(title.split(":")[0]) == today:
        return
    notify(args.ntfy, title, body)
    sent[title.split(":")[0]] = today
    save_state(credit_alerts=sent)
    print(f"  Pushed: {title}")


def leg_label(r):
    if r["market"] == "moneyline":
        if r["side"] == "YES":
            return r["bet"]
        team = r["bet"].split(" to win")[0]
        opp = (r.get("opp") or "").split()[-1] if r.get("opp") else "the other team"
        return f"{opp} to win (NO on {team})"
    if r["market"] == "spread":
        return r["bet"] if r["side"] == "YES" else "NOT " + r["bet"]
    m = re.match(r"^(.*) (\d+)\+ (\w+)", r["bet"])
    if not m:
        return r["bet"]
    name, k, stat = m.groups()
    ab = {"points": "PTS", "rebounds": "REB", "assists": "AST", "threes": "3PM"}.get(stat, stat.upper())
    who = f"{name} ({r['team']})" if r.get("team") else name
    return f"{who} {k}+ {ab}" if r["side"] == "YES" else f"{who} under {k} {ab}"


def build_parlays(rows, args):
    best = {}
    for r in rows:
        min_leg = getattr(args, "parlay_min_leg", 0.55)
        if r["gap"] > args.parlay_max_gap or not (min_leg <= r["fair"] <= 0.92) or "OUT" in r.get("inj", ""):
            continue
        if args.parlay_yes_only and r["side"] != "YES":
            continue
        if r["ticker"] not in best or r["roi"] > best[r["ticker"]]["roi"]:
            best[r["ticker"]] = r
    legs = sorted(best.values(), key=lambda r: r["roi"], reverse=True)[:14]
    out = []
    for n in range(2, args.max_legs + 1):
        for combo in itertools.combinations(legs, n):
            games = [c["game"] for c in combo]
            if not args.sgp and len(set(games)) < n:
                continue
            players = [c.get("player") for c in combo if c.get("player")]
            if len(set(players)) < len(players):
                continue  # never stack the same player
            if args.sgp and len({c["game"] for c in combo if c["market"] == "spread"}) < \
                    len([c for c in combo if c["market"] == "spread"]):
                continue  # two spread legs in one game
            fair = math.prod(c["fair"] for c in combo)
            if fair < args.parlay_min_prob:
                continue
            est = math.prod(c["price"] for c in combo)
            ev = fair / (est + fee_of(est, args.fee_rate)) - 1
            if ev <= 0:
                continue
            out.append({"legs": combo, "n": n, "fair": fair, "est": est, "ev": ev,
                        "max": max_price_for(fair, args.parlay_min_edge, args.fee_rate),
                        "sgp": len(set(games)) < n})
    # most likely to hit first (so 2 solid legs beat 3 with a long shot), then bigger edge
    out.sort(key=lambda p: (round(p["fair"], 3), p["ev"]), reverse=True)
    # keep variety: don't let one leg appear in every suggestion
    picked, uses = [], {}
    for p in out:
        if any(uses.get(c["ticker"], 0) >= 2 for c in p["legs"]):
            continue
        picked.append(p)
        for c in p["legs"]:
            uses[c["ticker"]] = uses.get(c["ticker"], 0) + 1
        if len(picked) >= args.parlays:
            break
    return picked


def print_parlays(parlays):
    if not parlays:
        print("\nNo parlays: need at least 2 qualifying legs (in different games unless --sgp).")
        return
    print("\nPARLAYS (build as a Combo on Kalshi; take it only if the quote is at or below 'pay ≤')")
    for i, p in enumerate(parlays, 1):
        tag = "  [same-game: legs are correlated, fair% is rough]" if p["sgp"] else ""
        print(f"\n {i}. {p['n']}-leg   fair {p['fair']*100:.1f}% ({american(p['fair'])})   "
              f"pay ≤ {p['max']*100:.1f}¢ ({american(p['max'])})   "
              f"legs' prices multiplied {p['est']*100:.1f}¢ → EV {p['ev']*100:+.0f}%{tag}")
        for c in p["legs"]:
            print(f"      • {leg_label(c):<40} {c['game']:<20} leg fair {c['fair']*100:.0f}% vs {c['price']*100:.0f}¢ {c.get('inj', '')}")


# --------------------------------------------------------------- push alerts
def best_moneylines(kalshi_ml, odds_full, args, inj, log, n=2):
    """Best-value moneylines of the night (one per game), even if none clears the edge bar."""
    if not kalshi_ml:
        return []
    a2 = argparse.Namespace(**{**vars(args), "min_edge": -1.0})
    rows, _, _ = scan({"moneyline": kalshi_ml}, odds_full, a2, inj)
    if inj is not None:
        grade_rows(rows, odds_full, inj, log, a2)
    rows = sorted([r for r in rows if r.get("grade", "A") != "C" and r["books"] >= 2],
                  key=lambda r: r["roi"], reverse=True)
    picks, games = [], set()
    for r in rows:
        if r["game"] in games:
            continue
        picks.append(r)
        games.add(r["game"])
        if len(picks) >= n:
            break
    return picks


def push_moneyline(picks, args):
    """Once a day, at the first scan from 5pm ET on (latest injury news)."""
    if not picks or datetime.now(ET).hour < 17:
        return
    st = load_state() or {}
    today = datetime.now(ET).strftime("%Y-%m-%d")
    if st.get("ml_day") == today:
        return
    lines = []
    for i, p in enumerate(picks, 1):
        edge = (f"edge +{p['roi']*100:.0f}%" if p["roi"] >= 0.01
                else f"no real edge ({p['roi']*100:+.0f}%), closest to fair")
        line = (f"{i}. {leg_label(p)}: buy {p['side']} at {p['price']*100:.0f}¢ or less "
                f"({p['fair']*100:.0f}% to win, {edge})")
        if p.get("why"):
            line += f" Watch: {p['why'].split(';')[0]}"
        lines.append(line)
    title = "Moneyline picks tonight" if len(picks) > 1 else "Moneyline pick tonight"
    notify(args.ntfy, title, "\n".join(lines))
    save_state(ml_day=today)
    print("\nPushed moneyline picks:\n" + "\n".join(lines))


def push_edges(rows, parlays, args):
    """Push the new A-grade bets first, then fill up to 3 with the best new B-grade bets
    (labeled B), plus the top parlay. Bets already sent are only re-sent if they improve."""
    st = load_state() or {}
    alerted = st.get("alerted", {})
    now = time.time()
    alerted = {k: v for k, v in alerted.items() if now - v["t"] < 24 * 3600}

    def new_ones(cands):
        out = []
        for r in cands:
            old = alerted.get(f"{r['ticker']}|{r['side']}")
            if old and r["roi"] < old["roi"] + 0.03 and now - old["t"] < 6 * 3600:
                continue
            out.append(r)
        return sorted(out, key=lambda r: r["roi"], reverse=True)

    ok = [r for r in rows if r["gap"] <= args.parlay_max_gap]
    a_new = new_ones([r for r in ok if r.get("grade", "A") == "A"])
    b_new = new_ones([r for r in ok if r.get("grade") == "B" and r["roi"] >= args.min_edge])
    picks = a_new[:3] + b_new[:max(0, 3 - len(a_new))]
    for r in picks:
        alerted[f"{r['ticker']}|{r['side']}"] = {"roi": r["roi"], "t": now}
    lines = []
    for r in picks:
        if r.get("grade", "A") == "A":
            lines.append(f"{leg_label(r)}: buy {r['side']} at {r['price']*100:.0f}¢ or less"
                         + (f" ({r['why']})" if "boost" in r.get("why", "") else ""))
        else:
            lines.append(f"B: {leg_label(r)}: buy {r['side']} at {r['price']*100:.0f}¢ or less"
                         + (f" (watch: {r['why'].split(';')[0]})" if r.get("why") else ""))
    if len(a_new) > 3:
        lines.append(f"+{len(a_new) - 3} more A bets in your sheet")
    if picks and parlays:
        p = parlays[0]
        lines.append(f"Parlay{' (includes B legs)' if p.get('with_b') else ''}: "
                     f"{' + '.join(leg_label(c) for c in p['legs'])} (pay {p['max']*100:.0f}¢ or less)")
    na, nb = min(len(a_new), 3), len(picks) - min(len(a_new), 3)
    if picks:
        if nb == 0:
            title = "Bet this" if na == 1 else f"Bet these ({na})"
        elif na == 0:
            title = f"No A bets. Best B bet{'s' if nb > 1 else ''} ({nb})"
        else:
            title = f"Bets: {na} A + {nb} B"
        if nb:
            lines.append("A = clear edge. B = decent, but each has something to watch.")
        notify(args.ntfy, title, "\n".join(lines))
        print(f"\nPushed {na} A and {nb} B bets to your phone.")
    else:
        print("\nNo new bets to push (already-sent ones are only re-sent if they improve 3+ points).")
    save_state(alerted=alerted)


# --------------------------------------------------------------- watch mode
STAT_ABBR = {"points": "PTS", "rebounds": "REB", "assists": "AST", "threes": "3PM"}


def split_codes(codes):
    for i in range(2, len(codes) - 1):
        a, h = codes[:i], codes[i:]
        if a in CODE_TO_TEAM and h in CODE_TO_TEAM:
            return CODE_TO_TEAM[a], CODE_TO_TEAM[h]
    return None


def kalshi_games(kalshi_by_stat):
    """{event_code: {'away','home','date'}} for open Kalshi games today or later."""
    today = datetime.now(ET).date()
    games = {}
    for ms in kalshi_by_stat.values():
        for m in ms:
            et = m.get("event_ticker", "")
            d, codes = parse_event(et)
            if not d or d < today or not codes:
                continue
            code = et.split("-", 1)[1]
            if code not in games:
                t = split_codes(codes)
                if t:
                    games[code] = {"away": t[0], "home": t[1], "date": d}
    return games


def _px(now, was):
    if now is None:
        return "--"
    if was is not None and abs(was - now) >= 0.005:
        return f"{was*100:.0f}→{now*100:.0f}"
    return f"{now*100:.0f}"


def game_board(code, game, kalshi_by_stat, prev_prices, focus_key, team):
    """Lines describing every Kalshi market in one game, grouped by player."""
    roster = espn_roster(team) if team else set()
    own, mates, others, spreads, moved, tickers = {}, {}, {}, [], False, {}
    for stat, ms in kalshi_by_stat.items():
        for m in ms:
            if m.get("event_ticker", "").split("-", 1)[-1] != code:
                continue
            now = kalshi_price(m, "yes")
            was = prev_prices.get(m.get("ticker"))
            if was is not None and now is not None and abs(was - now) >= 0.005:
                moved = True
            if stat == "spread":
                tm, K = parse_spread_market(m, game)
                if tm and K is not None:
                    spreads.append((tm.split()[-1], K, _px(now, was)))
                    tickers[m["ticker"]] = f"{tm.split()[-1]} by {K:g}+"
                continue
            player, k = parse_prop_market(m)
            if not player:
                continue
            key = norm_name(player)
            bucket = own if key == focus_key else (mates if (not roster or key in roster) else others)
            bucket.setdefault(player, {}).setdefault(stat, []).append((k, _px(now, was)))
            tickers[m["ticker"]] = f"{player} {k}+ {STAT_ABBR.get(stat, stat)}"
    lines = []

    def fmt(group, title):
        if not group:
            return
        lines.append(f"  {title}")
        for player, stats in sorted(group.items()):
            parts = []
            for stat, rungs in stats.items():
                parts.append(STAT_ABBR.get(stat, stat) + " " + " · ".join(f"{k}+ {p}" for k, p in sorted(rungs)))
            lines.append(f"    {player:<24} " + "   ".join(parts))

    fmt(own, "His Kalshi markets (YES ask ¢):")
    fmt(mates, f"Teammates ({team.split()[-1]})" + (" — roster unavailable, showing everyone:" if not roster else ":")
        if team else "Players:")
    if spreads:
        lines.append("  Spread: " + "   ".join(f"{t} by {K:g}+ {p}" for t, K, p in sorted(spreads)))
    lines.append("  Kalshi has ALREADY MOVED (arrows show before→now)." if moved
                 else "  Kalshi prices have NOT moved since before the news.")
    return lines, tickers


def watch_tick(args, key, ctx):
    """One poll: Kalshi prices + injuries -> alerts. ctx persists between ticks (and runs, via state file)."""
    kalshi_now = {s: kalshi_markets(KALSHI_SERIES[s]) for s in args.markets}
    prices = {m["ticker"]: kalshi_price(m, "yes") for ms in kalshi_now.values() for m in ms}
    games = kalshi_games(kalshi_now)
    playing = {g["home"] for g in games.values()} | {g["away"] for g in games.values()}
    cur = snapshot_injuries(verbose=ctx["first"])
    changes = diff_injuries(ctx["state"], cur)
    ctx["log"] += changes
    prev_prices, tracking = ctx["prev_prices"], ctx["tracking"]
    if ctx["first"]:
        print_injury_summary(cur, None, playing)
        doubt = {}
        for src in ("official", "espn"):
            for kk, v in (cur.get(src) or {}).items():
                if v.get("team") in playing and short_status(v["status"]) in ("Q", "D", "GTD", "DTD"):
                    doubt[kk] = (v["team"], v["name"])
        if doubt:
            print("  Players in doubt (the ones to watch):")
            for kk, (t, n) in sorted(doubt.items(), key=lambda x: x[1]):
                print(f"    {merged_status(cur, kk):<8} {n} ({t.split()[-1]})")
        if ctx["state"] is None:
            print("  First run: baseline saved. Alerts start from the next poll.")
    n_alerts = 0
    for c in changes:
        if c.get("team") not in playing:
            continue
        for code, g in games.items():
            if c["team"] not in (g["home"], g["away"]):
                continue
            n_alerts += 1
            stamp = datetime.now(ET).strftime("%H:%M:%S")
            head = (f"⚡ {stamp} [{c['src'].upper()}] {c['name']} ({c['team'].split()[-1]}): "
                    f"{c['old']} → {c['new']}   game {g['away'].split()[-1]} @ {g['home'].split()[-1]}")
            lines, tickers = game_board(code, g, kalshi_now, prev_prices, c["key"], c["team"])
            print("\a\n" + head)
            if c.get("note"):
                print(f"  \"{c['note']}\"")
            print("\n".join(lines))
            word = injury_word(c["new"])
            pk = f"{c['key']}|{datetime.now(ET):%Y-%m-%d}"
            if ctx["pushed_inj"].get(pk) != word:
                ctx["pushed_inj"][pk] = word
                opp = g["home"] if c["team"] == g["away"] else g["away"]
                notify(args.ntfy, f"{c['name']}: {word}",
                       f"{c['team'].split()[-1]} vs {opp.split()[-1]} · was {injury_word(c['old'])}")
            for tk, label in tickers.items():
                tracking.setdefault(tk, {"base": prev_prices.get(tk, prices.get(tk)), "label": label,
                                         "since": time.time(), "news": f"{c['name']} {c['new']}"})
            if key and args.reprice:
                reprice_game(args, key, code, g, kalshi_now, cur)
    # follow-up: how long did Kalshi take to react?
    moves = []
    for tk in list(tracking):
        tr = tracking[tk]
        now = prices.get(tk)
        if time.time() - tr["since"] > args.track_min * 60:
            del tracking[tk]
            continue
        if now is not None and tr["base"] is not None and abs(now - tr["base"]) >= 0.02:
            mins = (time.time() - tr["since"]) / 60
            msg = (f"Kalshi moved {tr['label']}: {tr['base']*100:.0f}→{now*100:.0f}¢ "
                   f"({mins:.1f} min after {tr['news']})")
            print(f"  ↳ {datetime.now(ET):%H:%M:%S} {msg}")
            moves.append(msg)
            tr["base"] = now
    ctx["state"], ctx["prev_prices"] = cur, prices
    today = f"|{datetime.now(ET):%Y-%m-%d}"
    ctx["pushed_inj"] = {k2: v for k2, v in ctx["pushed_inj"].items() if k2.endswith(today)}
    save_state(cur, ctx["log"], prices=prices, tracking=tracking, pushed_inj=ctx["pushed_inj"])
    if ctx["first"]:
        print(f"\n{len(prices)} Kalshi markets across {len(games)} games.")
        ctx["first"] = False
    return n_alerts


def new_ctx():
    state = load_state()
    return {"state": state, "log": (state or {}).get("changes", []),
            "prev_prices": (state or {}).get("prices", {}), "tracking": (state or {}).get("tracking", {}),
            "pushed_inj": (state or {}).get("pushed_inj", {}),
            "first": True}


def watch(args, key):
    print(f"Watching injuries + Kalshi every {args.watch:g}s. Ctrl-C to stop.")
    if args.ntfy:
        print("Phone pushes are on.")
    ctx = new_ctx()
    while True:
        t0 = time.time()
        try:
            watch_tick(args, key, ctx)
        except RuntimeError as e:
            print(f"{datetime.now(ET):%H:%M:%S}  ! {e}")
        time.sleep(max(1.0, args.watch - (time.time() - t0)))


def reprice_game(args, key, code, g, kalshi_now, inj):
    try:
        evs = [e for e in odds_events(key) if canon_team(e["home_team"]) == g["home"]
               and canon_team(e["away_team"]) == g["away"]]
        if not evs:
            return
        full, remaining = odds_for_event(key, evs[0]["id"], [ODDS_MARKET[s] for s in args.markets],
                                         args.regions, args.bookmakers)
    except RuntimeError as e:
        print(f"  ! re-price failed: {e}")
        return
    sub = {s: [m for m in ms if m.get("event_ticker", "").split("-", 1)[-1] == code]
           for s, ms in kalshi_now.items()}
    rows, _, _ = scan(sub, [full], args, inj, frozenset({g["home"], g["away"]}))
    print("  Re-priced vs books (books may lag the news too):")
    print_table(rows, 12)
    if remaining:
        print(f"  Odds API credits remaining: {remaining}")


# --------------------------------------------------------------- demo data
def demo_data():
    tip = (datetime.now(timezone.utc) + timedelta(hours=8)).replace(microsecond=0)
    d = tip.astimezone(ET)
    ev_code = f"{d:%y}{d:%b}".upper() + f"{d:%d}LALOKC"

    def book(key, sp_home, sp_price, pts):
        mk = [{"key": "spreads", "outcomes": [
            {"name": "Oklahoma City Thunder", "point": sp_home, "price": sp_price},
            {"name": "Los Angeles Lakers", "point": -sp_home, "price": -220 - sp_price}]}]
        outs = []
        for pl, L, o, u in pts:
            outs += [{"name": "Over", "description": pl, "point": L, "price": o},
                     {"name": "Under", "description": pl, "point": L, "price": u}]
        mk.append({"key": "player_points", "outcomes": outs})
        mk.append({"key": "h2h", "outcomes": [{"name": "Oklahoma City Thunder", "price": -420},
                                               {"name": "Los Angeles Lakers", "price": 330}]})
        return {"key": key, "markets": mk}

    odds = [{"id": "demo1", "home_team": "Oklahoma City Thunder", "away_team": "Los Angeles Lakers",
             "commence_time": tip.isoformat().replace("+00:00", "Z"),
             "bookmakers": [
                 book("pinnacle", -9.5, -108, [("Shai Gilgeous-Alexander", 31.5, -110, -110),
                                               ("Luka Dončić", 29.5, -105, -115)]),
                 book("draftkings", -9.5, -110, [("Shai Gilgeous-Alexander", 31.5, -115, -105),
                                                 ("Luka Dončić", 29.5, -110, -110)]),
                 book("fanduel", -10.0, -105, [("Shai Gilgeous-Alexander", 30.5, -135, +105),
                                               ("Luka Doncic", 29.5, -108, -112)])]}]

    def km(series, suffix, sub, fs, yes, no):
        return {"ticker": f"{series}-{ev_code}-{suffix}", "event_ticker": f"{series}-{ev_code}",
                "yes_sub_title": sub, "floor_strike": fs, "yes_ask_dollars": f"{yes:.4f}",
                "no_ask_dollars": f"{no:.4f}", "yes_ask_size_fp": "250.00", "no_ask_size_fp": "180.00"}

    kalshi = {
        "spread": [km("KXNBASPREAD", "OKC6", "Oklahoma City wins by over 6.5 Points", 6.5, 0.59, 0.43),
                   km("KXNBASPREAD", "OKC9", "Oklahoma City wins by over 9.5 Points", 9.5, 0.46, 0.56),
                   km("KXNBASPREAD", "OKC12", "Oklahoma City wins by over 12.5 Points", 12.5, 0.41, 0.61),
                   km("KXNBASPREAD", "LAL3", "Los Angeles L wins by over 3.5 Points", 3.5, 0.17, 0.85)],
        "points": [km("KXNBAPTS", "SGA25", "Shai Gilgeous-Alexander: 25+", None, 0.78, 0.24),
                   km("KXNBAPTS", "SGA30", "Shai Gilgeous-Alexander: 30+", None, 0.62, 0.40),
                   km("KXNBAPTS", "SGA32", "Shai Gilgeous-Alexander: 32+", None, 0.49, 0.53),
                   km("KXNBAPTS", "SGA35", "Shai Gilgeous-Alexander: 35+", None, 0.24, 0.78),
                   km("KXNBAPTS", "LUKA30", "Luka Dončić: 30+", None, 0.43, 0.59),
                   km("KXNBAPTS", "LUKA35", "Luka Dončić: 35+", None, 0.27, 0.75),
                   km("KXNBAPTS", "LBJ20", "LeBron James: 20+", None, 0.38, 0.64)],
        "moneyline": [km("KXNBAGAME", "OKC", "Oklahoma City", None, 0.79, 0.23),
                      km("KXNBAGAME", "LAL", "Los Angeles L", None, 0.22, 0.80)],
    }
    # second game so the parlay builder has cross-game legs
    ev2 = f"{d:%y}{d:%b}".upper() + f"{d:%d}BOSNYK"
    b2 = lambda key, sp, pr, o, u: {"key": key, "markets": [
        {"key": "spreads", "outcomes": [{"name": "New York Knicks", "point": sp, "price": pr},
                                        {"name": "Boston Celtics", "point": -sp, "price": -220 - pr}]},
        {"key": "player_points", "outcomes": [
            {"name": "Over", "description": "Jalen Brunson", "point": 27.5, "price": o},
            {"name": "Under", "description": "Jalen Brunson", "point": 27.5, "price": u}]}]}
    odds.append({"id": "demo2", "home_team": "New York Knicks", "away_team": "Boston Celtics",
                 "commence_time": (tip + timedelta(minutes=30)).isoformat().replace("+00:00", "Z"),
                 "bookmakers": [b2("pinnacle", -2.5, -105, -120, +100), b2("draftkings", -2.5, -108, -125, +102),
                                b2("fanduel", -3.0, +100, -118, -104)]})
    for series, suf, sub, fs, y, n in [("KXNBASPREAD", "NYK2", "New York wins by over 2.5 Points", 2.5, 0.48, 0.54),
                                       ("KXNBASPREAD", "BOS1", "Boston wins by over 1.5 Points", 1.5, 0.41, 0.61),
                                       ("KXNBAPTS", "JB28", "Jalen Brunson: 28+", None, 0.47, 0.55),
                                       ("KXNBAPTS", "JB25", "Jalen Brunson: 25+", None, 0.66, 0.36)]:
        kalshi["spread" if series == "KXNBASPREAD" else "points"].append(
            {"ticker": f"{series}-{ev2}-{suf}", "event_ticker": f"{series}-{ev2}", "yes_sub_title": sub,
             "floor_strike": fs, "yes_ask_dollars": f"{y:.4f}", "no_ask_dollars": f"{n:.4f}",
             "yes_ask_size_fp": "300.00", "no_ask_size_fp": "300.00"})
    return kalshi, odds


def demo_injuries():
    now = datetime.now(timezone.utc).isoformat()
    snap = {"time": now, "official_msg": "official report (demo)",
            "official": {norm_name("Shai Gilgeous-Alexander"): {"name": "Shai Gilgeous-Alexander",
                                                               "team": "Oklahoma City Thunder", "status": "Questionable"},
                         norm_name("LeBron James"): {"name": "LeBron James", "team": "Los Angeles Lakers",
                                                     "status": "Out"}},
            "espn": {norm_name("LeBron James"): {"name": "LeBron James", "team": "Los Angeles Lakers",
                                                 "status": "Out", "note": "James (foot) won't play Wednesday."}}}
    changes = [{"time": now, "src": "espn", "key": norm_name("LeBron James"), "name": "LeBron James",
                "team": "Los Angeles Lakers", "old": "Day-To-Day", "new": "Out", "note": ""}]
    return snap, changes


# --------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser(description="Find undervalued Kalshi NBA spreads & player props.")
    ap.add_argument("--markets", nargs="+", default=list(KALSHI_SERIES),
                    choices=list(KALSHI_SERIES), help="which markets to scan (default: all)")
    ap.add_argument("--min-edge", type=float, default=0.03, help="min ROI after fees (0.03 = 3%%)")
    ap.add_argument("--max-gap", type=float, default=4.0,
                    help="max distance between Kalshi line and book line (default 4)")
    ap.add_argument("--hours", type=float, default=36, help="only games tipping within N hours")
    ap.add_argument("--spread-sd", type=float, default=12.5, help="NBA margin std dev (default 12.5)")
    ap.add_argument("--fee-rate", type=float, default=0.07, help="Kalshi taker fee coefficient")
    ap.add_argument("--regions", default="us", help="Odds API regions, e.g. 'us' or 'us,eu' (eu adds Pinnacle, costs 2x)")
    ap.add_argument("--bookmakers", default=None, help="comma list of Odds API book keys (overrides regions)")
    ap.add_argument("--top", type=int, default=40, help="rows to print")
    ap.add_argument("--csv", default=None, help="CSV output path")
    ap.add_argument("--list-series", action="store_true", help="print Kalshi NBA series and exit")
    ap.add_argument("--demo", action="store_true", help="run on built-in sample data, no network")
    ap.add_argument("--watch", type=float, default=0, metavar="SECONDS",
                    help="watch mode: poll injuries + Kalshi every N seconds and alert on changes")
    ap.add_argument("--ntfy", default=None, metavar="TOPIC", help="push watch alerts to ntfy.sh/TOPIC")
    ap.add_argument("--track-min", type=float, default=20,
                    help="after an alert, report Kalshi price moves for N minutes (default 20)")
    ap.add_argument("--no-injuries", action="store_true", help="skip the injury check")
    ap.add_argument("--ml-only-push", action="store_true",
                    help="with --push: send only the moneyline pick (for a moneyline-only manual run)")
    ap.add_argument("--low-credits", type=float, default=70,
                    help="push a warning when Odds API credits drop below this (default 70, about one scan)")
    ap.add_argument("--fresh-news-min", type=float, default=20,
                    help="grade C if injury news hit the game this many minutes ago (default 20)")
    ap.add_argument("--once", action="store_true",
                    help="one watch poll then exit (for schedulers like GitHub Actions / cron)")
    ap.add_argument("--reprice", action="store_true",
                    help="on an injury alert, re-price that game vs the books (~5 Odds API credits)")
    ap.add_argument("--push", action="store_true", help="scan mode: push new edges + top parlay via --ntfy")
    ap.add_argument("--push-min-edge", type=float, default=0.05, help="min ROI worth a push (default 5%%)")
    ap.add_argument("--parlays", type=int, default=5, help="parlay suggestions to show (0 = off)")
    ap.add_argument("--max-legs", type=int, default=3, help="max legs per parlay (default 3)")
    ap.add_argument("--parlay-min-leg", type=float, default=0.55,
                    help="every parlay leg must be at least this likely to hit (default 0.55)")
    ap.add_argument("--sgp", action="store_true", help="allow same-game parlays (correlation not modeled)")
    ap.add_argument("--parlay-yes-only", action="store_true", help="only YES legs (if Kalshi won't combo NO sides)")
    ap.add_argument("--parlay-max-gap", type=float, default=2.0,
                    help="only use legs whose Kalshi line is within N of the book line (default 2)")
    ap.add_argument("--parlay-min-edge", type=float, default=0.05,
                    help="edge you demand on the combo when computing 'pay ≤' (default 5%%)")
    ap.add_argument("--parlay-min-prob", type=float, default=0.08,
                    help="skip parlays less likely than this (default 8%%)")
    args = ap.parse_args()

    if args.list_series:
        for s in discover_series(verbose=True):
            print(f"{s['ticker']:<28} {s.get('title', '')}")
        return

    key = os.environ.get("ODDS_API_KEY")
    if args.once:
        apply_discovery(discover_series())
        try:
            watch_tick(args, key, new_ctx())
        except RuntimeError as e:
            sys.exit(f"! {e}")
        return
    if args.watch:
        if args.demo:
            sys.exit("--watch needs live data; drop --demo.")
        apply_discovery(discover_series())
        try:
            watch(args, key)
        except KeyboardInterrupt:
            print("\nStopped.")
        return

    if args.demo:
        kalshi_by_stat, odds_full = demo_data()
        kalshi_by_stat = {k: v for k, v in kalshi_by_stat.items() if k in args.markets}
    else:
        if not key:
            sys.exit("Set ODDS_API_KEY (free at https://the-odds-api.com) or run with --demo.")
        apply_discovery(discover_series())
        print("Kalshi series:", ", ".join(f"{s}={KALSHI_SERIES[s]}" for s in args.markets))
        kalshi_by_stat = {}
        for stat in args.markets:
            try:
                kalshi_by_stat[stat] = kalshi_markets(KALSHI_SERIES[stat])
            except RuntimeError as e:
                print(f"  ! {stat}: {e}")
                kalshi_by_stat[stat] = []
            print(f"  {stat:<9} {len(kalshi_by_stat[stat]):>5} open Kalshi markets")

        # Only spend Odds API credits on games Kalshi actually lists.
        now = datetime.now(timezone.utc)
        try:
            all_events = odds_events(key)
        except RuntimeError as ex:
            if is_out_of_credits(str(ex)):
                credit_alert(args, "Out of Odds API credits",
                             "Edge scans are paused until the credits refill or the plan changes. "
                             "Injury alerts and the paper-bet sheet keep working.")
            print(f"  ! Odds API: {ex}")
            all_events = []
        events = [e for e in all_events
                  if now < datetime.fromisoformat(e["commence_time"].replace("Z", "+00:00"))
                  <= now + timedelta(hours=args.hours)]
        stub_games = [{"id": e["id"], "home": e["home_team"], "away": e["away_team"],
                       "date": datetime.fromisoformat(e["commence_time"].replace("Z", "+00:00")).astimezone(ET).date()}
                      for e in events]
        wanted = {g["id"] for ms in kalshi_by_stat.values() for m in ms
                  if (g := match_game(m.get("event_ticker", ""), stub_games))}
        omk = [ODDS_MARKET[s] for s in args.markets]
        odds_full, remaining = [], None
        print(f"Fetching sportsbook odds for {len(wanted)} games ({len(omk)} markets each)...")
        for e in events:
            if e["id"] not in wanted:
                continue
            try:
                full, remaining = odds_for_event(key, e["id"], omk, args.regions, args.bookmakers)
                odds_full.append(full)
            except RuntimeError as ex:
                print(f"  ! {e['away_team']} @ {e['home_team']}: {ex}")
                if is_out_of_credits(str(ex)):
                    credit_alert(args, "Out of Odds API credits",
                                 f"Ran out partway through this scan ({len(odds_full)} games priced). "
                                 "Edge scans are paused until the credits refill or the plan changes. "
                                 "Injury alerts and the paper-bet sheet keep working.")
                    break
        if remaining:
            print(f"  Odds API credits remaining: {remaining}")
            if num(remaining) is not None and num(remaining) < args.low_credits:
                credit_alert(args, f"Odds API credits low: {num(remaining):.0f} left",
                             f"About {num(remaining) / max(1, len(odds_full) * len(omk)):.0f} more scan(s) "
                             "at tonight's size. Tell Claude when you want to pick a plan.")

    inj, hot, log = None, frozenset(), []
    if not args.no_injuries:
        playing = {t for g in kalshi_games(kalshi_by_stat).values() for t in (g["home"], g["away"])}
        if args.demo:
            inj, changes = demo_injuries()
        else:
            prev = load_state()
            inj = snapshot_injuries()
            changes = diff_injuries(prev, inj)
            save_state(inj, (prev or {}).get("changes", []) + changes)
            log = (prev or {}).get("changes", []) + changes
            cutoff = datetime.now(timezone.utc) - timedelta(hours=3)
            hot = frozenset(c["team"] for c in log if c.get("team")
                            and datetime.fromisoformat(c["time"]) >= cutoff)
            if prev is None:
                changes = None  # first run: baseline only
        if args.demo:
            hot = frozenset(c["team"] for c in changes)

    rows, unmatched, out_listed = scan(kalshi_by_stat, odds_full, args, inj, hot)
    if inj is not None:
        grade_rows(rows, odds_full, inj, log if not args.demo else changes, args)
    if unmatched and not args.demo:
        print(f"  ({unmatched} Kalshi markets skipped: game already started, outside --hours, or no book odds)")
    if inj is not None:
        print_injury_summary(inj, changes, playing, out_listed)
        if changes is None:
            print("  First run: injury baseline saved. Next run will report status changes.")
    print_table(rows, args.top)
    parlays = []
    if args.parlays:
        parlays = build_parlays([r for r in rows if r.get("grade", "A") == "A"], args)
        if not parlays:  # not enough A legs: allow B legs, and say so
            parlays = build_parlays([r for r in rows if r.get("grade", "A") in ("A", "B")], args)
            for p in parlays:
                p["with_b"] = True
    if args.parlays:
        print_parlays(parlays)
    ml_picks = []
    if "moneyline" in kalshi_by_stat:
        ml_picks = best_moneylines(kalshi_by_stat["moneyline"], odds_full, args, inj,
                                   log if not args.demo else (changes if inj is not None else []))
        for p in ml_picks:
            print(f"\nMoneyline pick: {leg_label(p)} {p['side']} {p['price']*100:.0f}¢ "
                  f"fair {p['fair']*100:.0f}% edge {p['roi']*100:+.1f}% [{p.get('grade', '')}]")
    if args.push and not args.demo:
        if not args.ml_only_push:
            push_edges(rows, parlays, args)
        push_moneyline(ml_picks, args)
    for p in ml_picks:
        rows = [r for r in rows if not (r["ticker"] == p["ticker"] and r["side"] == p["side"])]
        rows.append(dict(p, pick="ML" if datetime.now(ET).hour >= 17 else ""))
    if rows:
        path = args.csv or f"kalshi_nba_edges_{datetime.now():%Y%m%d_%H%M}.csv"
        write_csv(rows, path)
        print(f"\nSaved {len(rows)} rows to {path}")
    print("\nask/fair in ¢ per $1 contract · EV¢ = fair − ask − fee · gap = Kalshi line vs book line "
          "(0 = direct match; bigger = more model) · ¼K = quarter-Kelly bankroll %\n"
          "inj = player status (official·ESPN when they differ) · ⚡ = status change in this game in the last 3h\n"
          + "grd: " + GRADE_NOTE)


if __name__ == "__main__":
    main()
