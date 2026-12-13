#!/usr/bin/env python3
"""
paper.py - paper trading for the Kalshi NBA scanner. No real money is touched.

  python paper.py log edges.csv   # turn the scan's edges into paper bets (+ the top parlay)
  python paper.py settle          # settle open paper bets from Kalshi's official results

Rules (fixed in advance so the test is honest):
  * Singles: every A- or B-grade edge with ROI >= 3% after fees and gap <= 2 (Kalshi line
    close to the book line). C-grade (wait/skip) bets are not taken. Flat $10 stake at the Kalshi ask at scan time, Kalshi fee included.
    Tier A = 5%+ edge (what gets pushed to your phone), tier B = 3-5%.
  * One bet per contract per side per day: a later scan showing the same edge is skipped.
  * Parlays: the top parlay from each scan, $5 stake. Kalshi prices combos by quote, so
    the price logged is the legs' asks multiplied (an estimate; the real quote may differ).
  * Safe parlays (tier S): 2 legs, each with an edge AND a 65%+ fair chance to hit, $5 stake.
    Pushed to your phone when a new one is found.
  * Settlement uses Kalshi's own market result. Voided markets refund the stake.
All bets go to paper_bets.csv, which the Google Sheet imports.
"""
import csv
import os
import re
import sys
import types
from datetime import datetime

import kalshi_nba_edge as k

FILE = "paper_bets.csv"
COLS = ["id", "placed_et", "type", "market", "game", "bet", "side", "tickers", "price", "fair",
        "edge", "tier", "contracts", "stake", "exp_profit", "status", "pnl", "settled_et", "inj", "note",
        "grade", "why"]
SINGLE_STAKE, PARLAY_STAKE = 10.0, 5.0
MIN_EDGE, MAX_GAP = 0.03, 2.0
SAFE_LEG_MIN_FAIR = 0.65


def load():
    if not os.path.exists(FILE):
        return []
    with open(FILE, newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def save(bets):
    with open(FILE, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=COLS, extrasaction="ignore")
        w.writeheader()
        w.writerows(bets)


def now_et():
    return datetime.now(k.ET).strftime("%Y-%m-%d %H:%M")


def f2(x):
    return f"{x:.4f}"


def read_edges(path):
    rows = []
    if not os.path.exists(path):
        return rows
    with open(path, newline="", encoding="utf-8") as f:
        for r in csv.DictReader(f):
            for c in ("price", "fee", "fair", "ev", "roi", "gap", "qkelly"):
                r[c] = float(r[c]) if r.get(c) not in (None, "") else 0.0
            r["books"] = int(float(r.get("books") or 0))
            r["inj"] = r.get("inj") or ""
            r["grade"], r["why"] = r.get("grade") or "", r.get("why") or ""
            r["team"] = r.get("team") or ""
            r["opp"], r["pick"] = r.get("opp") or "", r.get("pick") or ""
            m = re.match(r"^(.*) \d+\+ ", r["bet"]) if r["market"] != "spread" else None
            r["player"] = m.group(1) if m else None
            rows.append(r)
    return rows


def log(edges_path):
    bets = load()
    today = datetime.now(k.ET).strftime("%Y-%m-%d")
    taken = {(b["tickers"], b["side"]) for b in bets if b["placed_et"].startswith(today)}
    nid = len(bets) + 1
    rows = read_edges(edges_path)
    added = 0
    for r in rows:
        is_pick = r["pick"] == "ML"  # the nightly moneyline pick is always logged (tier M)
        if (r["ticker"], r["side"]) in taken or (not is_pick and (
                r["roi"] < MIN_EDGE or r["gap"] > MAX_GAP or r["grade"] == "C")):
            continue
        cost = r["price"] + r["fee"]
        n = SINGLE_STAKE / cost
        bets.append({"id": nid, "placed_et": now_et(), "type": "single", "market": r["market"],
                     "game": r["game"], "bet": k.leg_label(r), "side": r["side"], "tickers": r["ticker"],
                     "price": f2(r["price"]), "fair": f2(r["fair"]), "edge": f2(r["roi"]),
                     "tier": "M" if is_pick else ("A" if r["roi"] >= 0.05 else "B"), "contracts": f2(n), "stake": f2(SINGLE_STAKE),
                     "exp_profit": f2(n * r["fair"] - SINGLE_STAKE), "status": "open", "pnl": "",
                     "settled_et": "", "inj": r["inj"], "note": f"gap {r['gap']:g}, {r['books']} books",
                     "grade": r["grade"], "why": r["why"]})
        taken.add((r["ticker"], r["side"]))
        nid += 1
        added += 1
    base = dict(parlay_max_gap=MAX_GAP, parlay_yes_only=False, sgp=False, fee_rate=0.07,
                parlay_min_edge=0.05, parlays=1)
    a_rows = [r for r in rows if r["grade"] in ("A", "") and r["roi"] >= MIN_EDGE]  # A legs with a real edge
    best = k.build_parlays(a_rows, types.SimpleNamespace(max_legs=3, parlay_min_prob=0.08, **base))
    if not best:  # same fallback as the phone alert: allow B legs
        best = k.build_parlays([r for r in rows if r["grade"] in ("A", "B", "") and r["roi"] >= MIN_EDGE],
                               types.SimpleNamespace(max_legs=3, parlay_min_prob=0.08, **base))
        for p in best:
            p["with_b"] = True
    safe_rows = [r for r in a_rows if r["roi"] >= MIN_EDGE and r["fair"] >= SAFE_LEG_MIN_FAIR]
    safe = k.build_parlays(safe_rows, types.SimpleNamespace(max_legs=2, parlay_min_prob=0.0, **base))
    for p, tier, label in ((best[0] if best else None, "P", ""), (safe[0] if safe else None, "S", "safe ")):
        if not p:
            continue
        key = "|".join(f"{c['ticker']}:{c['side']}" for c in p["legs"])
        if (key, "COMBO") in taken:
            continue
        cost = p["est"] + k.fee_of(p["est"], 0.07)
        n = PARLAY_STAKE / cost
        bets.append({"id": nid, "placed_et": now_et(), "type": "parlay", "market": f"{p['n']}-leg {label}".strip(),
                     "game": " / ".join(c["game"] for c in p["legs"]),
                     "bet": " + ".join(k.leg_label(c) for c in p["legs"]), "side": "COMBO",
                     "tickers": key, "price": f2(p["est"]), "fair": f2(p["fair"]),
                     "edge": f2(p["ev"]), "tier": tier, "contracts": f2(n), "stake": f2(PARLAY_STAKE),
                     "exp_profit": f2(n * p["fair"] - PARLAY_STAKE), "status": "open", "pnl": "",
                     "settled_et": "", "inj": "",
                     "note": f"est. price; take only at <= {p['max']*100:.1f}c ({k.american(p['max'])})",
                     "grade": "", "why": "includes B legs" if p.get("with_b") else "built from A-grade legs"})
        taken.add((key, "COMBO"))
        nid += 1
        added += 1
        if tier == "S":
            k.notify(os.environ.get("NTFY_TOPIC"), f"Safe parlay ({p['fair']*100:.0f}% to hit)",
                     " + ".join(k.leg_label(c) for c in p["legs"]) +
                     f"\nBuild the combo; take it at {p['max']*100:.0f}¢ or less")
    save(bets)
    print(f"Paper trades: logged {added} new bet(s); {sum(b['status'] == 'open' for b in bets)} open.")


def market_result(ticker, cache):
    if ticker not in cache:
        try:
            data, _ = k.http_json(f"{k.KALSHI}/markets/{ticker}")
            m = data.get("market", {})
            res = (m.get("result") or "").lower()
            cache[ticker] = res if res in ("yes", "no", "void") else None
        except RuntimeError as e:
            print(f"  ! {ticker}: {e}")
            cache[ticker] = None
    return cache[ticker]


def settle():
    bets = load()
    cache, n = {}, 0
    for b in bets:
        if b["status"] != "open":
            continue
        legs = ([tuple(x.rsplit(":", 1)) for x in b["tickers"].split("|")] if b["type"] == "parlay"
                else [(b["tickers"], b["side"])])
        results = [market_result(t, cache) for t, _ in legs]
        if any(r is None for r in results):
            continue
        stake, contracts = float(b["stake"]), float(b["contracts"])
        if "void" in results:
            b["status"], pnl = "void", 0.0
        elif all(r == side.lower() for r, (_, side) in zip(results, legs)):
            b["status"], pnl = "won", contracts - stake
        else:
            b["status"], pnl = "lost", -stake
        b["pnl"], b["settled_et"] = f2(pnl), now_et()
        n += 1
    if n:
        save(bets)
    print(f"Paper trades: settled {n}; {sum(b['status'] == 'open' for b in bets)} still open.")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "log":
        log(sys.argv[2] if len(sys.argv) > 2 else "edges.csv")
    elif cmd == "settle":
        settle()
    else:
        sys.exit(__doc__)
