#!/usr/bin/env python3
"""Decide whether this run should do the full edge scan.

GitHub runs scheduled jobs late or skips them, so instead of a fixed scan
time, every run checks: has the 1pm (or 5pm) ET scan happened yet today?
If not, and it's past that time, this run does it. last_scans.json (saved
in the repo) remembers which scans are done.

  python scan_due.py          -> prints scan=true|false and slots=... for $GITHUB_OUTPUT
  python scan_due.py mark     -> records the slots in $SLOTS as done today
"""
import json
import os
import sys
from datetime import datetime
from zoneinfo import ZoneInfo

SLOTS = [13, 17]          # ET hours: 1pm and 5pm scans
FILE = "last_scans.json"

now = datetime.now(ZoneInfo("America/New_York"))
today = now.strftime("%Y-%m-%d")
done = json.load(open(FILE)) if os.path.exists(FILE) else {}

if sys.argv[1:] == ["mark"]:
    slots = os.environ.get("SLOTS", "").split()
    done[today] = sorted(set(done.get(today, []) + slots))
    done = {d: v for d, v in sorted(done.items())[-7:]}
    json.dump(done, open(FILE, "w"), indent=1)
    print(f"marked {slots} for {today}")
else:
    due = [str(h) for h in SLOTS if now.hour >= h and str(h) not in done.get(today, [])]
    manual = os.environ.get("EVENT") == "workflow_dispatch"
    print(f"scan={'true' if (due or manual) else 'false'}")
    print(f"slots={' '.join(due) if due else 'manual'}")
