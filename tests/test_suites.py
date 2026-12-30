"""The run definitions in src/suites.py against the stored results: same configurations, no run missing, none left over."""

import json
import re
import zipfile
from collections import defaultdict
from pathlib import Path

from campaign import key
from suites import suites

RAW = Path(__file__).resolve().parents[1] / "results" / "raw"
MAIN = ("main_campaign_part1of2.zip", "main_campaign_part2of2.zip", "curved_smooth_and_e8_repeat.zip")


def test_every_stored_run_is_defined():
    stored = defaultdict(set)
    for name in MAIN:
        with zipfile.ZipFile(RAW / name) as z:
            for f in z.namelist():
                m = re.search(r"(e\d+[a-z]*(?:_repeat)?)/([0-9a-f]{16})\.json$", f)
                if m:
                    rec = json.loads(z.read(f))
                    assert rec["ok"] and key(rec["cfg"]) == m[2]
                    stored[m[1]].add(m[2])
    defined = {name: {key(c) for c in runs} for name, runs in suites().items()}
    assert defined == dict(stored)
    assert sum(map(len, suites().values())) == 2550
