#!/usr/bin/env python3
"""Unpacks the stored training runs.

python scripts/unpack_results.py                     runs of the paper -> results/<suite>/
python scripts/unpack_results.py --first-campaign    also the discarded first campaign -> results/first_campaign/<suite>/
"""

import argparse
import hashlib
import re
import sys
import zipfile
from pathlib import Path

RESULTS = Path(__file__).resolve().parents[1] / "results"
MAIN = ("main_campaign_part1of2.zip", "main_campaign_part2of2.zip", "curved_smooth_and_e8_repeat.zip")
RUN = re.compile(r"(?:^|/)(e\d+[a-z]*(?:_repeat)?)/([0-9a-f]{16}\.(?:json|npz))$")


def verify():
    """Compares the archives with results/raw/SHA256SUMS."""
    for line in (RESULTS / "raw" / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        if hashlib.sha256((RESULTS / "raw" / name).read_bytes()).hexdigest() != digest:
            sys.exit(f"{name}: wrong checksum")


def unpack(name, target):
    n = 0
    with zipfile.ZipFile(RESULTS / "raw" / name) as z:
        for info in z.infolist():
            m = RUN.search(info.filename)
            if not m:
                continue  # logs, and results/cost and results/design, which are stored unpacked
            f = target / m[1] / m[2]
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_bytes(z.read(info))
            n += m[2].endswith(".json")
    print(f"{name}: {n} runs -> {target}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--first-campaign", action="store_true")
    a = ap.parse_args()
    verify()
    for name in MAIN:
        unpack(name, RESULTS)
    if a.first_campaign:
        unpack("first_campaign.zip", RESULTS / "first_campaign")
