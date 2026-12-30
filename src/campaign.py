#!/usr/bin/env python3
"""Runs the training runs of the paper (defined in suites.py), one process per run.

python src/campaign.py --status                          progress of every suite
python src/campaign.py --quick --limit 1 --out smoke     one shortened run per suite, checks the code
python src/campaign.py --suite e2 e7 --workers 8         runs what is missing in these suites
python src/campaign.py --workers 20                      all suites

Each run writes <out>/<suite>/<key>.json (configuration, errors, bounds) and <key>.npz (history, profiles).
Interrupt at any time and start again with the same command: finished runs are skipped.
"""

from __future__ import annotations

import os

for _v in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[_v] = "1"  # before numpy is loaded: one thread per worker, several threads are much slower

import argparse
import hashlib
import importlib
import json
import multiprocessing as mp
import platform
import sys
import time
import traceback
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from suites import quick, suites


def key(cfg):
    return hashlib.sha1(json.dumps(cfg, sort_keys=True).encode()).hexdigest()[:16]


def full_speed():
    """Windows moves windowless processes to efficiency cores; opt this process out of that."""
    if os.name != "nt":
        return
    import ctypes

    class State(ctypes.Structure):
        _fields_ = [("v", ctypes.c_ulong), ("control", ctypes.c_ulong), ("state", ctypes.c_ulong)]

    k = ctypes.windll.kernel32
    k.GetCurrentProcess.restype = ctypes.c_void_p
    s = State(1, 1, 0)
    k.SetProcessInformation(ctypes.c_void_p(k.GetCurrentProcess()), 4, ctypes.byref(s), ctypes.sizeof(s))


def work(job):
    full_speed()
    suite, cfg, out = job
    import numpy as np
    import torch

    import train

    torch.set_num_threads(1)
    train.ABSOLUTE = bool(cfg.get("absolute", False))  # a worker process serves several runs
    module = importlib.import_module(cfg["kind"])
    k = key(cfg)
    t = time.time()
    try:
        res, arrays = module.run(cfg)
        rec = dict(suite=suite, cfg=cfg, ok=True, res=res)
        tmp = out / f"{k}.tmp.npz"
        np.savez_compressed(tmp, **arrays)
        os.replace(tmp, out / f"{k}.npz")
    except Exception:
        rec = dict(suite=suite, cfg=cfg, ok=False, error=traceback.format_exc())
    rec.update(started=t, wall=time.time() - t, host_py=platform.python_version(), torch=torch.__version__)
    tmp = out / f"{k}.tmp"
    tmp.write_text(json.dumps(rec, default=float))
    os.replace(tmp, out / (f"{k}.json" if rec["ok"] else f"{k}.fail"))
    return suite, k, rec["ok"], rec["wall"], cfg


def main():
    S = suites()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--suite", nargs="+", default=["all"], choices=["all", *S], metavar="NAME", help="suites to run (default: all)")
    ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 4))
    ap.add_argument("--out", type=Path, default=HERE.parent / "results")
    ap.add_argument("--quick", action="store_true", help="a few training steps per run")
    ap.add_argument("--status", action="store_true", help="print the progress and stop")
    ap.add_argument("--max-seed", type=int, default=99)
    ap.add_argument("--limit", type=int, default=0, help="run at most this many runs per suite")
    a = ap.parse_args()
    jobs = []
    for s in S if "all" in a.suite else a.suite:
        d = a.out / s
        cfgs = [c for c in S[s] if c["seed"] <= a.max_seed]
        cfgs = [quick(c) for c in cfgs] if a.quick else cfgs
        if a.limit:
            cfgs = cfgs[:: max(1, len(cfgs) // a.limit)][: a.limit]
        missing = [c for c in cfgs if not (d / f"{key(c)}.json").exists()]
        print(f"{s}: {len(cfgs) - len(missing)}/{len(cfgs)} done, {len(list(d.glob('*.fail')))} failed", flush=True)
        jobs += [(s, c, d) for c in missing]
    if a.status or not jobs:
        return
    for d in {j[2] for j in jobs}:
        d.mkdir(parents=True, exist_ok=True)
    jobs.sort(key=lambda j: j[1]["seed"])  # one seed of everything first, so that an interrupted campaign is balanced
    t0 = time.time()
    failed = 0
    with mp.get_context("spawn").Pool(a.workers, maxtasksperchild=8) as pool:
        for n, (s, _, ok, wall, c) in enumerate(pool.imap_unordered(work, jobs), 1):
            failed += not ok
            el = time.time() - t0
            left = el / n * (len(jobs) - n) / 3600
            print(
                f"[{n}/{len(jobs)}] {s} {'ok  ' if ok else 'FAIL'} {wall:7.0f}s  elapsed {el / 3600:.2f} h, left ~{left:.2f} h  {c}",
                flush=True,
            )
    if failed:
        sys.exit(f"{failed} runs failed, see the .fail files in {a.out}")


if __name__ == "__main__":
    main()
