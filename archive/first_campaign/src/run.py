#!/usr/bin/env python3
"""Resumable driver.  One process per training run, one JSON (+ one NPZ) per finished run.

    python run.py --suite e1 e2 e3 --workers 20          # runs what is missing
    python run.py --suite all --status                   # progress only
    python run.py --suite all --quick --out ../smoke     # a few steps per run, checks the code
Interrupt at any time and start again with the same command: finished runs are skipped.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import multiprocessing as mp
import os
import platform
import sys
import time
import traceback
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))


def P(**kw):
    ks = list(kw)
    return [dict(zip(ks, v)) for v in itertools.product(*kw.values())]


def suites():
    S = {}
    seeds = [0, 1, 2, 3, 4]
    ten = list(range(10))
    # E1: formulation x constraint x points, no analytic information except in bc='layer'
    S["e1"] = [dict(kind="threefield", K=2.0, **c) for c in
               P(seed=seeds, lam=[0.1, 0.01, 0.001], form=["pnp", "flux", "pb"], bc=["soft", "poly", "layer"],
                 pts=["uniform", "clustered"])]
    # E1b: the manuscript's baseline over (lambda, K), for the loss-error law and thresholds
    S["e1b"] = [dict(kind="threefield", form="pnp", bc="soft", pts="uniform", **c) for c in
                P(seed=[0, 1, 2], lam=[0.1, 0.05, 0.02, 0.01, 0.005], K=[1.0, 2.0, 5.0, 10.0, 20.0, 50.0])]
    # E3: remedies that keep three fields
    e3 = []
    for c in P(seed=seeds, lam=[0.1, 0.01, 0.001]):
        b = dict(kind="threefield", K=2.0, bc="soft", **c)
        e3 += [dict(b, form="pnp", pts="uniform", weights="ntk"),
               dict(b, form="pnp", pts="uniform", opt="soap", adam=40000),
               dict(b, form="pnp", pts="clustered", opt="soap", adam=40000, weights="ntk"),
               dict(b, form="pnp", pts="clustered", scaled=True),
               dict(b, form="flux", pts="clustered", scaled=True),
               dict(b, form="flux", pts="clustered", scaled=True, opt="soap", adam=40000),
               dict(b, form="pb", pts="clustered", scaled=True)]
    S["e3"] = e3
    # E2: reduced PINN; original trial space (as published / equal budget) and the new one
    lamS = P(seed=ten, lam=[0.1, 0.01, 0.001, 0.0001], S=[0.5, 1.0, 2.0, 5.0, 10.0])
    e2 = []
    for c in lamS:
        b = dict(kind="reduced1d", seed=c["seed"], lam=c["lam"], K=c["S"] / c["lam"])
        e2 += [dict(b, ver="v1", n=200, adam=3000, lbfgs=25, loss="mean"),
               dict(b, ver="v1", n=500, adaptive=True), dict(b, ver="v2", n=500, adaptive=True)]
    S["e2"] = e2
    # E4: points, width, depth
    S["e4"] = [dict(kind="reduced1d", ver="v2", lbfgs=5000, lam=0.001, K=s / 0.001, seed=k, n=n)
               for s in (1.0, 5.0) for n in (100, 200, 500, 1000, 2000, 4000) for k in seeds]
    S["e4"] += [dict(kind="reduced1d", ver="v2", lbfgs=5000, lam=0.001, K=s / 0.001, seed=k, n=2000, width=w, depth=d)
                for s in (1.0, 5.0) for w in (20, 40, 80) for d in (2, 3, 4) for k in seeds if (w, d) != (40, 3)]
    # E5: 2D factorial
    S["e5"] = [dict(kind="flow2d", **c) for c in
               P(seed=seeds, lam=[0.05, 0.01, 0.001], pot=["layer", "poly"], vel=["split", "direct", "dirlay"])]
    # E6: reaction terms without an elementary closed form, both polarities
    e6 = []
    for c in P(seed=seeds, lam=[0.01, 0.001], S=[1.0, 3.0, 10.0]):
        for r, sg, nu in (("2to1", 1, 0.0), ("2to1", -1, 0.0), ("steric", 1, 0.05), ("steric", 1, 0.2)):
            e6.append(dict(kind="reduced1d", ver="v2", adaptive=True, n=500, seed=c["seed"], lam=c["lam"],
                           K=sg * c["S"] / c["lam"], reaction=r, nu=nu))
    S["e6"] = e6
    # E7: membrane with ion flux
    e7 = []
    for c in P(seed=seeds, lam=[0.1, 0.02, 0.01, 0.002, 0.001], K=[2.0, 5.0, 10.0]):
        b = dict(kind="membrane", **c)
        e7 += [dict(b, method="reduced", base="matched"), dict(b, method="reduced", base="linear"),
               dict(b, method="slotboom", base="linear"), dict(b, method="three", base="linear", adam=20000)]
    e7 += [dict(kind="membrane", method="reduced", base="matched", seed=s, lam=l, K=k)
           for s in seeds for l in (0.02, 0.01) for k in (20.0, 25.0)]
    S["e7"] = e7
    # E8: one network for all wall charges, packing fractions and Debye lengths
    S["e8"] = [dict(kind="param1d", seed=s, width=w) for s in seeds for w in (32, 64)]
    return S


def key(cfg):
    s = json.dumps(cfg, sort_keys=True)
    return hashlib.sha1(s.encode()).hexdigest()[:16]


def quick(c):
    c = dict(c)
    if c["kind"] == "flow2d":
        c["budget"] = (20, 10, 20, 10); c["ny"] = 40; c["nx"] = 8
    else:
        c["adam"], c["lbfgs"] = 60, 20
        if c["kind"] == "param1d":
            c["ntest"] = 5
        if c.get("adaptive"):
            c["max_rounds"] = 2
    return c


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
    for v in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
        os.environ[v] = "1"
    import numpy as np
    import torch
    torch.set_num_threads(1)
    mod = __import__(cfg["kind"])
    k = key(cfg)
    t = time.time()
    try:
        res, arr = mod.run(cfg)
        rec = dict(suite=suite, cfg=cfg, ok=True, res=res)
        tmp = out / f"{k}.tmp.npz"
        np.savez_compressed(tmp, **arr)
        os.replace(tmp, out / f"{k}.npz")
    except Exception:
        rec = dict(suite=suite, cfg=cfg, ok=False, error=traceback.format_exc())
    rec.update(started=t, wall=time.time() - t, host_py=platform.python_version(), torch=torch.__version__)
    tmp = out / f"{k}.tmp"
    tmp.write_text(json.dumps(rec, default=float))
    os.replace(tmp, out / (f"{k}.json" if rec["ok"] else f"{k}.fail"))
    return suite, k, rec["ok"], rec["wall"], cfg


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--suite", nargs="+", default=["all"])
    ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 4))
    ap.add_argument("--out", type=Path, default=HERE.parent / "results")
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--status", action="store_true")
    ap.add_argument("--max-seed", type=int, default=99)
    ap.add_argument("--limit", type=int, default=0, help="run at most this many jobs per suite")
    a = ap.parse_args()
    S = suites()
    names = list(S) if a.suite == ["all"] else a.suite
    jobs, tot = [], 0
    for s in names:
        d = a.out / s; d.mkdir(parents=True, exist_ok=True)
        cf = [c for c in S[s] if c["seed"] <= a.max_seed]
        cf = [quick(c) for c in cf] if a.quick else cf
        if a.limit:
            cf = cf[:: max(1, len(cf) // a.limit)][: a.limit]
        miss = [c for c in cf if not (d / f"{key(c)}.json").exists()]
        tot += len(cf)
        print(f"{s}: {len(cf) - len(miss)}/{len(cf)} done, {len(list(d.glob('*.fail')))} failed", flush=True)
        jobs += [(s, c, d) for c in miss]
    if a.status or not jobs:
        return
    # one seed of everything first, so that an interrupted campaign is still balanced
    jobs.sort(key=lambda j: j[1]["seed"])
    t0 = time.time(); n = 0
    with mp.get_context("spawn").Pool(a.workers, maxtasksperchild=8) as pool:
        for s, k, ok, w, c in pool.imap_unordered(work, jobs):
            n += 1
            el = time.time() - t0
            print(f"[{n}/{len(jobs)}] {s} {'ok  ' if ok else 'FAIL'} {w:7.0f}s  elapsed {el / 3600:.2f} h, "
                  f"left ~{el / n * (len(jobs) - n) / 3600:.2f} h  {c}", flush=True)


if __name__ == "__main__":
    main()
