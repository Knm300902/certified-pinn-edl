"""Finite-volume solution of the ion-selective wall against the spectral reference (several minutes)."""

import json
import sys
import time
from pathlib import Path

import numpy as np

H = Path(__file__).resolve().parent
sys.path[:0] = [str(H), str(H.parents[1] / "src")]
import membrane_sg as old

import reference as R

out = []
print(old.C1_MEM, old.C_BULK, old.LX)
for lam in (0.1, 0.01, 0.001):
    for K in (2.0, 10.0, 25.0):
        t = time.time()
        m, phi, c1, c2, J = R.solve_membrane(lam, K)
        Jr = float(np.median(J))
        prev = None
        for N in (1001, 2001, 4001):
            r = old.FDMMembraneSolver(lam, K, N=N).solve()
            P = m.interp_matrix(r["x"])
            w = np.zeros(N)
            h = np.diff(r["x"])
            w[:-1] += h / 2
            w[1:] += h / 2
            n = lambda a: np.sqrt((w * a * a).sum())
            e = [n(r["phi"] - P @ phi) / n(P @ phi), n(r["c1"] - P @ c1) / n(P @ c1), abs(r["J1"] / Jr - 1)]
            o = None if prev is None else [round(float(np.log2(a / b)), 2) for a, b in zip(prev, e)]
            prev = e
            out.append(dict(lam=lam, K=K, N=N, err=e, order=o, J=Jr))
            print(lam, K, N, ["%.2e" % x for x in e], o, "J %.8f" % Jr, flush=True)
        print("   %.0fs" % (time.time() - t), "spread J %.1e" % (np.ptp(J[2:-2]) / abs(Jr)), flush=True)
print(json.dumps(out))
