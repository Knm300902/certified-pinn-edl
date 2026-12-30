"""Finite-volume solution of the heterogeneous flow against the spectral reference:  python compare_flow.py 0.05"""

import json
import sys
import time
from pathlib import Path

import numpy as np

H = Path(__file__).resolve().parent
sys.path[:0] = [str(H), str(H.parents[1] / "src")]
import flow_mac as old

import reference as R

lam = float(sys.argv[1])
out = []
grids = [(32, 64), (64, 128), (128, 256)] if lam > 0.002 else [(48, 96), (96, 192), (192, 384)]
s = R.solve_2d(lam)
s2 = R.solve_2d(lam, nx=64, n=20)
prev = None
for Nx, Ny in grids:
    t = time.time()
    m = old.solve_mac_fvm_2d(lam, Nx, Ny)
    dt = time.time() - t
    p, u, v = R.eval_2d(s, m["x_c"], m["y_c"])
    p2, u2, v2 = R.eval_2d(s2, m["x_c"], m["y_c"])
    w = np.sqrt(m["hy"])[None]
    n = lambda a: np.linalg.norm(a * w)
    e = [n(a - b) / n(b) for a, b in zip((m["phi_c"], m["u_c"], m["v_c"]), (p, u, v))]
    sp = [n(a - b) / n(b) for a, b in zip((p2, u2, v2), (p, u, v))]
    o = [None] * 3 if prev is None else [float(np.log2(a / b)) for a, b in zip(prev, e)]
    prev = e
    out.append(dict(lam=lam, Nx=Nx, Ny=Ny, err=e, order=o, spec=sp))
    print(lam, Nx, Ny, ["%.3e" % x for x in e], o, ["%.1e" % x for x in sp], "%.1fs" % dt, flush=True)
print(json.dumps(out))
