"""Cost of a classical solver for the 1D problem: second-order finite volumes, graded mesh, Newton.

python src/cost.py      writes results/cost/cost.json  (single thread, median of 7 solves)
"""

import json
import sys
import time
from pathlib import Path

import numpy as np
from scipy.linalg import solve_banded

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from reference import ref_on


def fv(lam, S, n):
    g = max(4.5, -np.log(lam) + 0.4)
    x = np.sinh(g * np.linspace(0, 1, n + 1)) / np.sinh(g)  # nodes
    d = np.diff(x)
    xm = np.concatenate([[0], (x[1:] + x[:-1]) / 2, [1]])
    vol = np.diff(xm)[:-1]
    l2 = lam**2
    p = 2 * np.arcsinh(S / 2) * np.exp(-x / lam)
    p[-1] = 0
    ab = np.zeros((3, n))
    it = 0
    while True:
        q = l2 * np.diff(p) / d
        F = np.concatenate([[q[0] + lam * S], np.diff(q)]) - vol * np.sinh(p[:-1])
        ab[1] = -l2 / d - np.concatenate([[0], l2 / d[:-1]]) - vol * np.cosh(p[:-1])
        ab[0, 1:] = l2 / d[:-1]
        ab[2, :-1] = l2 / d[:-1]
        s = solve_banded((1, 1), ab, -F)
        s *= min(1.0, 2.0 / np.abs(s).max())
        p[:-1] += s
        it += 1
        if np.abs(s).max() < 1e-11 or it > 60:
            return x, p, it


def main():
    out = []
    for lam in (1e-2, 1e-3, 1e-4):
        for S in (1.0, 5.0, 10.0):
            for n in (100, 200, 400, 800, 1600, 3200):
                ts = []
                for _ in range(7):
                    t = time.perf_counter()
                    x, p, it = fv(lam, S, n)
                    ts.append(time.perf_counter() - t)
                r = ref_on(lam, S / lam, x)
                w = np.gradient(x)
                out.append(
                    dict(lam=lam, S=S, n=n, it=it, t=float(np.median(ts)), err=float(np.sqrt((w * (p - r) ** 2).sum() / (w * r * r).sum())))
                )
    d = HERE.parent / "results" / "cost"
    d.mkdir(parents=True, exist_ok=True)
    (d / "cost.json").write_text(json.dumps(out, indent=1))
    for o in out:
        print(o)


if __name__ == "__main__":
    main()
