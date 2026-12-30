"""Bound of the mean velocity over a heterogeneous wall for 24 random potentials."""

import math
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[1] / "src"))
import numpy as np
import torch

torch.set_default_dtype(torch.float64)
torch.set_num_threads(1)
from param2d import *

rng = np.random.default_rng(0)
worst = 0
for t in range(24):
    lam = math.exp(rng.uniform(math.log(2e-3), math.log(0.05)))
    z0 = rng.uniform(0.5, 2.5)
    al = rng.uniform(0, 0.8)
    L = rng.uniform(1, 4)
    m = Model(dict(seed=t))
    with torch.no_grad():
        for p in m.np.parameters():
            p.add_(10 ** rng.uniform(-3, -0.5) * torch.randn_like(p))
    b = graded_breaks(lam, 0.5)
    g, wg = np.polynomial.legendre.leggauss(12)
    h = np.diff(b)
    y = (b[:-1, None] + h[:, None] * (g + 1) / 2).ravel()
    wy = (h[:, None] * wg / 2).ravel()
    y, wy = np.concatenate([y, (1 - y)[::-1]]), np.concatenate([wy, wy[::-1]])
    nx = 32
    x = np.arange(nx) * L / nx
    X, Y = [torch.tensor(v.ravel()) for v in np.meshgrid(x, y, indexing="ij")]
    W = np.tile(wy * L / nx, nx)
    f = lambda a: torch.full_like(X, float(a))
    with torch.no_grad():
        G = Fields(X, Y, f(z0), f(al), f(L), f(lam), False)
        p = m.phi(G)
        r = m.r_pb(G, p).numpy()
    pr, ur, vr = [a.ravel() for a in eval_2d(solve_2d(lam, z0=-z0, a=al, L=L, nx=48), x, y)]
    e = p[0].numpy() - pr
    Qe = (W * ur).sum() / L
    Qt = (W * (p[0].numpy() + z0 * (1 + al * np.cos(2 * math.pi * np.tile(x[:, None], (1, len(y))).ravel() / L)))).sum() / L
    B = (W * abs(r)).sum() / L
    q = abs(Qt - Qe) / B
    worst = max(worst, q)
    if t < 4:
        print(f"{lam:.4f} {Qt - Qe:+.3e} bound {B:.3e}")
print("largest ratio", worst)
