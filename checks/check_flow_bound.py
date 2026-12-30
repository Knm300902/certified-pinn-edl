"""Velocity bound of Theorem 4 for random states:  python checks/check_flow_bound.py <seed> <number of states>"""

import math
import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[1] / "src"))
import numpy as np
import torch

torch.set_default_dtype(torch.float64)
torch.set_num_threads(1)
from param2d import *

k = int(sys.argv[1])
rng = np.random.default_rng(k)
w1 = w2 = wx = 0
for t in range(int(sys.argv[2])):
    lam = math.exp(rng.uniform(math.log(1e-3), math.log(0.05)))
    z0 = rng.uniform(0.5, 2.5)
    al = rng.uniform(0, 0.8)
    L = rng.uniform(1, 4)
    m = Model(dict(seed=1000 * k + t, vel=("matched", "split")[t % 2]))
    a = 10 ** rng.uniform(-3, -0.3)
    b = 10 ** rng.uniform(-3, 0)
    with torch.no_grad():
        for p in m.np.parameters():
            p.add_(a * torch.randn_like(p))
        for p in m.nf.parameters():
            p.mul_(b)
    r = grid_eval(m, z0, al, L, lam)
    w1 = max(w1, r["abs_vel"] / r["bound_simple"])
    w2 = max(w2, r["abs_vel"] / r["bound_uniform"])
    if t < 5:
        print(
            f"lam {lam:.4f} err {r['abs_vel']:.2e} simple {r['bound_simple']:.2e} uniform {r['bound_uniform']:.2e} npb {r['n_rpb']:.1e} dx {r['n_dxr']:.1e} M {r['M']:.1f}"
        )
print("max ratio simple", w1, "uniform", w2)
