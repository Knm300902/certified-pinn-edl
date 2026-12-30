"""Three bounds on curved walls (L2, maximum, mean velocity) for 144 random states of the smooth trial function."""

import sys
from pathlib import Path

import numpy as np
import torch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
torch.set_default_dtype(torch.float64)
torch.set_num_threads(1)
from curved import Curved

worst = np.zeros(3)
for shape, b in (("circle", 1.0), ("ellipse", 0.5), ("ellipse", 0.2)):
    for lam in (0.05, 0.01):
        for S0 in (0.5, 3.0):
            m = Curved(dict(shape=shape, b=b, lam=lam, S0=S0, seed=0, arm="smooth", n=16))
            for k in range(12):
                torch.manual_seed(k)
                with torch.no_grad():
                    for p in m.params:
                        p.copy_(10.0 ** (-(k % 4)) * torch.randn_like(p))
                c = m.certificate(30, 40)
                worst = np.maximum(worst, [c["err_abs"] / c["bound_abs"], c["linf_abs"] / c["bound_inf"], c["abs_U"] / c["bound_U"]])
print("largest error/bound (L2, maximum, mean velocity):", worst.round(3))
assert (worst <= 1).all()
