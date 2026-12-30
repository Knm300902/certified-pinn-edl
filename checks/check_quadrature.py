"""Certificates of three trained networks on 24 to 192 quadrature cells per element."""

import sys

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[1] / "src"))
import torch

torch.set_default_dtype(torch.float64)
torch.set_num_threads(1)
import reduced1d as R
from train import *

for lam, S in ((1e-2, 1.0), (1e-3, 5.0), (1e-4, 10.0)):
    m = R.Reduced1D(dict(seed=0, lam=lam, K=S / lam, ver="v2", n=500))
    run_first_order(m.params, m.loss, 300, lr=1e-3, schedule="cosine")
    run_lbfgs(m.params, m.loss, max_iter=300, chunk=100, rel=0.0)
    v = [m.certificate(nsub=k) for k in (24, 48, 96, 192)]
    print(lam, S, ["%.10e" % c["eta"] for c in v], [c for c in ["%.3e" % v[1]["err_phi"], "%.3e" % v[1]["bound_rel"]]], len(m.xe))
