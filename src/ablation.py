"""E3b: single changes to the three-field PINN with soft constraints.

These are the diagnostic tests of the earlier study, repeated with the present optimiser settings.
The base case is ThreeField with form 'pnp', bc 'soft', 200 uniform points and 5 layers of 20 neurons.
wbc       : weight of all boundary terms
fourier   : inputs x, sin(2^k pi x), cos(2^k pi x), k=0..5
positive  : concentrations written as exp(network)
gradnorm  : boundary weight = |grad L_pde| / |grad L_bc|, averaged over training, kept in [1e-2, 1e4]
single    : training in single precision (same initial weights); errors are evaluated in double precision
n, width, depth, pts : as in ThreeField
"""

from __future__ import annotations

import math
import time
from contextlib import contextmanager

import numpy as np
import torch

from nets import JetMLP, n_params
from threefield import ThreeField
from train import run_first_order, run_lbfgs


class Ablation(ThreeField):
    def __init__(self, cfg):
        torch.set_default_dtype(torch.float64)
        super().__init__(dict(cfg, form="pnp", bc="soft"))
        self.wb = float(cfg.get("wbc", 1.0))
        self.fourier, self.positive = cfg.get("fourier", False), cfg.get("positive", False)
        if self.fourier:
            torch.manual_seed(cfg["seed"])
            self.net = JetMLP(13, cfg.get("width", 20), cfg.get("depth", 5), n_nets=3)
            self.params = list(self.net.parameters())
        self.dtype = torch.float32 if cfg.get("single") else torch.float64
        self.x = self.x.to(self.dtype)
        self.net.to(self.dtype)

    def raw(self, x):
        one, zero = torch.ones_like(x), torch.zeros_like(x)
        f = [torch.stack([x, one, zero])]
        if self.fourier:
            for k in range(6):
                a = math.pi * 2**k
                s, c = torch.sin(a * x), torch.cos(a * x)
                f += [torch.stack([s, a * c, -a * a * s]), torch.stack([c, -a * s, -a * a * c])]
        u = self.net(torch.stack(f, -1))
        if self.positive:
            c = torch.exp(u[1:, 0])
            u = torch.cat([u[:1], torch.stack([c, c * u[1:, 1], c * (u[1:, 2] + u[1:, 1] ** 2)], 1)])
        return u

    def parts(self):
        r, b = self.residuals(self.x)
        return sum((q * q).mean() for q in r), sum(q * q for q in b)

    def loss(self, weights=None):
        p, b = self.parts()
        return p + self.wb * b

    def balance(self, i):
        n = []
        for q in self.parts():
            g = torch.autograd.grad(q, self.params, allow_unused=True)
            n.append(math.sqrt(sum(float((h**2).sum()) for h in g if h is not None)))
        w = n[0] / max(n[1], 1e-300)
        self.wb = min(1e4, max(1e-2, w if i == 0 else 0.9 * self.wb + 0.1 * w))

    @contextmanager
    def double(self):
        self.net.to(torch.float64)
        try:
            yield
        finally:
            self.net.to(self.dtype)

    def evaluate(self, full=False):
        with self.double():
            return super().evaluate(full)

    def profile(self, n=400):
        with self.double():
            return super().profile(n)


def run(cfg):
    t0 = time.perf_counter()
    m = Ablation(cfg)
    hist = []

    def log(i, L):
        e = m.evaluate()
        hist.append([i, L, e["err_phi"], e["loss_cont"], time.perf_counter() - t0])

    ada, lb = cfg.get("adam", 80000), cfg.get("lbfgs", 20000)
    hook = (lambda i: m.balance(i) if i % 100 == 0 else None) if cfg.get("gradnorm") else None
    run_first_order(m.params, m.loss, ada, lr=1e-3, log=log, log_every=max(1, ada // 40), weight_hook=hook)
    a = m.evaluate()
    la = m.loss().item()
    ta = time.perf_counter() - t0
    n1 = run_lbfgs(m.params, m.loss, max_iter=min(5000, lb), chunk=1000 if lb >= 5000 else max(20, lb // 4), rel=-1.0, log=log, offset=ada)
    n2 = (
        run_lbfgs(m.params, m.loss, max_iter=lb - 5000, chunk=1000, rel=0.02, log=log, offset=ada + n1, max_sec=cfg.get("max_sec", 3600))
        if lb > 5000
        else 0
    )
    out = m.evaluate(full=True)
    out.update(
        loss=m.loss().item(),
        err_adam=a["err_phi"],
        loss_adam=la,
        t_adam=ta,
        lbfgs_iters=n1 + n2,
        wbc_final=m.wb,
        params=n_params(m.net),
        time=time.perf_counter() - t0,
    )
    return out, dict(history=np.array(hist), **m.profile())
