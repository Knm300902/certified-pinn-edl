"""E1 and E3: soft and hard constraints, three-field and reduced formulations, equal networks.

Unknowns: C1, C2, phi (forms 'pnp', 'flux') or phi alone (form 'pb').
 pnp  : residuals J1', J2', Poisson           (the usual PINN when bc='soft')
 flux : residuals J1, J2, Poisson             (first integral of Nernst-Planck; J=0 at the wall)
 pb   : residual of 2 lam^2 phi''=2 sinh(phi) (both ion fields eliminated)
bc     : 'soft'  penalties with unit weight;
         'poly'  exact constraints, lift psi=x(1-x)^2 (no knowledge of lambda);
         'layer' exact constraints, lift psi=-lam(exp(-x/lam)-exp(-1/lam)).
"""

from __future__ import annotations

import math
import time

import numpy as np
import torch

from nets import JetMLP, n_params
from reference import graded_breaks, ref_on
from train import run_first_order, run_lbfgs


def eval_grid(lam, sub=96, q=16):
    """Composite Gauss-Legendre rule graded to the layer: about 2e4 nodes."""
    b = graded_breaks(lam)
    b = np.concatenate([np.linspace(p, r, sub + 1)[:-1] for p, r in zip(b[:-1], b[1:])] + [[1.0]])
    g, w = np.polynomial.legendre.leggauss(q)
    h = np.diff(b)
    x = (b[:-1, None] + h[:, None] * (g + 1) / 2).ravel()
    return x, (h[:, None] * w / 2).ravel()


def points(kind, lam, n):
    t = np.linspace(0, 1, n)
    if kind == "uniform":
        return t
    g = max(4.5, -math.log(lam) + 0.4)
    return np.sinh(g * t) / np.sinh(g)


class ThreeField:
    def __init__(self, cfg):
        c = self.c = cfg
        self.lam, self.K = c["lam"], c["K"]
        self.S = self.lam * self.K
        self.form, self.bc, self.scaled = c["form"], c["bc"], c.get("scaled", False)
        torch.manual_seed(c["seed"])
        self.nf = 1 if self.form == "pb" else 3
        self.net = JetMLP(1, c.get("width", 20), c.get("depth", 5), n_nets=self.nf)
        self.params = list(self.net.parameters())
        self.x = torch.tensor(points(c["pts"], self.lam, c.get("n", 200)))
        self.w = None

    def raw(self, x):
        one, zero = torch.ones_like(x), torch.zeros_like(x)
        if self.scaled:  # logarithmic wall coordinate in [-1,1]
            a = 2 / math.log1p(1 / self.lam)
            r = 1 / (self.lam + x)
            jet = torch.stack([a * torch.log1p(x / self.lam) - 1, a * r, -a * r * r])
        else:
            jet = torch.stack([x, one, zero])
        u = self.net(jet[..., None])  # (nets, 3, n)
        if self.scaled:
            u = self.S * u
            if self.nf == 3:
                u = u.clone()
                u[1:, 0] = u[1:, 0] + 1.0
        return u

    def lift(self, x):
        if self.bc == "poly":
            return torch.stack([x * (1 - x) ** 2, (1 - x) * (1 - 3 * x), 6 * x - 4])
        e = torch.exp(-x / self.lam)
        return torch.stack([-self.lam * (e - math.exp(-1 / self.lam)), e, -e / self.lam])

    def fields(self, x):
        """phi and concentrations as jets; x[0]=0 and x[-1]=1 when constraints are exact."""
        if self.bc == "soft":
            u = self.raw(x)
            return u[0], [u[i] for i in range(1, self.nf)]
        ends = torch.tensor([0.0, 1.0])
        u = self.raw(torch.cat([ends, x]))
        E, u = u[:, :, :2], u[:, :, 2:]
        psi = self.lift(x)
        psi0 = 0.0 if self.bc == "poly" else -self.lam * (1 - math.exp(-1 / self.lam))
        one = torch.zeros_like(psi)
        one[0] = 1.0
        ph = u[0] - one * E[0, 0, 1] - (self.K + E[0, 1, 0]) * psi
        cs = []
        for i, Z in ((1, 1.0), (2, -1.0)):
            if self.nf == 1:
                break
            k = (Z * self.K * (1 + E[i, 0, 0] - E[i, 0, 1]) - E[i, 1, 0]) / (1 - Z * self.K * psi0)
            cs.append(one * (1 - E[i, 0, 1]) + u[i] + k * psi)
        return ph, cs

    def residuals(self, x):
        """List of residual vectors, then list of boundary residuals (scalars)."""
        ph, cs = self.fields(x)
        l2 = self.lam**2
        sp = 1 / self.S if self.scaled else 1.0
        if self.form == "pb":
            r = [sp * (2 * l2 * ph[2] - 2 * torch.sinh(ph[0]))]
        else:
            c1, c2 = cs
            r = [sp * (-2 * l2 * ph[2] - (c1[0] - c2[0]))]
            for c, Z in ((c1, 1.0), (c2, -1.0)):
                if self.form == "pnp":
                    s = l2 / self.S if self.scaled else 1.0
                    r.append(s * (c[2] + Z * (c[1] * ph[1] + c[0] * ph[2])))
                else:
                    s = self.lam / self.S if self.scaled else 1.0
                    r.append(s * (c[1] + Z * c[0] * ph[1]))
        b = []
        if self.bc == "soft":
            b = [(ph[1, 0] + self.K) * (1 / self.K if self.scaled else 1.0), sp * ph[0, -1]]
            if self.form != "pb":
                b += [sp * (c[0, -1] - 1) for c in cs]
            if self.form == "pnp":
                s = self.lam / self.S if self.scaled else 1.0
                b += [s * (c[1, 0] + Z * c[0, 0] * ph[1, 0]) for c, Z in zip(cs, (1.0, -1.0))]
        return r, b

    def loss(self, weights=None):
        r, b = self.residuals(self.x)
        t = [(q * q).mean() for q in r] + [q * q for q in b]
        if weights is not None:
            return sum(w * q for w, q in zip(weights, t))
        return sum(t)

    # NTK weights: lambda_i = sum_j tr K_jj / tr K_ii (Wang, Yu and Perdikaris, 2022)
    def ntk_weights(self):
        r, b = self.residuals(self.x)
        tr = []
        for q in r:
            n = q.numel()
            g = torch.autograd.grad(q, self.params, grad_outputs=torch.eye(n), is_grads_batched=True, retain_graph=True, allow_unused=True)
            tr.append(float(sum((h**2).sum() for h in g if h is not None)) / n)
        for q in b:
            g = torch.autograd.grad(q, self.params, retain_graph=True, allow_unused=True)
            tr.append(float(sum((h**2).sum() for h in g if h is not None)))
        s = sum(tr)
        return [s / max(t, 1e-300) for t in tr]

    @torch.no_grad()
    def evaluate(self, full=False):
        if not hasattr(self, "xe"):
            xe, we = eval_grid(self.lam, sub=48 if not full else 96)
            self.xe, self.we = torch.tensor(xe), torch.tensor(we)
            self.pe = torch.tensor(ref_on(self.lam, self.K, xe))
        x = torch.cat([torch.zeros(1), self.xe, torch.ones(1)])
        ph, cs = self.fields(x)
        nrm = lambda f: float(torch.sqrt((self.we * f * f).sum()))
        e = ph[0, 1:-1] - self.pe
        ref = nrm(self.pe)
        out = dict(
            err_phi=nrm(e) / ref,
            abs_phi=nrm(e),
            ref_phi=ref,
            linf_phi=float(e.abs().max() / self.pe.abs().max()),
            osc=float(ph[0].max() - ph[0].min()),
        )
        b0, b1 = float(ph[1, 0] + self.K), float(ph[0, -1])
        out.update(b0=b0, p1=b1)
        l2 = self.lam**2
        if self.nf == 3:
            for c, Z, nm in ((cs[0], -1.0, "c1"), (cs[1], 1.0, "c2")):
                q = torch.exp(Z * self.pe)
                out["err_" + nm] = nrm(c[0, 1:-1] - q) / nrm(q)
                out["errdev_" + nm] = nrm(c[0, 1:-1] - q) / nrm(q - 1)
            rp = -2 * l2 * ph[2] - (cs[0][0] - cs[1][0])
            s1 = [c[2] + Z * (c[1] * ph[1] + c[0] * ph[2]) for c, Z in zip(cs, (1.0, -1.0))]
            J = [c[1] + Z * c[0] * ph[1] for c, Z in zip(cs, (1.0, -1.0))]
            nr, ns = nrm(rp[1:-1]), [nrm(s[1:-1]) for s in s1]
            j0 = [float(j[0]) for j in J]
            c1 = [float(c[0, -1] - 1) for c in cs]
            out.update(
                n_rpo=nr,
                n_s1=ns[0],
                n_s2=ns[1],
                n_J1=nrm(J[0][1:-1]),
                n_J2=nrm(J[1][1:-1]),
                j01=j0[0],
                j02=j0[1],
                cb1=c1[0],
                cb2=c1[1],
                cmin=float(min(c[0].min() for c in cs)),
            )
            Lc = nr**2 + ns[0] ** 2 + ns[1] ** 2 + b0**2 + b1**2 + sum(v * v for v in j0 + c1)
            La = math.exp(min(out["osc"], 300.0))
            C2 = 0.25 + 11 / 9 * La**2 + (La * math.exp(min(abs(b1), 300.0)) + math.sqrt(self.lam)) ** 2 + 0.5 * self.lam**3
            out.update(loss_cont=Lc, bound_phi=math.sqrt(C2 * Lc))
        else:
            r = nrm(l2 * ph[2, 1:-1] - torch.sinh(ph[0, 1:-1]))
            out.update(n_rpb=r, bound_phi=r + self.lam**1.5 * abs(b0) / math.sqrt(2) + math.sqrt(self.lam) * abs(b1))
        return out

    def profile(self, n=400):
        x = np.unique(np.concatenate([[0.0], np.geomspace(1e-3 * self.lam, 1, n), np.linspace(0, 1, n)]))
        with torch.no_grad():
            ph, cs = self.fields(torch.tensor(x))
        return dict(x=x, phi=ph[0].numpy(), **{f"c{i + 1}": c[0].numpy() for i, c in enumerate(cs)})


def run(cfg):
    torch.set_default_dtype(torch.float64)
    t0 = time.perf_counter()
    m = ThreeField(cfg)
    hist = []

    def log(i, L):
        e = m.evaluate()
        hist.append([i, L, e["err_phi"], e.get("loss_cont", float("nan")), time.perf_counter() - t0])

    ada, lb = cfg.get("adam", 80000), cfg.get("lbfgs", 20000)
    W = {"w": None}
    hook = None
    if cfg.get("weights") == "ntk":

        def hook(i):
            if i % 1000 == 0:
                n = m.ntk_weights()
                W["w"] = n if W["w"] is None else [0.9 * a + 0.1 * b if i > 1000 else b for a, b in zip(W["w"], n)]

    f = lambda: m.loss(W["w"])
    opt = cfg.get("opt", "adam")
    every = max(1, ada // 40)
    run_first_order(
        m.params,
        f,
        ada,
        lr=cfg.get("lr", 1e-3 if opt == "adam" else 3e-3),
        opt=opt,
        schedule="step" if opt == "adam" else "cosine",
        log=log,
        log_every=every,
        weight_hook=hook,
    )
    a = m.evaluate()
    la = float(m.loss())
    ta = time.perf_counter() - t0
    # stage A: 5000 iterations; stage B: until it stops improving
    n1 = run_lbfgs(m.params, f, max_iter=min(5000, lb), chunk=1000 if lb >= 5000 else max(20, lb // 4), rel=-1.0, log=log, offset=ada)
    mid = m.evaluate()
    lm = float(m.loss())
    tm = time.perf_counter() - t0
    n2 = (
        run_lbfgs(m.params, f, max_iter=max(0, lb - 5000), chunk=1000, rel=0.02, log=log, offset=ada + n1, max_sec=cfg.get("max_sec", 3600))
        if lb > 5000
        else 0
    )
    out = m.evaluate(full=True)
    out.update(
        loss=float(m.loss()),
        err_adam=a["err_phi"],
        loss_adam=la,
        err_5k=mid["err_phi"],
        loss_5k=lm,
        t_adam=ta,
        t_5k=tm,
        lbfgs_iters=n1 + n2,
        params=n_params(m.net),
        time=time.perf_counter() - t0,
    )
    if W["w"] is not None:
        out["final_weights"] = [float(v) for v in W["w"]]
    return out, dict(history=np.array(hist), **m.profile())
