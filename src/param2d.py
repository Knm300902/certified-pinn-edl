"""E9 (and the 'matched' arm of E5): heterogeneous electroosmotic flow with a mass-consistent split.

Unknown fields for zeta(x) = -z0 (1 + alpha cos(2 pi x/L)), H = 1:
    phi = lift + z0 g N_phi                                   as in flow2d (pot='layer')
    u = (phi - zeta)            + z0 b N_u
    v = -lam Q (zeta - phi) s   + z0 b N_v ,   Q = zeta'/(2 sinh(zeta/2)),  s = 1 - 2y/H
    p = -2 Q sinh(phi/2)        + 5 z0 N_p
The two extra terms are the transverse flow and the pressure that the Gouy-Chapman layer itself
induces when zeta varies (int_0^y d_x phi dy = lam Q (zeta - phi) in a flat layer).  They remove
the O(1) defect of the continuity equation inside the layer.
cfg['family']=False : one flow (z0, alpha, L, lam); True : one network for a four-parameter family.
"""

from __future__ import annotations

import math
import time

import numpy as np
import torch

from nets import JetMLP, jmul, n_params
from reference import eval_2d, graded_breaks, solve_2d
from train import run_first_order, run_lbfgs

LO = np.array([math.log(0.5), 0.0, math.log(1.0), math.log(2e-3)])  # z0, alpha, L, lam
HI = np.array([math.log(2.5), 0.8, math.log(4.0), math.log(5e-2)])
SC = lambda f: (f[0], f[1], f[2], f[3], f[4])


def infsup(L, H=1.0):
    q = 2 * math.pi * H / L
    return math.sqrt(0.5 * (1 - q / math.sinh(q)))


class Fields:
    """Geometry jets (value, x, y, xx, yy) for points with their own parameters."""

    def __init__(self, x, y, z0, al, L, lam, family):
        z, o = torch.zeros_like(x), torch.ones_like(x)
        fx = lambda v, d, dd: torch.stack([v, d, z, dd, z])
        fy = lambda v, d, dd: torch.stack([v, z, d, z, dd])
        k = 2 * math.pi / L
        c, s = torch.cos(k * x), torch.sin(k * x)
        c2, s2 = torch.cos(2 * k * x), torch.sin(2 * k * x)
        eb, et = torch.exp(-y / lam), torch.exp(-(1 - y) / lam)
        pair = lambda m: fy(eb**m + et**m, m / lam * (et**m - eb**m), (m / lam) ** 2 * (eb**m + et**m))
        p = math.pi
        sm = [
            fx(c, -k * s, -k * k * c),
            fx(s, k * c, -k * k * s),
            fx(c2, -2 * k * s2, -4 * k * k * c2),
            fx(s2, 2 * k * c2, -4 * k * k * s2),
            fy(2 * y - 1, 2 * o, z),
            fy(torch.sin(p * y), p * torch.cos(p * y), -p * p * torch.sin(p * y)),
            fy(torch.cos(p * y), -p * torch.sin(p * y), -p * p * torch.cos(p * y)),
        ]
        zj = -z0 * fx(1 + al * c, -al * k * s, -al * k * k * c)
        z3 = -z0 * al * k**3 * s  # zeta'''
        cst = lambda a: torch.stack([a * o, z, z, z, z])
        par = (
            [cst(torch.log(z0) / 0.8), cst(2.5 * al - 1), cst(torch.log(L) / 0.7 - 1), cst((torch.log(lam) + 4.6) / 1.6), zj / 3]
            if family
            else []
        )
        self.sm = torch.stack(sm + par, -1)
        self.la = torch.stack(sm + [pair(1), pair(2), pair(3)] + par, -1)
        one = fy(o, z, z)
        self.g = jmul(jmul(one - fy(eb, -eb / lam, eb / lam**2), one - fy(et, et / lam, et / lam**2), 2), pair(1), 2)
        self.b = fy(4 * y * (1 - y), 4 * (1 - 2 * y), -8 * o)
        self.base = jmul(zj, pair(1), 2) / (1 + torch.exp(-1 / lam))
        self.zeta = zj
        # Q = zeta' / (2 sinh(zeta/2)) and its x-derivatives
        a = zj[0] / 2
        sh = torch.sinh(a)
        ch = torch.cosh(a)
        r = 1 / (2 * sh)
        r1 = -ch / (4 * sh**2)
        r2 = (2 * ch**2 - sh**2) / (8 * sh**3)  # as functions of zeta
        z1, z2 = zj[1], zj[3]
        self.Q = fx(z1 * r, z2 * r + z1**2 * r1, z3 * r + 3 * z1 * z2 * r1 + z1**3 * r2)
        self.s = fy(1 - 2 * y, -2 * o, z)
        self.x, self.y, self.z0, self.lam, self.L = x, y, z0, lam, L


class Model:
    def __init__(self, cfg):
        torch.manual_seed(cfg["seed"])
        self.fam = cfg.get("family", False)
        self.vel = cfg.get("vel", "matched")
        self.lay = cfg.get("flow_layer", False)
        self.hardy = cfg.get("hardy", True)
        w, d, n = cfg.get("width", 40), cfg.get("depth", 3), 5 if self.fam else 0
        self.np = JetMLP(10 + n, w, d, zero_out=True, n_first=2)
        self.nf = JetMLP((10 if self.lay else 7) + n, w, d, n_nets=3, n_first=2, zero_out=self.fam)
        self.rng = np.random.default_rng(4000 + cfg["seed"])

    def phi(self, G):
        return G.base + G.z0 * jmul(G.g, self.np(G.la)[0], 2)

    def flow(self, G, ph):
        n = self.nf(G.la if self.lay else G.sm)
        U = ph - G.zeta + G.z0 * jmul(G.b, n[0], 2)
        V = G.z0 * jmul(G.b, n[1], 2)
        P = 5 * G.z0 * n[2]
        if self.vel == "matched":
            V = V - G.lam * jmul(jmul(G.Q, G.zeta - ph, 2), G.s, 2)
            a = ph[0] / 2
            sh, ch = torch.sinh(a), torch.cosh(a)
            q = torch.stack([sh, ch * ph[1] / 2, ch * ph[2] / 2])  # value, x, y of sinh(phi/2)
            P = torch.stack([P[0] - 2 * G.Q[0] * q[0], P[1] - 2 * (G.Q[1] * q[0] + G.Q[0] * q[1]), P[2] - 2 * G.Q[0] * q[2]])
        return U, V, P

    def r_pb(self, G, p):
        return G.lam**2 * (p[3] + p[4]) - torch.sinh(p[0])

    def r_flow(self, G, ph):
        U, V, P = self.flow(G, ph)
        return -P[1] + U[3] + U[4] - ph[3] - ph[4], -P[2] + V[3] + V[4], U[1] + V[2]

    # weights w: quadrature over the unit channel, already divided by the number of parameter sets
    def loss_pb(self, G, w):
        r = self.r_pb(G, self.phi(G))
        return (w * r * r / (G.lam * G.z0**2)).sum()

    def loss_flow(self, G, ph, w):
        rx, ry, D = self.r_flow(G, ph)
        d = torch.minimum(G.y, 1 - G.y) * 2 * math.pi
        m = torch.minimum(d, torch.ones_like(d)) ** 2 if self.hardy else 1.0  # wall-distance weight, see Theorem 4
        return (w / G.z0**2 * (m * (rx * rx + ry * ry) + 10 * D * D)).sum()

    def sample(self, np_, n, q=None, nx=None):
        q = LO + (HI - LO) * self.rng.random((np_, 4)) if q is None else np.tile(q, (np_, 1))
        z0, al, L, lam = np.exp(q[:, :1]), q[:, 1:2], np.exp(q[:, 2:3]), np.exp(q[:, 3:4])
        g = np.maximum(3.0, np.minimum(5.0, 0.5 * (-np.log(lam) + 2.5)))
        t = (np.stack([self.rng.permutation(n) for _ in range(np_)]) + self.rng.random((np_, n))) / n
        x = L * (np.arange(n) + self.rng.random((np_, 1))) / n
        th = np.tanh(g * (2 * t - 1))
        y = 0.5 * (1 + th / np.tanh(g))
        wy = g * (1 - th**2) / np.tanh(g)
        f = lambda a: torch.tensor(np.broadcast_to(a, x.shape).ravel().copy())
        y = np.clip(y, 1e-14, 1 - 1e-14)
        return Fields(f(x), f(y), f(z0), f(al), f(L), f(lam), self.fam), f(wy / n / np_)


def grid_eval(m, z0, al, L, lam, ref=True, nx=32, sub=3, ng=8):
    """Norms, certified bounds and (optionally) errors for one parameter set."""
    b = graded_breaks(lam, 0.5)
    b = np.concatenate([np.linspace(p, r, sub + 1)[:-1] for p, r in zip(b[:-1], b[1:])] + [[0.5]])
    g, wg = np.polynomial.legendre.leggauss(ng)
    h = np.diff(b)
    y = (b[:-1, None] + h[:, None] * (g + 1) / 2).ravel()
    wy = (h[:, None] * wg / 2).ravel()
    y, wy = np.concatenate([y, (1 - y)[::-1]]), np.concatenate([wy, wy[::-1]])
    x = np.arange(nx) * L / nx
    X, Y = [torch.tensor(v.ravel()) for v in np.meshgrid(x, y, indexing="ij")]
    W = np.tile(wy * L / nx, nx)
    f = lambda a: torch.full_like(X, float(a))
    t = time.perf_counter()
    with torch.no_grad():
        G = Fields(X, Y, f(z0), f(al), f(L), f(lam), m.fam)
        p = m.phi(G)
        rp = m.r_pb(G, p).numpy()
        U, V, P = m.flow(G, p)
        rx, ry, D = (v.numpy() for v in m.r_flow(G, p))
    nrm = lambda a: float(np.sqrt((W * a * a).sum()))
    dist = np.minimum(Y.numpy(), 1 - Y.numpy())
    npb, nr, nh, nD = nrm(rp), math.hypot(nrm(rx), nrm(ry)), math.hypot(nrm(dist * rx), nrm(dist * ry)), nrm(D)
    be = infsup(L)
    rho = min(nr / math.pi, 2 * nh)
    b1 = (rho + npb / (2 * lam) + 2 / be * nD) / math.pi  # simple form, contains 1/lam
    R = np.fft.rfft(rp.reshape(nx, -1), axis=0)
    kx = 2 * math.pi / L * np.arange(R.shape[0])[:, None]
    if nx % 2 == 0:
        kx[-1] = 0
    ndx = nrm(np.fft.irfft(1j * kx * R, n=nx, axis=0).ravel())  # d_x r_PB, spectrally on the periodic grid
    M = float(p[1].abs().max()) * math.exp(min(float(np.abs(rp).max()) / 2, 300.0))
    b2 = npb + (rho + 2 / be * (nD + ndx + M * npb)) / math.pi  # uniform in lam
    u, v = U[0].numpy(), V[0].numpy()
    sp = math.hypot(nrm(u), nrm(v))
    bv = min(b1, b2)
    out = dict(
        bound_simple=b1,
        bound_uniform=b2,
        n_dxr=ndx,
        M=M,
        n_rpb=npb,
        n_r=nr,
        n_hardy=nh,
        n_D=nD,
        beta=be,
        bound_phi=npb,
        bound_vel=bv,
        bphi_rel=npb / max(nrm(p[0].numpy()) - npb, 1e-300),
        bvel_rel=bv / (sp - bv) if sp > bv else math.inf,
        Q=float((W * u).sum() / L),
        Q_bound=bv / math.sqrt(L),
        t_query=time.perf_counter() - t,
    )
    # pump rate from the potential alone, Proposition 2: error <= mean |r_PB|
    out["rate"] = float((W * (p[0] - G.zeta[0]).numpy()).sum() / L)
    out["rate_bound"] = float((W * np.abs(rp)).sum() / L)
    if ref:
        t = time.perf_counter()
        sol = solve_2d(lam, z0=-z0, a=al, L=L, nx=48)
        pr, ur, vr = (a.ravel() for a in eval_2d(sol, x, y))
        out["t_ref"] = time.perf_counter() - t
        eu, ev, ep = nrm(u - ur), nrm(v - vr), nrm(p[0].numpy() - pr)
        out.update(
            err_phi=ep / nrm(pr),
            err_u=eu / nrm(ur),
            err_v=ev / max(nrm(vr), 1e-300),
            abs_phi=ep,
            abs_vel=math.hypot(eu, ev),
            err_vel=math.hypot(eu, ev) / math.hypot(nrm(ur), nrm(vr)),
            ref_vel=math.hypot(nrm(ur), nrm(vr)),
            Q_ref=float((W * ur).sum() / L),
            vmax=float(np.abs(v).max()),
            vmax_ref=float(np.abs(vr).max()),
        )
        out.update(
            err_rate=abs(out["rate"] - out["Q_ref"]) / abs(out["Q_ref"]),
            rate_rel=out["rate_bound"] / (abs(out["rate"]) - out["rate_bound"]),
        )
    return out


def run(cfg):
    torch.set_default_dtype(torch.float64)
    t0 = time.perf_counter()
    m = Model(cfg)
    hist, cur = [], {}
    pp, pf = list(m.np.parameters()), list(m.nf.parameters())
    log = lambda st: lambda i, l: hist.append([st, i, l, time.perf_counter() - t0])
    if not m.fam:  # one flow, same budgets as flow2d
        lam = cfg["lam"]
        q = np.array([math.log(2.0), 0.5, math.log(2.0), math.log(lam)])
        a1, l1, a2, l2 = cfg.get("budget", (2500, 1000, 3000, 1500))
        G, w = m.sample(cfg.get("nx", 20), cfg.get("ny", 160), q)
        run_first_order(pp, lambda: m.loss_pb(G, w), a1, lr=1e-3, schedule="cosine", log=log(0), log_every=250)
        run_lbfgs(pp, lambda: m.loss_pb(G, w), max_iter=l1, chunk=max(20, l1 // 4), rel=-1.0, log=log(0), offset=a1)
        with torch.no_grad():
            ph = m.phi(G).detach()
        run_first_order(pf, lambda: m.loss_flow(G, ph, w), a2, lr=1e-3, schedule="cosine", log=log(1), log_every=250)
        run_lbfgs(pf, lambda: m.loss_flow(G, ph, w), max_iter=l2, chunk=max(20, l2 // 4), rel=-1.0, log=log(1), offset=a2)
        out = grid_eval(m, 2.0, 0.5, 2.0, lam, nx=64, sub=4, ng=10)
        out.update(params=n_params(m.np) + n_params(m.nf), time=time.perf_counter() - t0)
        return out, dict(history=np.array(hist))
    a1, l1, a2, l2 = cfg.get("budget", (15000, 1500, 20000, 2000))
    np_, n = cfg.get("np", 24), cfg.get("n", 96)

    def draw(i):
        cur["G"], cur["w"] = m.sample(np_, n)
        if cur.get("flow"):
            with torch.no_grad():
                cur["ph"] = m.phi(cur["G"]).detach()

    run_first_order(
        pp, lambda: m.loss_pb(cur["G"], cur["w"]), a1, lr=2e-3, schedule="cosine", weight_hook=draw, log=log(0), log_every=500, best=False
    )
    GB, wB = m.sample(cfg.get("np_lb", 128), n)
    run_lbfgs(pp, lambda: m.loss_pb(GB, wB), max_iter=l1, chunk=250, rel=0.01, log=log(0), offset=a1)
    t1 = time.perf_counter() - t0
    cur["flow"] = True
    run_first_order(
        pf,
        lambda: m.loss_flow(cur["G"], cur["ph"], cur["w"]),
        a2,
        lr=2e-3,
        schedule="cosine",
        weight_hook=draw,
        log=log(1),
        log_every=500,
        best=False,
    )
    with torch.no_grad():
        phB = m.phi(GB).detach()
    run_lbfgs(pf, lambda: m.loss_flow(GB, phB, wB), max_iter=l2, chunk=250, rel=0.01, log=log(1), offset=a2)
    train = time.perf_counter() - t0
    rng = np.random.default_rng(24680)
    rows = []  # the same test set for every seed
    for q in LO + (HI - LO) * rng.random((cfg.get("ntest", 100), 4)):
        z0, al, L, lam = math.exp(q[0]), q[1], math.exp(q[2]), math.exp(q[3])
        o = grid_eval(m, z0, al, L, lam)
        rows.append(dict(z0=z0, alpha=al, L=L, lam=lam, **o))
    keys = list(rows[0])
    T = np.array([[r[k] for k in keys] for r in rows], float)
    c = lambda k: T[:, keys.index(k)]
    out = dict(train_time=train, time_pb=t1, params=n_params(m.np) + n_params(m.nf))
    for k in ("err_phi", "err_u", "err_vel", "err_rate", "bphi_rel", "bvel_rel", "rate_rel", "t_query", "t_ref"):
        out[k + "_med"], out[k + "_max"] = float(np.median(c(k))), float(c(k).max())
    big = c("alpha") > 0.1  # the transverse flow vanishes with alpha
    out["err_v_med"], out["err_v_max"] = float(np.median(c("err_v")[big])), float(c("err_v")[big].max())
    e = np.abs(c("vmax") / c("vmax_ref") - 1)[big]
    out["vmax_err_med"], out["vmax_err_max"] = float(np.median(e)), float(e.max())
    out["viol_phi"], out["viol_vel"] = int((c("abs_phi") > c("bound_phi")).sum()), int((c("abs_vel") > c("bound_vel")).sum())
    out["viol_rate"] = int((c("err_rate") > c("rate_rel")).sum())
    out["time"] = time.perf_counter() - t0
    st = {f"p{i}": p.detach().numpy() for i, p in enumerate(pp)} | {f"f{i}": p.detach().numpy() for i, p in enumerate(pf)}
    return out, dict(history=np.array(hist), table=T, keys=np.array(keys), **st)
