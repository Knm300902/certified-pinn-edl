#!/usr/bin/env python3
"""Tables, figures and LaTeX numbers of the paper, computed from the stored runs only.

    python analysis/analyse.py [results folder] [output folder]      (default: results, output)
Output: csv/*.csv (every run), tables/*.tex, figures/*.pdf, numbers.tex, checks.txt.
Medians are over seeds; the largest value follows in parentheses where a table shows two numbers.
"""

import json
import math
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
RES = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "results"
OUT = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "output"
for d in ("csv", "tables", "figures"):
    (OUT / d).mkdir(parents=True, exist_ok=True)

BLUE, ORANGE, AQUA, INK, GREY, GRID = "#257de0", "#f47230", "#00b894", "#191919", "#666666", "#e7e7e7"
plt.rcParams.update(
    {
        "font.family": "serif",
        "mathtext.fontset": "cm",
        "font.size": 8,
        "axes.labelsize": 8.5,
        "legend.fontsize": 7.5,
        "axes.edgecolor": "#c2c2c2",
        "axes.grid": True,
        "grid.color": GRID,
        "grid.linewidth": 0.6,
        "axes.axisbelow": True,
        "xtick.color": GREY,
        "ytick.color": GREY,
        "axes.labelcolor": INK,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "legend.frameon": False,
        "savefig.bbox": "tight",
        "savefig.pad_inches": 0.03,
        "pdf.fonttype": 42,
    }
)
NUM, CHECK = {}, []


def load(suite):
    rows = []
    for f in sorted((RES / suite).glob("*.json")):
        r = json.loads(f.read_text())
        if r.get("ok"):
            rows.append({**r["cfg"], **r["res"], "wall": r["wall"], "file": f.stem})
    d = pd.DataFrame(rows)
    if len(d):
        if "K" in d and "lam" in d:
            d["S"] = (d.K * d.lam).round(10)
        d.to_csv(OUT / "csv" / f"{suite}.csv", index=False)
    n = len(list((RES / suite).glob("*.fail")))
    CHECK.append(f"{suite}: {len(d)} runs, {n} failed")
    return d


def sci(v, d=1):
    """1.2e-5 as LaTeX; values from 0.1 to 100 in plain notation."""
    if v is None or not np.isfinite(v):
        return "--"
    if v == 0:
        return "0"
    if 0.0995 <= abs(v) < 100:
        return f"{v:.2g}" if abs(v) < 10 else f"{v:.0f}"
    e = math.floor(math.log10(abs(v)))
    m = v / 10**e
    if round(m, d) >= 10:
        m, e = m / 10, e + 1
    return rf"{m:.{d}f}\cdot10^{{{e}}}"


def cell(x, col="err_phi", rng=False):
    x = np.asarray(x[col] if isinstance(x, pd.DataFrame) else x, float)
    if not len(x):
        return "--"
    x = np.where(np.isfinite(x), x, np.inf)
    f = lambda v: f"${sci(v)}$" if np.isfinite(v) else "--"
    return f(np.median(x)) + (f" ({f(x.max())})" if rng else "")


def num(name, v, d=1):
    NUM[name] = sci(v, d) if not isinstance(v, str) else v


def table(name, head, rows, align):
    t = rf"\begin{{tabular}}{{{align}}}\toprule" + "\n" + head + r"\\\midrule" + "\n"
    t += "\n".join(r if r.startswith(r"\midrule") else r + r"\\" for r in rows) + "\n" + r"\bottomrule\end{tabular}" + "\n"
    (OUT / "tables" / f"{name}.tex").write_text(t)


def lam_tex(l):
    return f"${sci(l, 0)}$".replace(r"1\cdot", "") if l < 0.0995 else f"${l:g}$"


def save(fig, name):
    fig.savefig(OUT / "figures" / f"{name}.pdf")
    fig.savefig(OUT / "figures" / f"{name}.png", dpi=200)
    plt.close(fig)


def bound_check(d, name, err, bnd):
    d = d[np.isfinite(d[bnd])]
    if not len(d):
        return
    r = d[err] / d[bnd]
    CHECK.append(f"{name}: {len(d)} runs, violations {(r > 1 + 1e-9).sum()}, largest error/bound {r.max():.3g}, median {r.median():.3g}")
    NUM["viol" + name] = str(int((r > 1 + 1e-9).sum()))
    num("ratio" + name, r.max(), 2)


# ---------------------------------------------------------------- E1: formulation, constraint, points
FORM = {"pnp": "three fields, $\\nabla\\cdot J_i=0$", "flux": "three fields, $J_i=0$", "pb": "one field, PB"}
BC = {"soft": "soft", "poly": "exact, polynomial lift", "layer": "exact, layer lift"}
e1 = load("e1")
if len(e1):
    ls = sorted(e1.lam.unique())[::-1]
    rows = []
    for f in FORM:
        for b in BC:
            c = [cell(e1[(e1.form == f) & (e1.bc == b) & (e1.pts == p) & (e1.lam == l)]) for l in ls for p in ("uniform", "clustered")]
            rows.append((FORM[f] if b == "soft" else "") + " & " + BC[b] + " & " + " & ".join(c))
        if f != "pb":
            rows.append(r"\midrule")
    rows = [r for r in rows]
    h = "formulation & constraints & " + " & ".join(rf"\multicolumn{{2}}{{c}}{{$\lambda=$ {lam_tex(l)}}}" for l in ls)
    h += r"\\ & & " + " & ".join(["uniform & clustered"] * len(ls))
    table("e1", h, rows, "ll" + "cc" * len(ls))
    bound_check(e1, "ThreeField", "abs_phi", "bound_phi")
    # factorial decomposition of log10 error at each lambda
    y = np.log10(e1.err_phi.clip(1e-16))
    for l in ls:
        d = e1[e1.lam == l]
        y = np.log10(d.err_phi.clip(1e-16))
        tot = ((y - y.mean()) ** 2).sum()
        s = {f: sum(len(g) * (y[g.index].mean() - y.mean()) ** 2 for _, g in d.groupby(f)) / tot for f in ("form", "bc", "pts")}
        CHECK.append(f"e1 lam={l}: share of variance of log10 err: " + ", ".join(f"{k} {v:.2f}" for k, v in s.items()))

# ---------------------------------------------------------------- E1b: loss-error law
e1b = load("e1b")
parts = [d[(d.form == "pnp") & (d.bc == "soft")] for d in (e1, e1b) if len(d)]
if parts:
    d = pd.concat(parts, ignore_index=True)
    d["x"] = d.loss_cont / (d.K**2 * d.lam**3)
    fig, ax = plt.subplots(1, 2, figsize=(6.5, 2.6), gridspec_kw={"wspace": 0.3})
    a = ax[0]
    groups = (
        (d.S < 0.3, BLUE, "o", r"$S<0.3$"),
        ((d.S >= 0.3) & (d.S < 1.5), ORANGE, "s", r"$0.3\leq S<1.5$"),
        (d.S >= 1.5, AQUA, "^", r"$S\geq1.5$"),
    )
    for m, c, k, t in groups:
        a.loglog(d.x[m], d.err_phi[m], k, color=c, ms=4, mec="white", mew=0.4, label=t)
    lo, hi = d.x.min(), d.x.max()
    f0 = ROOT / "results" / "earlier" / "baseline_runs.csv"
    if f0.exists():  # runs of the earlier code, S < 2; the loss is the training loss
        old = pd.read_csv(f0)
        q = old.err_phi * old.ref_phi / old.bound_phi
        CHECK.append(f"earlier runs: {len(old)}, bound violated in {int((q > 1).sum())}, largest error/bound {q.max():.3g}")
        old = old[(old.lam * old.K < 1.99) & (old.min_c_negative == 0)]
        xo = old.loss / (old.K**2 * old.lam**3)
        lo, hi = min(lo, xo.min()), max(hi, xo.max())
        a.loglog(xo, old.err_phi, "x", color="#8c8c8c", ms=3, mew=0.7, zorder=1, label="earlier code")
    x = np.geomspace(max(lo / 3, 1e-12), hi * 3, 50)
    a.loglog(x, np.sqrt(x / 2), color=INK, lw=1.2, label="loss law")
    a.set_xlabel(r"continuous loss $\mathcal{L}/(K^2\lambda^3)$")
    a.set_ylabel(r"relative error of $\phi$")
    a.legend(loc="lower right", handletextpad=0.4)
    a = ax[1]
    q = d.groupby(["lam", "K"]).agg(e=("err_phi", "median"), S=("S", "first")).reset_index()
    lamc = {0.1: "#9dc8f7", 0.05: "#6aabf1", 0.02: "#338ced", 0.01: "#1b64be", 0.005: "#0e3d7e"}
    for l, g in q[q.lam.isin(lamc)].groupby("lam"):
        a.loglog(g.S, g.e, "o-", color=lamc[l], ms=3.5, lw=1.5, label=rf"$\lambda={l:g}$")
    a.set_xlabel(r"wall charge $S=\lambda K$")
    a.set_ylabel(r"relative error of $\phi$ (median)")
    a.set_ylim(1e-6, 1e5)
    a.legend(ncol=2, loc="upper left", columnspacing=1)
    save(fig, "loss_law")
    m = d.S < 0.3
    r = d.err_phi[m] / np.sqrt(d.x[m] / 2)
    CHECK.append(f"loss law, S<0.3: {m.sum()} runs, error/law median {r.median():.2f}, range {r.min():.2g} to {r.max():.2g}")
    if len(e1b):
        bound_check(e1b, "ThreeFieldMap", "abs_phi", "bound_phi")
        bad = d[(d.S >= 1.5)]
        CHECK.append(
            f"soft three-field, S>=1.5: {len(bad)} runs, cmin<0 in {(bad.cmin < 0).sum()}, |C(1)-1|>0.1 in {(np.maximum(bad.cb1.abs(), bad.cb2.abs()) > 0.1).sum()}, median err {bad.err_phi.median():.3g}"
        )

# ---------------------------------------------------------------- E3: remedies with three fields
e3 = load("e3")
if len(e3):
    for c in ("weights", "opt", "scaled"):
        if c not in e3:
            e3[c] = np.nan
    e3["arm"] = [
        f"{r.form}|{r.pts}|{'S' if r.scaled is True else ''}|{'ntk' if r.weights == 'ntk' else ''}|{'soap' if r.opt == 'soap' else ''}"
        for r in e3.itertuples()
    ]
    names = {
        "pnp|uniform||ntk|": "NTK weights",
        "pnp|uniform|||soap": "SOAP",
        "pnp|clustered||ntk|soap": "clustered points, NTK weights, SOAP",
        "pnp|clustered|S||": "clustered points, scaled variables",
        "flux|clustered|S||": "same, residual $J_i=0$",
        "flux|clustered|S||soap": "same, residual $J_i=0$, SOAP",
        "pb|clustered|S||": "same, one field (PB)",
    }
    ls = sorted(e3.lam.unique())[::-1]
    rows = []
    if len(e1):
        b = e1[(e1.form == "pnp") & (e1.bc == "soft") & (e1.pts == "uniform")]
        rows.append("none (baseline of Table~\\ref{tab:e1}) & " + " & ".join(cell(b[b.lam == l], rng=True) for l in ls))
    for k, t in names.items():
        g = e3[e3.arm == k]
        rows.append(t + " & " + " & ".join(cell(g[g.lam == l], rng=True) for l in ls))
    table("e3", "remedy & " + " & ".join(rf"$\lambda=$ {lam_tex(l)}" for l in ls), rows, "l" + "c" * len(ls))

# ---------------------------------------------------------------- E3b: single changes to the usual network
e3b = load("e3b")
if len(e3b):
    names = {
        "single": "single precision",
        "wbc=10": "boundary weight 10",
        "wbc=100": "boundary weight 100",
        "wbc=1000": "boundary weight 1000",
        "gradnorm": "gradient-norm balancing",
        "n": "2000 points",
        "width": "64 neurons per layer",
        "depth": "10 hidden layers",
        "fourier": "Fourier features",
        "positive": "$C_i=e^{N_i}$",
    }

    def change(r):
        if r.get("wbc", np.nan) == r.get("wbc", np.nan):
            return f"wbc={r['wbc']:g}"
        return next((k for k in ("single", "gradnorm", "n", "width", "depth", "fourier", "positive") if not pd.isna(r.get(k))), "")

    e3b["arm"] = [change(r) for r in e3b.to_dict("records")]
    cols = [(2.0, 0.01), (2.0, 0.001), (20.0, 0.1)]
    rows = []
    base = [d[(d.form == "pnp") & (d.bc == "soft") & (d.pts == "uniform")] for d in (e1, e1b) if len(d)]
    if base:
        b = pd.concat(base, ignore_index=True).drop_duplicates(["lam", "K", "seed"])
        rows.append("none & " + " & ".join(cell(b[(b.K == K) & (b.lam == l)], rng=True) for K, l in cols))
        rows.append(r"\midrule")
    for k, t in names.items():
        g = e3b[e3b.arm == k]
        if len(g):
            rows.append(t + " & " + " & ".join(cell(g[(g.K == K) & (g.lam == l)], rng=True) for K, l in cols))
            CHECK.append(
                f"e3b {k}: " + ", ".join(f"K={K:g} lam={l:g} median {g[(g.K == K) & (g.lam == l)].err_phi.median():.3g}" for K, l in cols)
            )
    table("e3b", "change & " + " & ".join(rf"$K={K:g}$, $\lambda=$ {lam_tex(l)}" for K, l in cols), rows, "lccc")
    bound_check(e3b, "ThreeFieldChanges", "abs_phi", "bound_phi")

# ---------------------------------------------------------------- Verification of the reference solutions
v = RES / "verification"
v = v if v.exists() else ROOT / "results" / "verification"
if v.exists():
    fl, mb = (json.loads((v / f"{n}.json").read_text()) for n in ("flow", "membrane"))
    rows = [
        f"{lam_tex(r['lam'])} & ${r['Nx']}\\times{r['Ny']}$ & "
        + " & ".join("$" + sci(e) + "$" for e in r["err"])
        + " & "
        + ("--" if r["order"][0] is None else ", ".join(f"{o:.2f}" for o in r["order"]))
        for r in fl
    ]
    table("verflow", r"$\lambda$ & cells & $\phi$ & $u$ & $v$ & order ($\phi$, $u$, $v$)", rows, "cccccc")
    top = [r for r in mb if r["N"] == 4001]
    rows = [
        f"{lam_tex(r['lam'])} & {r['K']:g} & "
        + " & ".join("$" + sci(e) + "$" for e in r["err"])
        + " & "
        + ", ".join(f"{o:.2f}" for o in r["order"])
        for r in top
    ]
    table("vermem", r"$\lambda$ & $K$ & $\phi$ & $C_1$ & $J$ & order ($\phi$, $C_1$, $J$)", rows, "cccccc")

# ---------------------------------------------------------------- E2: wall charge and layer thickness
e2 = load("e2")
if len(e2):
    if "adaptive" not in e2:
        e2["adaptive"] = np.nan
    e2["arm"] = np.where(e2.ver == "v2", "new", np.where(e2.adaptive == True, "unscaled, equal budget", "unscaled, short"))
    e2["bound_rel"] = e2.bound_rel.where(np.isfinite(e2.bound_rel), np.inf)
    ls, Ss = sorted(e2.lam.unique())[::-1], sorted(e2.S.unique())
    rows = []
    for arm in ("unscaled, short", "unscaled, equal budget", "new"):
        for i, S in enumerate(Ss):
            g = e2[(e2.arm == arm) & (e2.S == S)]
            rows.append(({"new": "present"}.get(arm, arm) if i == 0 else "") + f" & {S:g} & " + " & ".join(cell(g[g.lam == l]) for l in ls))
        if arm != "new":
            rows.append(r"\midrule")
    for i, S in enumerate(Ss):
        g = e2[(e2.arm == "new") & (e2.S == S)]
        if i == 0:
            rows.append(r"\midrule")
        rows.append(
            ("present, largest certificate" if i == 0 else "")
            + f" & {S:g} & "
            + " & ".join(f"${sci(g[g.lam == l].bound_rel.max())}$" if len(g[g.lam == l]) else "--" for l in ls)
        )
    table("e2", "trial space & $S$ & " + " & ".join(rf"$\lambda=$ {lam_tex(l)}" for l in ls), rows, "lc" + "c" * len(ls))
    n = e2[e2.arm == "new"]
    bound_check(e2, "OneField", "err_phi", "bound_rel")
    num("eTwoMax", n.err_phi.max())
    num("eTwoMed", n.err_phi.median())
    num("eTwoBoundMax", n.bound_rel.max())
    NUM["eTwoRuns"] = str(len(n))
    NUM["eTwoCert"] = f"{100 * (n.bound_rel <= 1e-2).mean():.0f}"
    num("eTwoTime", n.time.median())
    NUM["eTwoNmax"] = str(int(n.n_final.max()))
    for S in Ss:
        g = n[n.S == S]
        CHECK.append(
            f"e2 new S={S:g}: median err {g.err_phi.median():.3g} max {g.err_phi.max():.3g}, bound median {g.bound_rel.median():.3g} max {g.bound_rel.max():.3g}, n_final {sorted(g.n_final.unique())}, time {g.time.median():.0f}s"
        )
    fig, ax = plt.subplots(1, 2, figsize=(6.5, 2.7), sharey=True, gridspec_kw={"wspace": 0.08})
    for a, l in zip(ax, (1e-2, 1e-4) if 1e-4 in ls else ls[-2:]):
        for arm, c, k in (("unscaled, short", AQUA, "^"), ("unscaled, equal budget", ORANGE, "s"), ("new", BLUE, "o")):
            g = e2[(e2.arm == arm) & (e2.lam == l)].groupby("S").err_phi
            if len(g):
                q = g.median()
                a.loglog(q.index, q, k + "-", color=c, ms=4.5, lw=1.6, label={"new": "present, error"}.get(arm, arm))
                a.fill_between(q.index, g.min(), g.max(), color=c, alpha=0.15, lw=0)
        g = e2[(e2.arm == "new") & (e2.lam == l)].groupby("S").bound_rel.median()
        a.loglog(g.index, g, "--", color=BLUE, lw=1.2, label="present, certificate")
        a.set_title(rf"$\lambda=10^{{{round(math.log10(l))}}}$", fontsize=8.5)
        a.set_xlabel(r"wall charge $S$")
        a.set_xticks([0.5, 1, 2, 5, 10], ["0.5", "1", "2", "5", "10"])
        a.minorticks_off()
    ax[0].set_ylabel(r"relative error of $\phi$")
    fig.legend(*ax[0].get_legend_handles_labels(), loc="upper center", bbox_to_anchor=(0.5, -0.03), ncol=4)
    save(fig, "charge")

# ---------------------------------------------------------------- E2b: published layer-adapted networks
e2b = load("e2b")
if len(e2b) and len(e2):
    names = {"stretched": "stretched \\cite{hu2026unified}", "corrector": "corrector \\cite{gie2022semi}"}
    ls = sorted(e2b.lam.unique())[::-1]
    rows = []
    for k, t in list(names.items()) + [("new", "present")]:
        for i, S in enumerate(sorted(e2b.S.unique())):
            g = e2[e2.arm == "new"] if k == "new" else e2b[e2b.method == k]
            g = g[g.S == S]
            c = []
            for l in ls:
                q = g[g.lam == l]
                c += [cell(q), cell([q.err_phi.max()] if len(q) else []), cell(q, "bound_rel")]
            rows.append((t if i == 0 else "") + f" & {S:g} & " + " & ".join(c))
        if k != "new":
            rows.append(r"\midrule")
    h = (
        "network & $S$ & "
        + " & ".join(rf"\multicolumn{{3}}{{c}}{{$\lambda=$ {lam_tex(l)}}}" for l in ls)
        + r"\\ & & "
        + " & ".join(["median & largest & bound"] * len(ls))
    )
    table("e2b", h, rows, "lc" + "ccc" * len(ls))
    bound_check(e2b, "Published", "err_phi", "bound_rel")
    for k in names:
        g = e2b[e2b.method == k]
        CHECK.append(f"e2b {k}: median time {g.time.median():.0f}s, failures (err>0.1) {(g.err_phi > 0.1).sum()} of {len(g)}")

# ---------------------------------------------------------------- E4: collocation points and network size
e4 = load("e4")
if len(e4):
    for c, v in (("width", 40), ("depth", 3)):
        e4[c] = e4[c].fillna(v) if c in e4 else v
    a4 = e4[(e4.width == 40) & (e4.depth == 3)]
    fig, ax = plt.subplots(1, 2, figsize=(6.5, 2.5), sharey=True, gridspec_kw={"wspace": 0.08})
    for a, S in zip(ax, sorted(a4.S.unique())):
        g = a4[a4.S == S].groupby("n")
        for col, c, k, t in (("err_phi", BLUE, "o-", "error"), ("bound_rel", INK, "k--", "certificate")):
            q = g[col].median()
            a.loglog(q.index, q, k.replace("k", ""), color=c, ms=4.5, lw=1.5, label=t)
        q = np.sqrt(2 * g.loss.median())
        a.loglog(q.index, q, "s:", color=ORANGE, ms=4, lw=1.4, label="estimate from training loss")
        a.set_title(rf"$S={S:g}$", fontsize=8.5)
        a.set_xlabel("collocation points $n$")
    ax[0].set_ylabel("relative size")
    ax[0].legend()
    save(fig, "aliasing")
    w4 = e4[e4.n == 2000]
    rows = [
        f"${int(d)}\\times{int(w)}$ & "
        + " & ".join(cell(w4[(w4.width == w) & (w4.depth == d) & (w4.S == S)], rng=True) for S in sorted(w4.S.unique()))
        for d in (2, 3, 4)
        for w in (20, 40, 80)
    ]
    table("e4", "network & " + " & ".join(f"$S={S:g}$" for S in sorted(w4.S.unique())), rows, "l" + "c" * w4.S.nunique())
    bound_check(e4, "Points", "err_phi", "bound_rel")

# ---------------------------------------------------------------- E6: other electrolytes
e6 = load("e6")
if len(e6):
    e6["arm"] = [f"{r.reaction}|{'+' if r.K > 0 else '-'}|{r.nu:g}" for r in e6.itertuples()]
    names = {
        "2to1|+|0": "2:1 salt, $S>0$",
        "2to1|-|0": "2:1 salt, $S<0$",
        "steric|+|0.05": r"steric, $\nu=0.05$",
        "steric|+|0.2": r"steric, $\nu=0.2$",
    }
    rows = []
    Ss = sorted(e6.S.abs().unique())
    ls = sorted(e6.lam.unique())[::-1]
    for k, t in names.items():
        g = e6[e6.arm == k]
        for i, S in enumerate(Ss):
            c = []
            for l in ls:
                q = g[(g.S.abs() == S) & (g.lam == l)]
                c += [cell(q), cell(q, "bound_rel")]
            rows.append((t if i == 0 else "") + f" & {S:g} & {cell(g[g.S.abs() == S], 'm')} & " + " & ".join(c))
        if k != "steric|+|0.2":
            rows.append(r"\midrule")
    h = (
        "model & $|S|$ & $m$ & "
        + " & ".join(rf"\multicolumn{{2}}{{c}}{{$\lambda=$ {lam_tex(l)}}}" for l in ls)
        + r"\\ & & & "
        + " & ".join(["error & certificate"] * len(ls))
    )
    table("e6", h, rows, "lcc" + "cc" * len(ls))
    bound_check(e6, "Electrolytes", "err_phi", "bound_rel")
    num("eSixMax", e6.err_phi.max())
    num("eSixMed", e6.err_phi.median())

# ---------------------------------------------------------------- E10: curved cross-sections
# arm 'soft' comes from suite e10; the trial function that is smooth in x and y is suite e10b.
# The 60 'layer' runs of e10 are kept as a record only: for the ellipse that trial function is not in H^2 (see src/curved.py).
e10, e10b = load("e10"), load("e10b")
if len(e10b):
    e10 = pd.concat([e10, e10b], ignore_index=True)
if len(e10):
    e10["bU_rel"] = np.where(e10.U.abs() > e10.bound_U, e10.bound_U / (e10.U.abs() - e10.bound_U), np.inf)
    lay, soft, old = e10[e10.arm == "smooth"], e10[e10.arm == "soft"], e10[e10.arm == "layer"]
    rows = []
    for k, t in (("circle", "circle"), ("ellipse", "ellipse")):
        for S in sorted(e10.S0.unique()):
            for i, l in enumerate(sorted(e10.lam.unique())[::-1]):
                q = lay[(lay["shape"] == k) & (lay.S0 == S) & (lay.lam == l)]
                p = soft[(soft["shape"] == k) & (soft.S0 == S) & (soft.lam == l)]
                rows.append(
                    (f"{t} & {S:g}" if i == 0 else " & ")
                    + f" & {lam_tex(l)} & "
                    + " & ".join([cell(q), cell(q, "bound_rel"), cell(q, "err_U"), cell(q, "bU_rel"), cell(p)])
                )
        if k == "circle":
            rows.append(r"\midrule")
    h = r" & & & \multicolumn{2}{c}{potential} & \multicolumn{2}{c}{mean velocity} & soft constraints\\ cross-section & $S_0$ & $\lambda$ & error & certificate & error & certificate & error"
    table("e10", h, rows, "lcc" + "cc" * 2 + "c")
    bound_check(lay, "CurvedPotential", "abs_phi" if "abs_phi" in lay else "err_abs", "bound_abs")
    bound_check(lay, "CurvedVelocity", "abs_U", "bound_U")
    bound_check(lay, "CurvedMax", "linf_abs", "bound_inf")
    num("eTenMax", lay.err_phi.max())
    num("eTenBound", lay.bound_rel.max())
    rf = lay.bound_rel_fine / lay.bound_rel - 1
    ru = lay.bound_U_fine / lay.bound_U - 1
    ri = lay.bound_inf_fine / lay.bound_inf - 1
    CHECK.append(
        f"e10b on twice as many points: certificate changes by at most {rf.abs().max():.1e}, flow-rate bound {ru.abs().max():.1e}, maximum norm {ri.min():.1e}..{ri.max():.1e}"
    )
    ce = lay.bound_rel / lay.err_phi
    CHECK.append(
        f"e10b: err median of cells see table, max {lay.err_phi.max():.2e}; certificate max {lay.bound_rel.max():.2e}, ratio cert/err {ce.min():.2f}..{ce.max():.2f}; "
        f"tolerance reached {int((lay.bound_rel <= 1e-4).sum())}/{len(lay)}: {lay[lay.bound_rel <= 1e-4].groupby(['shape', 'S0', 'lam']).size().to_dict()}; "
        f"U err max {lay.err_U.max():.1e}, U cert max {lay.bU_rel.max():.1e}; min S on the grid {(lay.min_S / lay.S0).min():.3f} S0"
    )
    CHECK.append(f"e10 old arm (record only): err max {old.err_phi.max():.2e}, certificate max {old.bound_rel.max():.2e}")
    CHECK.append(
        f"e10: time smooth {lay.time.median() / 60:.1f} min, soft {soft.time.median() / 60:.1f} min, soft err {soft.err_phi.min():.2g}..{soft.err_phi.max():.2g}"
    )

# ---------------------------------------------------------------- E7: ion-selective wall
e7 = load("e7")
if len(e7):
    e7["arm"] = [r.method + ("|" + r.base if r.method == "reduced" else "") for r in e7.itertuples()]
    names = {
        "three": "three fields, soft",
        "slotboom": "two fields, exact constraints",
        "reduced|linear": "one field, linear base \\eqref{eq:mem}",
        "reduced|matched": "one field, matched base \\eqref{eq:matched}",
        "reduced|composite": "one field, composite base \\eqref{eq:composite}",
    }
    ls = sorted(e7.lam.unique())[::-1]
    for col, nm in (("err_phi", "e7phi"), ("err_J", "e7J")):
        rows = []
        for k, t in list(names.items()) + [("base", "composite base alone, no network")]:
            g = e7[e7.arm == ("reduced|composite" if k == "base" else k)]
            c = col + "_base" if k == "base" else col
            if not len(g) or c not in g:
                continue
            Ks = sorted(g.K.unique())
            if rows:
                rows.append(r"\midrule")
            for i, K in enumerate(Ks):
                rows.append((t if i == 0 else "") + f" & {K:g} & " + " & ".join(cell(g[(g.K == K) & (g.lam == l)], c) for l in ls))
        table(nm, "method & $K$ & " + " & ".join(rf"$\lambda=$ {lam_tex(l)}" for l in ls), rows, "lc" + "c" * len(ls))
    g = e7[e7.arm == "reduced|composite"]
    if len(g):
        num("eSevenMax", g.err_phi.max())
        num("eSevenMed", g.err_phi.median())
        num("eSevenJmax", g.err_J.max())
    r = e7[e7.method == "reduced"]
    q = r.werr / (np.array([v[0] for v in r.res]) / 2)
    CHECK.append(f"membrane weighted error / (R/2): max {q.max():.3g} (not covered by the theorem because J, A differ)")
    for k in names:
        for K in sorted(e7[e7.arm == k].K.unique()):
            h = e7[(e7.arm == k) & (e7.K == K)]
            CHECK.append(f"e7 {k} K={K:g}: median err {h.err_phi.median():.3g}, max {h.err_phi.max():.3g}, err_J max {h.err_J.max():.3g}")
    fig, ax = plt.subplots(1, 3, figsize=(6.5, 2.4), sharey=True, gridspec_kw={"wspace": 0.1})
    short = {"three": "three fields", "slotboom": "two fields", "reduced|composite": "one field"}
    for a, K in zip(ax, (2.0, 10.0, 20.0)):
        for k, c, mk in (("three", AQUA, "^"), ("slotboom", ORANGE, "s"), ("reduced|composite", BLUE, "o")):
            g = e7[(e7.arm == k) & (e7.K == K)].groupby("lam").err_phi
            if len(g):
                q = g.median()
                a.loglog(q.index, q, mk + "-", color=c, ms=4.5, lw=1.6, label=short[k])
                a.fill_between(q.index, g.min(), g.max(), color=c, alpha=0.15, lw=0)
        a.set_title(rf"$K={K:g}$", fontsize=8.5)
        a.set_xlabel(r"$\lambda$")
    ax[0].set_ylabel(r"relative error of $\phi$")
    ax[0].legend()
    save(fig, "membrane")

# ---------------------------------------------------------------- E1a: absolute thresholds of the optimisers
e1a = load("e1a")
if len(e1a):
    ls = sorted(e1a.lam.unique())[::-1]
    rows = []
    F = {"pnp": "three fields, $\\nabla\\cdot J_i=0$", "flux": "three fields, $J_i=0$", "pb": "one field, soft constraints"}
    t0 = e1a[e1a.kind == "threefield"]
    r0 = e1a[e1a.kind == "reduced1d"].copy()
    for f, t in F.items():
        g0 = t0[t0.form == f]
        g1 = e1[(e1.form == f) & (e1.bc == "soft") & (e1.pts == "uniform")] if len(e1) else e1
        for i, (g, n) in enumerate(((g0, "unchanged"), (g1, "scaled"))):
            rows.append((t if i == 0 else "") + f" & {n} & " + " & ".join(cell(g[g.lam == l]) if len(g) else "--" for l in ls))
    if len(r0) and len(e2):
        r0["S"] = (r0.lam * r0.K).round(6)
        for S in sorted(r0.S.unique()):
            g1 = e2[(e2.arm == "new") & (e2.S == S) & (e2.seed < 5)]
            for i, (g, n) in enumerate(((r0[r0.S == S], "unchanged"), (g1, "scaled"))):
                rows.append((f"present method, $S={S:g}$" if i == 0 else "") + f" & {n} & " + " & ".join(cell(g[g.lam == l]) for l in ls))
    table("e1a", "method & loss & " + " & ".join(rf"$\lambda=$ {lam_tex(l)}" for l in ls), rows, "ll" + "c" * len(ls))

# ---------------------------------------------------------------- E5: heterogeneous electroosmotic flow
e5 = load("e5")
if len(e5):
    P = {"layer": "layer", "poly": "polynomial"}
    V = {"split": "HS split", "dirlay": "direct, layer in.", "direct": "direct"}
    ls = sorted(e5.lam.unique())[::-1]
    rows = []
    for p in P:
        for v in V:
            g = e5[(e5.pot == p) & (e5.vel == v)]
            rows.append(
                (P[p] if v == "split" else "")
                + f" & {V[v]} & "
                + " & ".join(cell(g[g.lam == l], c) for l in ls for c in ("err_phi", "err_u", "err_v"))
            )
        if p == "layer":
            rows.append(r"\midrule")
    h = (
        "potential & velocity & "
        + " & ".join(rf"\multicolumn{{3}}{{c}}{{$\lambda=$ {lam_tex(l)}}}" for l in ls)
        + r"\\ & & "
        + " & ".join([r"$\phi$ & $u$ & $v$"] * len(ls))
    )
    table("e5", h, rows, "ll" + "ccc" * len(ls))
    bound_check(e5, "FlowPotential", "abs_phi", "bound_phi")
    bound_check(e5, "FlowVelocity", "abs_vel", "bound_vel")
    b = e5[(e5.pot == "layer") & (e5.vel == "split")]
    for c, n in (("err_phi", "Phi"), ("err_u", "U"), ("err_v", "V")):
        num("eFive" + n, b[c].max())
        num("eFiveMed" + n, b[c].median())
    num("eFiveBound", (b.bound_vel / b.ref_vel).median())
    num("eFiveTime", b.time.median() / 60)

# ---------------------------------------------------------------- E8: one network for a family
e8 = load("e8")
if len(e8):
    cols = [
        ("median_err", "median error"),
        ("p95_err", "95\\% quantile"),
        ("max_err", "largest error"),
        ("median_bound", "median certificate"),
        ("max_bound", "largest certificate"),
        ("t_query", "time per query (s)"),
        ("t_train", "training time (s)"),
    ]
    ws = sorted(e8.width.unique())
    table(
        "e8",
        "quantity & " + " & ".join(f"width {w}" for w in ws),
        [t + " & " + " & ".join(cell(e8[e8.width == w], c, rng=True) for w in ws) for c, t in cols],
        "l" + "c" * len(ws),
    )
    CHECK.append(f"e8: violations {int(e8.violations.sum())}, cert<1e-2 {e8.cert_1e2.mean():.3f}, cert<1e-3 {e8.cert_1e3.mean():.3f}")
    NUM["violParam"] = str(int(e8.violations.sum()))


# ---------------------------------------------------------------- E5m: mass-consistent split
e5m = load("e5m")
if len(e5m):
    ls = sorted(e5m.lam.unique())[::-1]
    rows = []
    for v, t in (("split", "\\eqref{eq:split}"), ("matched", "\\eqref{eq:msplit}")):
        for h, th in ((False, "uniform"), (True, "wall distance")):
            g = e5m[(e5m.vel == v) & (e5m.hardy == h)]
            rows.append(
                f"{t if not h else ''} & {th} & " + " & ".join(cell(g[g.lam == l], c) for l in ls for c in ("err_u", "err_v", "bvel_rel"))
            )
    h = (
        "split & weight & "
        + " & ".join(rf"\multicolumn{{3}}{{c}}{{$\lambda=$ {lam_tex(l)}}}" for l in ls)
        + r"\\ & & "
        + " & ".join([r"$u$ & $v$ & bound"] * len(ls))
    )
    table("e5m", h, rows, "ll" + "ccc" * len(ls))
    bound_check(e5m, "MatchedPotential", "abs_phi", "bound_phi")
    bound_check(e5m, "MatchedVelocity", "abs_vel", "bound_vel")
    b = e5m[(e5m.vel == "matched") & e5m.hardy]
    num("eFiveMV", b.err_v.max())
    num("eFiveMU", b.err_u.max())
    num("eFiveMB", b.bvel_rel.max())

# ---------------------------------------------------------------- E9: one network for a family of walls
e9 = load("e9")
if len(e9):
    q = [
        ("err_phi", "potential"),
        ("err_u", "axial velocity"),
        ("err_v", "transverse velocity ($\\alpha>0.1$)"),
        ("err_vel", "velocity vector"),
        ("err_rate", "mean velocity"),
        ("vmax_err", "largest transverse velocity ($\\alpha>0.1$)"),
        ("bphi_rel", "certificate, potential"),
        ("bvel_rel", "certificate, velocity"),
        ("rate_rel", "certificate, mean velocity"),
    ]
    table(
        "e9",
        "quantity & median over the test set & largest in the test set",
        [t + " & " + cell(e9[c + "_med"]) + " & " + cell(e9[c + "_max"]) for c, t in q],
        "lcc",
    )
    CHECK.append(
        f"e9: violations phi {int(e9.viol_phi.sum())} vel {int(e9.viol_vel.sum())} rate {int(e9.viol_rate.sum())}, training {e9.train_time.median() / 60:.0f} min, query {e9.t_query_med.median():.3f}s, reference {e9.t_ref_med.median():.3f}s"
    )

# ---------------------------------------------------------------- design chart and classical cost
f = RES / "design" / "chart.csv"
if f.exists():
    c = pd.read_csv(f)
    D = json.loads((RES / "design" / "design.json").read_text())
    fig, ax = plt.subplots(1, 2, figsize=(6.5, 2.6), gridspec_kw={"wspace": 0.32})
    for (C0, g), col in zip(c.groupby("C0_mM"), (BLUE, ORANGE, AQUA)):
        k = EPSVT = 1.0
        ax[0].plot(g.sigma_mC_m2, g.mobility_1e8, color=col, lw=1.8, label=f"{C0:g} mM")
        ax[0].plot(g.sigma_mC_m2, g.mobility_1e8 / g.U * g.S * (1 - g.lam), ":", color=col, lw=1)
        ax[1].loglog(g.sigma_mC_m2, (g.U - g.U_ref).abs() / g.U_ref, color=col, lw=1.6)
        ax[1].loglog(g.sigma_mC_m2, g.bound / (g.U - g.bound), "--", color=col, lw=1.2)
    ax[0].set_xscale("log")
    ax[0].set_ylim(0, c.mobility_1e8.max() * 1.15)
    ax[0].legend(title="salt")
    ax[0].set_xlabel(r"wall charge $\sigma$ (mC m$^{-2}$)")
    ax[0].set_ylabel(r"mean velocity / field ($10^{-8}$ m$^2$ V$^{-1}$s$^{-1}$)")
    ax[1].set_xlabel(r"wall charge $\sigma$ (mC m$^{-2}$)")
    ax[1].set_ylabel("relative error of the mean velocity")
    ax[1].plot([], [], color=GREY, lw=1.6, label="error")
    ax[1].plot([], [], "--", color=GREY, lw=1.2, label="certificate")
    ax[1].legend()
    save(fig, "design")
    CHECK.append("design: " + json.dumps(D))
f = RES / "cost" / "cost.json"
if f.exists():
    c = pd.DataFrame(json.loads(f.read_text()))
    g = c[c.err < 1e-4].groupby(["lam", "S"]).t.min()
    CHECK.append(f"classical solver below 1e-4 error: {1e3 * g.min():.2f} to {1e3 * g.max():.2f} ms")
    num("costFV", 1e3 * g.max())

(OUT / "numbers.tex").write_text("".join(rf"\newcommand{{\{k}}}{{{v}}}" + "\n" for k, v in NUM.items()))
(OUT / "checks.txt").write_text("\n".join(CHECK) + "\n")
print("\n".join(CHECK))
