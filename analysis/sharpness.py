"""Table 'sharp': bound divided by true error for every layer thickness, and the number of distinct comparisons.
Uses only the stored runs (one csv file per suite, written by analyse.py).
Usage: python sharpness.py <folder with the csv files> <folder for sharp.tex>"""

import pathlib
import sys

import numpy as np
import pandas as pd

C, OUT = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
rd = lambda s: pd.read_csv(C / f"{s}.csv")
LAM = [0.1, 0.01, 0.001, 0.0001]  # the two-dimensional suites use 0.05 instead of 0.1


def num(x):
    if x < 10:
        return f"{x:.1f}"
    e = int(np.floor(np.log10(x)))
    v = round(x / 10**e, 1) * 10**e
    return f"{v:.0f}" if v < 1000 else rf"{v / 10**e:.1f}\cdot10^{e}"


def row(label, d, bound, err):
    d = d[np.isfinite(d[bound])]
    q = d[bound] / d[err]
    assert (q >= 1).all(), label
    c = []
    for l in LAM:
        g = q[(d.lam == l) | ((l == 0.1) & (d.lam == 0.05))]
        c.append(f"${num(g.median())}$ (${num(g.max())}$)" if len(g) else "--")
    n = d.groupby("lam").size()
    assert n.nunique() == 1
    print(label, "runs per lambda", n.iloc[0], "smallest ratio %.3f" % q.min())
    return f"{label} & {n.iloc[0]} & " + " & ".join(c)


e1, e2, e10, e5m = rd("e1"), rd("e2"), rd("e10b"), rd("e5m")
one = e2[e2.ver == "v2"]
three = e1[e1.form == "pnp"]
pot = e5m.drop_duplicates(["lam", "seed"]).copy()
pot["arate"] = (pot.rate - pot.Q_ref).abs()
rows = [
    row(r"Theorem~\ref{thm:pb}(i), $L^2$, plane wall, $S\le10$", one, "bound_abs", "err_abs"),
    row(r"Theorem~\ref{thm:pb}(ii), maximum norm, same runs", one, "bound_inf", "linf_abs"),
    row(r"Theorem~\ref{thm:three}, three fields, $K=2$", three, "bound_phi", "abs_phi"),
    r"\midrule",
    row(r"Proposition~\ref{prop:curved}, $L^2$, curved walls$^*$", e10, "bound_abs", "err_abs"),
    row(r"Proposition~\ref{prop:curved}, maximum norm$^*$", e10, "bound_inf", "linf_abs"),
    row(r"Proposition~\ref{prop:curved}, mean velocity$^*$", e10, "bound_U", "abs_U"),
    r"\midrule",
    row(r"Theorem~\ref{thm:2d}, potential$^*$", pot, "bound_phi", "abs_phi"),
    row(r"Theorem~\ref{thm:2d}, velocity$^*$", e5m, "bound_vel", "abs_vel"),
    row(r"Proposition~\ref{prop:rate}, mean velocity$^*$", pot, "rate_bound", "arate"),
]
t = "\\begin{tabular}{lccccc}\\toprule\nbound & runs per $\\lambda$ & $\\lambda=10^{-1}$ & $10^{-2}$ & $10^{-3}$ & $10^{-4}$\\\\\\midrule\n"
t += "\n".join(r if r == r"\midrule" else r + r"\\" for r in rows) + "\\bottomrule\n\\end{tabular}\n"
(OUT / "sharp.tex").write_text(t.replace("\\midrule\n", "\\midrule\n"), encoding="utf8")
print(t)

# distinct comparisons: runs that share one trained potential are counted once
allp = []
for s in ("e1", "e1a", "e1b", "e2", "e2b", "e3", "e3b", "e4", "e5", "e5m", "e6", "e10b"):
    d = rd(s)
    d["suite"] = s
    d["shape"] = d["shape"] if "shape" in d else ""
    d["K"] = d.K if "K" in d else d.get("S0", 0)
    if s == "e2b":
        d = d[np.isfinite(d.bound_rel) & (d.bound_rel > 0) & (d.eta / d.bound_rel > 0)]
        print("e2b with a defined certificate", len(d))
    allp.append(d[["suite", "lam", "K", "seed", "shape", "err_phi"]])
D = pd.concat(allp)
n = D.drop_duplicates(["lam", "K", "seed", "shape", "err_phi"])
print("stored runs", len(D), " distinct potentials", len(n))
m = pd.concat(
    [
        rd(s).assign(K=lambda d: d.K if "K" in d else d.S0, shape=lambda d: d["shape"] if "shape" in d else "")
        for s in ("e1a", "e2", "e4", "e6", "e10b")
    ]
)
m = m[np.isfinite(m.bound_inf) & np.isfinite(m.linf_abs)]
k = m.drop_duplicates(["lam", "K", "seed", "shape", "err_phi"])
assert (k.linf_abs <= k.bound_inf).all()
print("maximum norm", len(m), "distinct", len(k))
v = len(rd("e5")) + len(e5m)
print(
    "velocity",
    v,
    " curved mean velocity",
    len(e10),
    " mean velocity over heterogeneous walls",
    len(pot),
    " total",
    len(n) + len(k) + v + len(e10) + len(pot),
)
b = pd.concat([d[(d.form == "pnp") & (d.bc == "soft")] for d in (e1, rd("e1b"))]).drop_duplicates("file")
s = b[b.S < 0.3]
r = s.err_phi / np.sqrt(s.loss_cont / (2 * s.K**2 * s.lam**3))
print("law, S<0.3: runs", len(s), " median law/error %.2f" % (1 / r.median()), " largest error/law %.3f" % r.max())
