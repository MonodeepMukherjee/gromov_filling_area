"""Charts for the Li-Yau / hypersphere study, from results/li_yau_hypersphere/*.json."""
import json
import math
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import LinearSegmentedColormap

ROOT = Path(__file__).resolve().parents[2]
RES, VIS = ROOT / "results/li_yau_hypersphere", ROOT / "visualizations/li_yau_hypersphere"
PI = math.pi
BG, INK, MUTED, GRID = "#0d0e1a", "#f2f3fa", "#b9bed7", "#2b2e45"
BLUE, ORANGE, AQUA = "#338ced", "#e76624", "#00a888"
plt.rcParams.update({
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG, "text.color": INK,
    "axes.labelcolor": MUTED, "xtick.color": MUTED, "ytick.color": MUTED, "axes.edgecolor": GRID,
    "grid.color": GRID, "axes.spines.top": False, "axes.spines.right": False, "font.size": 11,
    "axes.titlesize": 13, "axes.titleweight": "bold", "axes.titlelocation": "left",
    "savefig.dpi": 220, "legend.frameon": False})


def load(n):
    return json.loads((RES / f"{n}.json").read_text())


def tori():
    T = load("tori")
    xs, ys = sorted({r["x"] for r in T}), sorted({r["y"] for r in T})
    Z = np.full((len(ys), len(xs)), np.nan)
    C = Z.copy()
    for r in T:
        i, j = ys.index(r["y"]), xs.index(r["x"])
        Z[i, j], C[i, j] = r["sup"], r["sup"] / r["area"] - 1
    x2 = np.r_[xs, 1 - np.array(xs[:-1])[::-1]] - 0.5
    Z, C = (np.c_[M, M[:, :-1][:, ::-1]] for M in (Z, C))
    fig, ax = plt.subplots(1, 2, figsize=(14, 7.2), gridspec_kw=dict(width_ratios=[1, 1.15]))
    a = ax[0]
    im = a.contourf(x2 + 0.5, ys, Z, 40, cmap="plasma")
    # keep the fundamental domain |tau| >= 1, |tau - 1| >= 1
    u = np.linspace(0, 1, 201)
    a.fill_between(u, 0, np.sqrt(1 - np.minimum(u, 1 - u) ** 2), color=BG, lw=0)
    a.contour(x2 + 0.5, ys, C, [1e-4], colors="white", linewidths=1.8, linestyles="--")
    t = np.linspace(0, 2 * PI, 200)
    a.plot(0.5 + 0.5 * np.cos(t), 1 + 0.5 * np.sin(t), color="white", lw=1.6)
    a.set_ylim(0.8, 3)
    a.plot([0.5], [3 ** .5 / 2], "o", color="white", ms=8)
    a.plot([0, 1], [1, 1], "s", color="white", ms=7, clip_on=False)
    a.annotate("hexagonal torus\n4π²/√3 = 22.79", (0.5, 0.87), (0.5, 1.05), ha="center",
               fontsize=10, color="black")
    a.annotate("Clifford torus, 2π² = 19.74", (0.02, 1.0), (0.05, 1.62), fontsize=10,
               color="white", arrowprops=dict(arrowstyle="-", color="white"))
    a.text(0.5, 2.25, "off-centre maximum:\nthe flat map is not balanced", ha="center", fontsize=10.5)
    a.set(title="Bound on the conformal volume of a torus", xlabel="Re τ", ylabel="Im τ")
    fig.colorbar(im, ax=a, label="largest area over Möbius maps", ticks=range(15, 24))
    a = ax[1]
    R = [r for r in T if r["x"] == 0 and r["y"] >= 1]
    y = [r["y"] for r in R]
    a.plot(y, [r["sup"] for r in R], color=BLUE, lw=2.4, label="after Möbius optimisation (bound on $V_c$)")
    a.plot(y, [r["area"] for r in R], color=ORANGE, lw=2.4, label="area of the flat map, a = 0")
    a.plot(y, [r["lambda1_area"] / 2 for r in R], color=AQUA, lw=2.4,
           label="Li–Yau lower bound ½ λ₁ · area")
    a.axhline(4 * PI, color=MUTED, lw=1, ls=":")
    a.text(1.95, 4 * PI + .15, "4π (round sphere)", color=MUTED)
    a.grid(axis="y")
    a.set(title="Rectangular tori, τ = i·y", xlabel="aspect ratio y", ylabel="area", ylim=(5, 21))
    a.legend(loc="lower left")
    fig.text(0.01, 0.005, "Left: inside the solid circle (Montiel–Ros) the value equals the conformal "
             "volume. Dashed line: where the best Möbius map leaves the centre.", color=MUTED)
    fig.tight_layout(rect=(0, 0.03, 1, 1))
    fig.savefig(VIS / "06_torus_moduli.png")


def lawson():
    L = [r for r in load("lawson")]
    g = [r["genus"] for r in L]
    fig, ax = plt.subplots(1, 2, figsize=(14, 5.6))
    a = ax[0]
    a.axhline(8 * PI, color=MUTED, ls="--", lw=1.4)
    a.text(20, 8 * PI + .12, "8π, from the degree-2 map to S²", ha="right", color=MUTED)
    gg = np.linspace(1, 20, 200)
    a.plot(gg, 8 * PI * (1 - math.log(2) / (2 * (gg + 1))), color=ORANGE, lw=1.8,
           label="8π(1 − ln 2 / (2(g+1))), first-order expansion")
    a.plot(g, [r["area_extrapolated"] for r in L], "o", color=BLUE, ms=9, mec=BG, mew=1.5,
           label="computed area of ξ(g,1)")
    for r in L[:3]:
        a.annotate(f"{r['area_extrapolated']:.3f}", (r["genus"], r["area_extrapolated"]),
                   (9, -11), textcoords="offset points", fontsize=10)
    a.grid(axis="y")
    a.set(title="Conformal volume bound in the class of ξ(g,1)", xlabel="genus g", ylabel="area",
          ylim=(19, 26), xticks=[1, 2, 4, 6, 8, 10, 12, 16, 20])
    a.legend(loc="lower right")
    a = ax[1]
    a.step(range(1, 21), [8 * PI * ((k + 3) // 2) / (8 * PI) for k in range(1, 21)], where="mid",
           color=ORANGE, lw=2.2, label="any surface of genus g: 8π⌊(g+3)/2⌋")
    a.plot(g, [r["spectral_ceiling"] / (8 * PI) for r in L], "o-", color=BLUE, lw=2, ms=8, mec=BG,
           mew=1.5, label="conformal class of ξ(g,1): 2 · area")
    a.grid(axis="y")
    a.set(title="Upper bound on λ₁ · area", xlabel="genus g", ylabel="in units of 8π", ylim=(0, 12),
          xticks=[1, 2, 4, 6, 8, 10, 12, 16, 20])
    a.legend(loc="upper left")
    fig.tight_layout()
    fig.savefig(VIS / "07_lawson_bounds.png")


def fillings():
    F = load("fillings")
    cm = LinearSegmentedColormap.from_list("g", ["#28d782", "#14bef0", "#5a5aff", "#c83cf0",
                                                 "#ff3c78", "#ff8c1e", "#ffd632"])
    fig, ax = plt.subplots(1, 3, figsize=(15, 5.6), sharey=True)
    for a, n in zip(ax, (3, 4, 6)):
        for r in F:
            if r["sphere_dim"] == n:
                a.plot(np.array(r["history_steps"]) + 1, r["history"], color=cm(r["genus"] / 6),
                       lw=1.9, ls="-" if r["seed"] == 0 else (0, (4, 1.5)))
        a.axhline(1, color="white", lw=1.6)
        a.set_xscale("log")
        a.grid(axis="y")
        a.set(title=f"Fillings in S{'³⁴ ⁶'[n - 3]}", xlabel="descent step + 1")
    ax[0].set_ylabel("area / 2π")
    ax[0].set_ylim(0.85, 3.9)
    ax[0].text(1, 0.9, "hemisphere: area = 2π (lower bound, see README)", color=INK)
    ax[2].legend([plt.Line2D([], [], color=cm(k / 6), lw=3) for k in range(7)],
                 [f"genus {k}" for k in range(7)], ncol=2, loc="upper right")
    fig.text(0.01, 0.005, "42 random starts; solid and dashed are the two seeds. Every step is a "
             "valid filling with area ≥ 2π.", color=MUTED)
    fig.tight_layout(rect=(0, 0.035, 1, 1))
    fig.savefig(VIS / "08_filling_descent_chart.png")


if __name__ == "__main__":
    tori()
    lawson()
    fillings()
