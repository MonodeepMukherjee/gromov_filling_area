"""Figures for results/pseudo_anosov (run after pseudo_anosov_filling.py)."""
import json
import math
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

sys.path.insert(0, "scripts")
from pseudo_anosov_filling import SURFACES, axis_matrix, systole  # noqa: E402

OUT = "visualizations/pseudo_anosov"
DPI = 400
TWO_PI = 2 * math.pi
plt.rcParams.update({"font.size": 10, "axes.spines.top": False,
                     "axes.spines.right": False})
C = {"torus": "#2a6f97", "L3": "#c0504d", "ray": "#7f7f7f"}
NAME = {"torus": "torus, φ = [[2,1],[1,1]]",
        "L3": "genus-2 L, φ = [[5,2],[2,1]]"}


def fig_systole():
    fig, ax = plt.subplots(1, 2, figsize=(12, 4.2))
    for key in ["torus", "L3"]:
        P, lam = axis_matrix(SURFACES[key]["M"])
        T = math.log(lam)
        ts = np.linspace(0, 4 * T, 600)
        a = len(SURFACES[key]["sq"]) ** .5
        s = [systole(np.diag([math.exp(t), math.exp(-t)]) @ P) / a
             for t in ts]
        ax[0].plot(ts / T, s, color=C[key], lw=1.6, label=NAME[key])
    ts = np.linspace(0, 4, 400)  # x-axis: t in units of ln λ_torus
    s = [systole(np.diag([math.exp(t), math.exp(-t)])) for t in ts]
    ax[0].plot(ts, s, color=C["ray"], ls="--",
               lw=1.3, label="non-pA ray g_t·X0 (horizontal cylinders)")
    ax[0].set_xlabel("Teichmüller time t / ln λ")
    ax[0].set_ylabel("shortest saddle connection (area-normalised)")
    ax[0].set_title("A. φⁿ never reaches the thin part: the axis is a\n"
                    "closed geodesic in moduli space (period ln λ)")
    ax[0].legend(frameon=False, fontsize=8)
    g = np.arange(2, 8)
    ax[1].bar(g, TWO_PI * (2 * g - 1), color="#8c6bb1", width=.6,
              label="2π|χ(Σ_{g,1})| = 2π(2g−1)")
    ax[1].axhline(TWO_PI, color="k", lw=1, ls=":", label="2π (hemisphere)")
    ax[1].set_xlabel("genus g")
    ax[1].set_ylabel("area")
    ax[1].set_title("B. Route B: a pleated/hyperbolic fiber has area\n"
                    "2π(2g−1) ≥ 6π before any filling constraint")
    ax[1].legend(frameon=False, fontsize=8)
    fig.tight_layout()
    fig.savefig(f"{OUT}/pa_systole_and_routeB.png", dpi=DPI)


def load(key):
    return json.load(open(f"results/pseudo_anosov/{key}_axis.json"))


def fig_heat():
    fig, ax = plt.subplots(2, 2, figsize=(13, 9),
                           gridspec_kw={"height_ratios": [3, 2]})
    for c, key in enumerate(["torus", "L3"]):
        d = load(key)
        R = d["rows"]
        ts = sorted({r["t"] for r in R})
        fs = sorted({r["rfrac"] for r in R})
        Z = np.full((len(fs), len(ts)), np.nan)
        for r in R:
            Z[fs.index(r["rfrac"]), ts.index(r["t"])] = r["F"] / TWO_PI
        T = d["period"]
        x = np.array(ts) / T
        im = ax[0, c].pcolormesh(x, fs, np.log10(Z), cmap="viridis",
                                 shading="nearest")
        cs = ax[0, c].contour(x, fs, Z, levels=[1, 2, 4, 8], colors="w",
                              linewidths=.8)
        ax[0, c].clabel(cs, fmt=lambda v: f"{v:g}·2π", fontsize=7)
        cb = fig.colorbar(im, ax=ax[0, c])
        cb.set_label("log₁₀ (filling area / 2π)")
        ax[0, c].set_xlabel("t / ln λ  (two periods)")
        ax[0, c].set_ylabel("hole radius r / systole")
        ax[0, c].set_title(f"{NAME[key]}\nfilling area F(t, r) of X_t minus "
                           f"ball at the zero (N={d['N']})")
        mins = np.nanmin(Z, axis=0)
        ax[1, c].plot(x, mins, "o-", color=C[key], ms=3)
        ax[1, c].axhline(1, color="k", ls=":", lw=1)
        ax[1, c].set_ylim(0, max(mins) * 1.15)
        ax[1, c].set_xlabel("t / ln λ")
        ax[1, c].set_ylabel("min_r F / 2π")
        ax[1, c].set_title(f"best along the axis: {mins.min():.2f}·2π "
                           f"(conjecture threshold = 1)")
    fig.tight_layout()
    fig.savefig(f"{OUT}/pa_filling_heatmaps.png", dpi=DPI)


def fig_geometry():
    """Developed L at the best (t, r): squares, hole sectors, worst pair."""
    d = load("L3")
    best = min(d["rows"], key=lambda r: r["F"])
    P, lam = axis_matrix(SURFACES["L3"]["M"])
    t, r = best["t"], best["r"]
    A = np.array(best["chart"])
    fig, ax = plt.subplots(1, 2, figsize=(13, 6))
    pos = [(0, 0), (1, 0), (0, 1)]
    for (x0, y0) in pos:
        sqr = np.array([[x0, y0], [x0 + 1, y0], [x0 + 1, y0 + 1],
                        [x0, y0 + 1], [x0, y0]], float) @ A.T
        ax[0].fill(sqr[:, 0], sqr[:, 1], color="#f2e6d8", ec="#7a5c3e", lw=1)
        for cx in (x0, x0 + 1):
            for cy in (y0, y0 + 1):
                c = A @ np.array([cx, cy], float)
                ax[0].add_patch(plt.Circle(c, r, color="#c0504d", alpha=.35,
                                           lw=0))
    for p in best["worst"]:
        ax[0].plot(*p, "k*", ms=9)
    ax[0].set_aspect("equal")
    ax[0].set_title(f"genus-2 L on the φ-axis at t={t:.3f} (best F)\n"
                    f"r={r:.3f} ball at the 6π cone point (red)\n"
                    f"★ = worst boundary pair")
    for key, col in C.items():
        if key == "ray":
            continue
        R = load(key)["rows"]
        rho = [x["rho"] for x in R]
        f = [x["rfrac"] for x in R]
        ax[1].scatter(f, rho, s=6, color=col, alpha=.5, label=NAME[key])
    ax[1].set_yscale("log")
    ax[1].set_xlabel("hole radius r / systole")
    ax[1].set_ylabel("ρ = max d_∂ / d_M  (rescaling needed)")
    ax[1].set_title("Boundary distortion: thin handles create interior\n"
                    "shortcuts, they never lengthen boundary distances")
    ax[1].legend(frameon=False, fontsize=8)
    fig.tight_layout()
    fig.savefig(f"{OUT}/pa_geometry_distortion.png", dpi=DPI)


if __name__ == "__main__":
    import os
    os.makedirs(OUT, exist_ok=True)
    fig_systole()
    if len(sys.argv) > 1:
        fig_heat()
        fig_geometry()
