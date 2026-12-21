#!/usr/bin/env python3
"""High-resolution figures for results/ribbon_graph/summary.json."""
import json
import math
import os
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

sys.path.insert(0, os.path.dirname(__file__))
from ribbon_graph_filling import RibbonMap  # noqa: E402

OUT = "visualizations/ribbon_graph"
DPI = 600
GCOL = {0: "#2a6fdb", 1: "#e07b00", 2: "#c2185b", 3: "#2e7d32"}
plt.rcParams.update({"font.size": 11, "axes.spines.top": False,
                     "axes.spines.right": False})


def save(fig, name):
    for ext in ("png", "pdf", "svg"):
        fig.savefig(os.path.join(OUT, f"{name}.{ext}"), dpi=DPI, bbox_inches="tight")
    plt.close(fig)


def chord_diagram(ax, rec):
    p, L = rec["pairing"], np.array(rec["lengths"])
    m = len(p)
    rm = RibbonMap(tuple(p), 8)
    side = L[rm.edge_of]
    start = np.r_[0, np.cumsum(side)[:-1]]
    cmap = plt.get_cmap("tab10")
    th = np.linspace(0, 2 * np.pi, 600)
    ax.plot(np.cos(th), np.sin(th), color="0.75", lw=1)
    for i in range(m):
        a0, a1 = start[i], start[i] + side[i]
        t = np.linspace(a0, a1, 60)
        c = cmap(rm.edge_of[i] % 10)
        ax.plot(np.cos(t), np.sin(t), color=c, lw=5, solid_capstyle="butt")
        if i < p[i]:
            j = p[i]
            mi, mj = (a0 + a1) / 2, start[j] + side[j] / 2
            P, Q = np.array([np.cos(mi), np.sin(mi)]), np.array([np.cos(mj), np.sin(mj)])
            s = np.linspace(0, 1, 80)[:, None]
            B = (1 - s) ** 2 * P + 2 * s * (1 - s) * 0.15 * (P + Q) + s ** 2 * Q
            ax.plot(B[:, 0], B[:, 1], color=c, lw=1.6, alpha=0.9)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title(f"genus {rec['genus']}, {rec['n_edges']} edges, V={rm.V}\n"
                 f"min deficit δ = {rec['best_opt_deficit']:.3f} "
                 f"({rec['best_opt_deficit'] / math.pi:.3f}π)", fontsize=10)


def main():
    os.makedirs(OUT, exist_ok=True)
    recs = json.load(open("results/ribbon_graph/summary.json"))["records"]

    # 1. deficit vs number of edges, by genus
    fig, ax = plt.subplots(figsize=(7.5, 4.8))
    for g in sorted({r["genus"] for r in recs}):
        rr = sorted([r for r in recs if r["genus"] == g], key=lambda r: r["n_edges"])
        n = [r["n_edges"] for r in rr]
        ax.plot(n, [r["best_opt_deficit"] / math.pi for r in rr], "o-", color=GCOL[g],
                lw=2, ms=7, label=f"genus {g} (optimised lengths)")
        ax.plot(n, [r["best_equal_weight_deficit"] / math.pi for r in rr], "x--",
                color=GCOL[g], alpha=0.5, lw=1)
    ax.axhline(0, color="k", lw=0.8)
    ax.set_xlabel("number of ribbon-graph edges n")
    ax.set_ylabel("isometry deficit  δ / π   (0 = genuine filling)")
    ax.set_title("Ribbon-graph limits never become isometric fillings\n"
                 "(dashed: equal edge lengths)")
    ax.legend(frameon=False)
    save(fig, "deficit_vs_edges")

    # 2. chord diagrams of the best map per genus (largest n available)
    best = {}
    for r in recs:
        g = r["genus"]
        if g not in best or r["best_opt_deficit"] < best[g]["best_opt_deficit"]:
            best[g] = r
    gs = sorted(best)
    fig, axs = plt.subplots(1, len(gs), figsize=(4.2 * len(gs), 4.6))
    for ax, g in zip(np.atleast_1d(axs), gs):
        chord_diagram(ax, best[g])
    fig.suptitle("Best one-face ribbon graphs: boundary circle coloured by edge, "
                 "chords join the two sides of each edge", fontsize=12)
    save(fig, "best_chord_diagrams")

    # 3. deficit heat maps d_S1 - d_G on the boundary circle
    fig, axs = plt.subplots(1, len(gs), figsize=(5.6 * len(gs), 4.6), layout="constrained")
    for ax, g in zip(np.atleast_1d(axs), gs):
        r = best[g]
        rm = RibbonMap(tuple(r["pairing"]), 60)
        M, pos = rm.deficit_matrix(np.array(r["lengths"]))
        im = ax.imshow(M / math.pi, origin="lower", cmap="magma", vmin=0,
                       extent=[0, 2, 0, 2], interpolation="nearest")
        ax.set_xlabel("x / π on boundary")
        ax.set_ylabel("y / π")
        ax.set_title(f"genus {g}: (d_S¹ − d_G)/π, max {M.max() / math.pi:.3f}",
                     fontsize=10)
        fig.colorbar(im, ax=ax, fraction=0.046)
    save(fig, "deficit_heatmaps")

    print({g: round(best[g]["best_opt_deficit"] / math.pi, 4) for g in gs})


if __name__ == "__main__":
    main()
