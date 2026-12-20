#!/usr/bin/env python3
"""300 DPI four-panel figure for the seven-hour adversarial search (results/intense_7hr)."""
import json
import math

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

import render_mcshane_coarea_ot_visuals as V  # noqa: E402  (dark style, tube embedding)
import run_7hr_adversarial_search as A  # noqa: E402

PI = math.pi
COL = {0: "#ffffff", 1: "#7df9ff", 2: "#ffd166", 3: "#ff6ec7", 4: "#9b5de5"}


def main():
    state = {int(k): v for k, v in json.load(open(f"{A.OUT}/state.json")).items()}
    tasks = [json.loads(x) for x in open(f"{A.OUT}/tasks.jsonl")]
    fig = plt.figure(figsize=(14, 11))

    ax = fig.add_subplot(2, 2, 1)
    for g, s in sorted(state.items()):
        h = np.array(s["history"])
        best = np.minimum.accumulate(h[:, 1])
        ax.plot(h[:, 0] / 3600, best, "-o", ms=3, color=COL[g], label=f"genus {g} (best obj)")
        ax.plot(h[:, 0] / 3600, h[:, 2], ".", ms=3, color=COL[g], alpha=0.5)
    ax.axhline(2 * PI, color="#ff4d4d", ls=":", label="$2\\pi$")
    ax.axhspan(2 * PI * 0.99, 2 * PI, color="#ff4d4d", alpha=0.12,
               label="mesh-error band (1%)")
    ax.set_xlabel("wall-clock hours")
    ax.set_ylabel("objective / validated area")
    ax.set_title("A  adversarial descent per genus (dots: area of each task's best)")
    ax.legend(fontsize=7)

    ax = fig.add_subplot(2, 2, 2, projection="3d")
    g = 2 if 2 in state else min(state)
    st = A.setup(g)
    u = st["B"] @ np.array(state[g]["theta"])
    X = V.vertex_xyz(st["S"])
    from mpl_toolkits.mplot3d.art3d import Poly3DCollection
    uT = u[st["T"]].mean(1)
    lim = max(1e-6, np.abs(uT).max())
    nrm = plt.Normalize(-lim, lim)
    cm = plt.get_cmap("coolwarm")
    ax.add_collection3d(Poly3DCollection(X[st["T"]], facecolors=cm(nrm(uT)), edgecolor="none"))
    ax.set_xlim(-1, 1)
    ax.set_ylim(-1, 1)
    ax.set_zlim(-0.1, 1.6)
    ax.set_box_aspect((1, 1, 0.8))
    ax.view_init(elev=38, azim=-60)
    ax.set_axis_off()
    plt.colorbar(plt.cm.ScalarMappable(norm=nrm, cmap=cm), ax=ax, shrink=0.55,
                 label="log conformal factor $u$")
    ax.set_title(f"B  optimized conformal factor, genus {g}\n"
                 f"area {state[g]['full']['area']:.4f}, defect "
                 f"{state[g]['full']['defect']:.3f} (handles schematic)")

    ax = fig.add_subplot(2, 2, 3)
    for g, s in sorted(state.items()):
        k = np.arange(len(s["lap"]))
        ax.plot(k, s["lap"], "-", color=COL[g], lw=1.1, label=f"g={g} Laplace (Neumann)")
        ax.plot(np.arange(len(s["stek"])), s["stek"], "--", color=COL[g], lw=1.0)
    kk = np.arange(25)
    ax.plot(kk, np.ceil(kk / 2), ":", color="#9aa0a6", label="hemisphere Steklov $\\lceil k/2\\rceil$")
    ax.set_xlabel("index $k$")
    ax.set_ylabel("eigenvalue (solid: Laplace, dashed: Steklov)")
    ax.set_title("C  bottom 25 Laplace–Beltrami and Steklov eigenvalues at the optimum")
    ax.legend(fontsize=6.5, ncol=2)

    ax = fig.add_subplot(2, 2, 4)
    for t in tasks:
        f = t["full"]
        ax.scatter(f["defect"], f["area"], s=10, color=COL[t["g"]], alpha=0.7)
    ax.axhline(2 * PI, color="#ff4d4d", ls=":")
    ax.axvline(0.02, color="#9aa0a6", ls="--", lw=0.8)
    ax.text(0.021, 2 * PI + 0.05, "admissible  ←", color="#9aa0a6", fontsize=7, ha="left")
    ax.set_xlabel("max boundary distance defect  $\\max(d_{S^1}-d_M)_+$")
    ax.set_ylabel("validated area")
    ax.set_title("D  area vs admissibility defect, every task's best state")
    for g in COL:
        ax.scatter([], [], color=COL[g], label=f"genus {g}")
    ax.legend(fontsize=7)

    fig.suptitle("Seven-hour adversarial search: conformal deformations of genus 0–4 fillings "
                 "under the boundary-isometry penalty", fontsize=12)
    fig.tight_layout()
    fig.savefig(A.FIG, dpi=300)
    print("saved", A.FIG)


if __name__ == "__main__":
    main()
