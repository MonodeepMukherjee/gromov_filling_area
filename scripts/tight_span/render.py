"""Figures for visualizations/tight_span. Usage: render.py"""
import json
import os

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.cm import ScalarMappable
from matplotlib.colors import LinearSegmentedColormap, Normalize
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

from common import HEXAGON
from field import RES, Calibration, hemisphere, pairing

VIS = os.path.join(RES, "..", "..", "visualizations", "tight_span")
BG, INK, DIM, GRID = "#12131a", "#f0f0f2", "#a5a7b4", "#2b2d3a"
BLUE, ORANGE, AQUA = "#338ced", "#e76624", "#00a888"
SEQ = LinearSegmentedColormap.from_list("blue", ["#143a6b", "#1b64be", "#519ced", "#cce3fd"])
PI = np.pi
LO = json.load(open(os.path.join(RES, "lower.json")))
UP = json.load(open(os.path.join(RES, "upper.json")))
H = {h["n"]: h["value"] for h in UP["hemisphere"]}
plt.rcParams.update({
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG, "text.color": INK,
    "axes.labelcolor": INK, "xtick.color": DIM, "ytick.color": DIM, "axes.edgecolor": GRID,
    "font.size": 13, "axes.spines.top": False, "axes.spines.right": False,
    "legend.frameon": False})


def save(fig, name):
    fig.savefig(os.path.join(VIS, name), dpi=200)
    plt.close(fig)
    print("wrote", name)


def surfaces():
    cal = Calibration()
    d = np.load(os.path.join(RES, "surface.npz"))
    fig = plt.figure(figsize=(15, 8.6))
    nm = Normalize(.9, 1)
    best = UP["surfaces"][-1]["value"]
    items = ((d["P"], d["T"].astype(int), f"Least-area surface: area at most {best:.4f}"),
             (*hemisphere(), f"Image of the hemisphere: area {H[3]:.4f}"))
    out = {}
    for k, (P, T, title) in enumerate(items):
        ax = fig.add_axes([.0 + .46 * k, .02, .46, .8], projection="3d")
        w, a = pairing(cal, P, T)
        rho = w / np.maximum(a, 1e-15)
        out[title] = (w.sum(), a.sum(), np.average(rho, weights=a), rho.min(), rho.max())
        ax.add_collection3d(Poly3DCollection(P[T], facecolors=SEQ(nm(rho)), lw=0,
                                             antialiased=False))
        for i in range(3):
            for s in ((-1, -1), (-1, 1), (1, -1), (1, 1)):
                e = np.insert(np.array([s, s], float), i, [-1, 1], axis=1)
                ax.plot(*e.T, color="#5a5d70", lw=1)
        L = np.vstack([HEXAGON, HEXAGON[:1]])
        ax.plot(*L.T, color=ORANGE, lw=3, zorder=10)
        ax.scatter(*HEXAGON.T, color=ORANGE, s=45, depthshade=False, zorder=11)
        ax.set(xlim=(-1, 1), ylim=(-1, 1), zlim=(-1, 1))
        ax.set_box_aspect((1, 1, 1), zoom=1.04)
        ax.view_init(24, -62)
        ax.axis("off")
        fig.text(.23 + .46 * k, .82, title, ha="center", fontsize=15)
    cb = fig.colorbar(ScalarMappable(nm, SEQ), cax=fig.add_axes([.935, .2, .013, .5]),
                      extend="min")
    cb.outline.set_visible(False)
    cb.set_label("calibration / area (1 = fully calibrated)")
    fig.text(.03, .945, "In the tight span of six points, the hemisphere is not the cheapest "
             "filling", fontsize=20, weight="bold")
    fig.text(.03, .905, "E(X₆) is a single cube-shaped cell. Orange: the boundary circle, now a "
             "hexagon through the six points.", fontsize=13, color=DIM)
    save(fig, "00_surfaces.png")
    for t, v in out.items():
        print(t, v)


def bounds():
    fig, ax = plt.subplots(figsize=(12, 7.2))
    fig.subplots_adjust(.08, .11, .8, .83)
    ax.axhline(H[3], color=AQUA, lw=2)
    ax.plot([u["triangles"] for u in UP["surfaces"]], [u["value"] for u in UP["surfaces"]],
            "o-", color=ORANGE, lw=2, ms=8, mec=BG, mew=1.5)
    ax.plot([u["cells"] for u in LO], [u["value"] for u in LO], "o-", color=BLUE, lw=2, ms=8,
            mec=BG, mew=1.5)
    ax.set_xscale("log")
    ax.set(ylim=(4.57, 4.9), xlim=(5, 13000), xlabel="cells of the mesh", ylabel="area")
    ax.grid(axis="y", color=GRID, lw=.8)
    ax.set_axisbelow(True)
    ax.tick_params(length=0)
    tr = ax.get_yaxis_transform()
    ax.text(1.01, H[3] + .003, f"hemisphere {H[3]:.4f}", transform=tr, va="bottom")
    ax.text(1.01, 4.7075, f"surfaces ≤ {UP['surfaces'][-1]['value']:.4f}", transform=tr,
            va="center")
    ax.text(1.01, 4.687, f"calibrations ≥ {LO[-1]['value']:.4f}", transform=tr, va="center")
    ax.annotate("one constant 2-form\n4π³/27 = 4.5935", (6, LO[0]["value"]), (11, 4.585),
                color=INK, va="center", arrowprops=dict(arrowstyle="-", color=DIM))
    ax.annotate("fillings (upper bounds)", (24, UP["surfaces"][1]["value"]), (34, 4.88))
    ax.annotate("calibrations that vary\nfrom cell to cell (lower bounds)", (162, 4.688),
                (200, 4.655), va="center")
    fig.text(.08, .93, "Varying the calibration closes the gap, but below the hemisphere",
             fontsize=19, weight="bold")
    fig.text(.08, .885, "Least filling area in E(X₆), bounded from both sides. Gromov's value "
             "2π = 6.2832 is far above this plot.", fontsize=13, color=DIM)
    save(fig, "01_bounds.png")


def ceiling():
    fig, ax = plt.subplots(figsize=(12, 7.2))
    fig.subplots_adjust(.08, .11, .84, .83)
    n = np.array(sorted(H))
    v = np.array([H[k] for k in n])
    ax.axhline(2 * PI, color=DIM, lw=1.5)
    ax.plot(n, v, "o-", color=AQUA, lw=2, ms=8, mec=BG, mew=1.5)
    ax.plot([2, 3], [PI**3 / 8, LO[-1]["value"]], "D", color=ORANGE, ms=8, mec=BG, mew=1.5)
    ax.set_xscale("log", base=2)
    ax.set_xticks([2, 3, 4, 8, 16, 32, 64, 128], [2, 3, 4, 8, 16, 32, 64, 128])
    ax.minorticks_off()
    ax.set(ylim=(3.6, 6.5), xlabel="n (2n equally spaced boundary points)", ylabel="area")
    ax.grid(axis="y", color=GRID, lw=.8)
    ax.set_axisbelow(True)
    ax.tick_params(length=0)
    ax.text(1.01, 2 * PI, "2π", transform=ax.get_yaxis_transform(), va="center")
    ax.text(9, 5.6, "hemisphere seen from 2n points:\nno calibration of E(X₂ₙ) can do better",
            va="center")
    ax.text(3.2, 4.62, "least filling area, n = 2 and 3", va="top")
    fig.text(.08, .93, "Every finite n stays below 2π, by about 4.54 / n", fontsize=19,
             weight="bold")
    fig.text(.08, .885, "Ceiling for any calibration in the tight span of 2n points.",
             fontsize=13, color=DIM)
    save(fig, "02_ceiling.png")


if __name__ == "__main__":
    surfaces()
    bounds()
    ceiling()
