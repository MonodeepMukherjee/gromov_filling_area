#!/usr/bin/env python3
"""Figures for results/voronoi_ribbon (run scripts/voronoi_ribbon.py first)."""
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.colors import to_rgb  # noqa: E402
from matplotlib.lines import Line2D  # noqa: E402
from matplotlib.patches import Patch, Polygon, Wedge  # noqa: E402
from mpl_toolkits.mplot3d.art3d import Poly3DCollection  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
RES, OUT = ROOT / "results/voronoi_ribbon", ROOT / "visualizations/voronoi_ribbon"
BLUE, ORANGE, AQUA, INK, GREY = "#257de0", "#f47230", "#00b894", "#191919", "#666666"
TAU = 2 * math.pi
plt.rcParams.update({"font.size": 11, "axes.spines.top": False, "axes.spines.right": False,
                     "axes.edgecolor": "#b0b0b0", "text.color": INK, "axes.labelcolor": GREY,
                     "xtick.color": GREY, "ytick.color": GREY, "axes.titlesize": 12,
                     "axes.titlelocation": "left", "axes.grid": True, "grid.color": "#ececec",
                     "axes.axisbelow": True, "lines.linewidth": 2, "legend.frameon": False})


def save(fig, name):
    fig.savefig(OUT / name, dpi=200, bbox_inches="tight", facecolor="white")
    plt.close(fig)


def cells(z):
    V, T = z["V"], z["T"]
    P = V[T]
    n = np.cross(P[:, 1] - P[:, 0], P[:, 2] - P[:, 0])
    n /= np.linalg.norm(n, axis=1, keepdims=True) + 1e-12
    if (n * P.mean(1)).sum() < 0:
        n = -n
    light = np.array([0.35, -0.45, 0.82])
    shade = 0.62 + 0.38 * np.clip(n @ light, 0, 1)
    fig = plt.figure(figsize=(12, 5.6))
    for k, N in enumerate((4, 32)):
        lab, b1 = z[f"lab{N}"], z[f"b1_{N}"]
        base = np.array([to_rgb("#9cc6f5" if i % 2 else BLUE) for i in range(N)])
        hot = np.array([to_rgb("#f9b48f" if i % 2 else ORANGE) for i in range(N)])
        col = np.where((b1 > 0)[:, None], hot, base)
        lt = lab[T]
        c = col[lt[:, 0]] * shade[:, None]
        mixed = (lt[:, 0] != lt[:, 1]) | (lt[:, 1] != lt[:, 2])
        c[mixed] = to_rgb(INK)
        ax = fig.add_subplot(1, 2, k + 1, projection="3d")
        ax.add_collection3d(Poly3DCollection(P, facecolors=c, edgecolors=c, linewidths=0.15))
        ax.set(xlim=(-1.25, 1.25), ylim=(-1.25, 1.25), zlim=(0, 1.35))
        ax.set_box_aspect((2.5, 2.5, 1.35), zoom=1.3)
        ax.view_init(46, -75)
        ax.set_axis_off()
        bad = int((b1 > 0).sum())
        ax.set_title(f"N = {N} sites: {bad} of {N} cells {'is not a disk' if bad == 1 else 'are not disks'}",
                     loc="center")
    fig.legend(handles=[Patch(color=BLUE, label="cell is a disk (two tints)"),
                        Patch(color=ORANGE, label="cell contains a loop of a handle"),
                        Line2D([], [], color=INK, label="ribbon graph")],
               loc="lower center", ncol=3)
    save(fig, "01_cells.png")


def surgery(res):
    fig, ax = plt.subplots(1, 3, figsize=(14, 4.3), gridspec_kw=dict(width_ratios=[1, 1, 1.15]))
    p1, p2, k = math.radians(50), math.radians(115), 0.55
    a, b = ax[0], ax[1]
    for x, s1, e1, s2, e2 in ((a, 0, 50, 115, 180), (b, 0, 50, 50, 115)):
        x.add_patch(Wedge((0, 0), 1.25, s1, e1, color="#cfe3fb", lw=0))
        x.add_patch(Wedge((0, 0), 1.25, s2, e2, color="#cfe3fb", lw=0))
        x.set(xlim=(-1.45, 1.45), ylim=(-0.75, 1.5), aspect="equal")
        x.axis("off")
        x.plot(0, 0, "o", color=INK, ms=7)
        x.text(0, -0.17, "site $p_i$", ha="center")
    a.add_patch(Wedge((0, 0), 1.25, 50, 115, color="#ececec", lw=0))
    y1, y2 = k * np.exp(1j * p1), k * np.exp(1j * p2)
    for p, n in ((p1, "$a_1$"), (p2, "$a_2$")):
        a.plot([0, 1.25 * math.cos(p)], [0, 1.25 * math.sin(p)], color=ORANGE)
        a.text(1.36 * math.cos(p), 1.36 * math.sin(p), n, ha="center", va="center")
    a.plot([-1.25, 1.25], [0, 0], color=INK)
    a.plot([1, y1.real], [0, y1.imag], "--", color=AQUA)
    a.plot([-1, y2.real], [0, y2.imag], "--", color=AQUA)
    a.plot([y1.real, y2.real], [y1.imag, y2.imag], "o", color=ORANGE, ms=8, mec="white")
    a.plot([-1, 1], [0, 0], "o", color=INK, ms=7)
    a.set_title("Before: straight rim, two geodesics to $p_j$", loc="center")
    # after: sectors [0, 50°] and [115°, 180°] rotated together
    q = np.exp(1j * (math.pi - p2 + p1))
    b.plot([0, 1.25], [0, 0], color=INK)
    b.plot([0, 1.25 * q.real], [0, 1.25 * q.imag], color=INK)
    b.plot([0, 1.25 * math.cos(p1)], [0, 1.25 * math.sin(p1)], color=ORANGE)
    b.plot([1, y1.real, q.real], [0, y1.imag, q.imag], "--", color=AQUA)
    b.plot([1, q.real], [0, q.imag], "o", color=INK, ms=7)
    b.plot(y1.real, y1.imag, "o", color=ORANGE, ms=8, mec="white")
    b.set_title("After gluing $a_1$ to $a_2$: the rim has a corner", loc="center")
    b.text(0, -0.5, "dashed path is shorter than the rim", ha="center", color=GREY)
    a.text(0, -0.5, "dashed pieces do not meet yet", ha="center", color=GREY)
    x = ax[2]
    r = [q for w in res["surfaces"][3]["sweep"] for q in w.get("operation_a", [])]
    x.scatter([q["cos1"] - q["cos2"] for q in r], [q["after"] / q["before"] for q in r],
              color=BLUE, s=60, ec="white", zorder=3)
    x.text(0.07, 1.012, "almost the same direction:\neffect below mesh error", fontsize=9)
    x.axhline(1, color=INK, lw=1)
    x.text(1.42, 0.985, "no shortcut", ha="right", color=GREY)
    x.set(xlabel=r"$\cos\varphi_1-\cos\varphi_2$ (difference of directions)",
          ylabel="new distance / old distance", ylim=(0.74, 1.04), xlim=(-0.03, 1.45),
          title="Measured on the genus-3 mesh: neighbours of $p_i$")
    fig.tight_layout()
    save(fig, "02_operation_a.png")


def collar(res):
    fig, ax = plt.subplots(figsize=(8.4, 5))
    r = np.linspace(0, math.pi / 2, 200)
    ax.plot(r, np.sin(r), color=BLUE)
    ax.plot(r, r - r ** 2 / 4, color=ORANGE)
    lv = np.array(res["surfaces"][2]["levels"])
    ax.plot(lv[:, 0], lv[:, 1] / TAU, color=AQUA)
    ax.annotate("$\\sin r$: round hemisphere,\nproved for symmetric collars", (1.25, math.sin(1.25)),
                (1.02, 0.60), fontsize=10, va="top", arrowprops=dict(arrowstyle="-", color=BLUE, lw=1))
    ax.annotate("$r-r^2/4$: proved for every collar\nin front of the second handle", (0.85, 0.669),
                (0.88, 0.36), fontsize=10, va="top",
                arrowprops=dict(arrowstyle="-", color=ORANGE, lw=1))
    ax.text(0.93, 1.05, "genus-2 mesh", ha="right", fontsize=10)
    ax.set(xlabel="depth r from the rim", ylabel=r"collar area / $2\pi$", xlim=(0, 1.6),
           ylim=(0, 1.5), title="Area within distance r of the rim")
    save(fig, "03_collar.png")


def operation_b():
    fig, ax = plt.subplots(1, 2, figsize=(12, 4.6))
    T = np.linspace(0.9595, 1, 300)
    x = ax[0]
    x.plot(T, np.sqrt(TAU * TAU * (1 - T)), color=BLUE)
    x.plot(T, np.sqrt(math.pi * TAU * (1 - T)), color=ORANGE)
    x.text(0.9715, 1.17, "every level set in front of the\nhandles is at least this long", fontsize=10)
    x.text(0.9612, 0.60, "a surgery curve must be\nshorter than this", fontsize=10)
    x.set(xlabel=r"area of the counterexample / $2\pi$ (known: at least 0.9595)", ylabel="length",
          title="Forced length against surgery threshold", ylim=(0, 1.5), xlim=(0.9595, 1))
    x = ax[1]
    t = 0.97
    r0 = 2 * (1 - math.sqrt(1 - t))
    r = np.linspace(0, r0, 200)
    x.plot(r, TAU * (1 - r / 2), color=BLUE)
    x.axhline(math.sqrt(math.pi * TAU * (1 - t)), color=ORANGE)
    x.plot(r0, TAU * (1 - r0 / 2), "o", color=BLUE, ms=8, mec="white")
    x.text(0.75, 4.35, "$L(r)=2\\pi(1-r/2)$: the least profile\nallowed by coarea and capping",
           fontsize=10)
    x.text(0.05, 0.93, "surgery threshold", fontsize=10)
    x.annotate("all area used up", (r0, TAU * (1 - r0 / 2)), (1.25, 2.4), color=GREY, fontsize=10,
               arrowprops=dict(arrowstyle="-", color=GREY, lw=0.8))
    x.set(xlabel="depth r", ylabel="length of the level set", ylim=(0, 6.6), xlim=(0, 1.8),
          title=r"Area $0.97\cdot 2\pi$: coarea alone finds no cheap cut")
    fig.tight_layout()
    save(fig, "04_operation_b.png")


def symmetric(z):
    fig, ax = plt.subplots(figsize=(8, 4.8))
    for k, (s, a) in enumerate(z["curves"]):
        ax.plot(s, a - np.sin(s), color="#9cc6f5", lw=1, label="60 random profiles" if not k else None)
    ax.axhline(0, color=INK, lw=1.2, label="round hemisphere")
    ax.set(xlabel="depth r", ylabel=r"collar area / $2\pi$ minus $\sin r$", xlim=(0, math.pi / 2),
           title="Rotationally symmetric collars, stretched until just free of shortcuts")
    ax.legend(loc="upper left")
    save(fig, "05_symmetric_collars.png")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    res = json.loads((RES / "results.json").read_text())
    z = np.load(RES / "genus2_mesh.npz")
    cells(z)
    surgery(res)
    collar(res)
    operation_b()
    symmetric(z)


if __name__ == "__main__":
    main()
