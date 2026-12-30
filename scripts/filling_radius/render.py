"""Figures for visualizations/filling_radius. Usage: render.py"""
import json
import os

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.cm import ScalarMappable
from matplotlib.colors import LinearSegmentedColormap, Normalize

HERE = os.path.dirname(os.path.abspath(__file__))
RES, VIS = (os.path.join(HERE, "..", "..", d, "filling_radius") for d in ("results", "visualizations"))
J = json.load(open(os.path.join(RES, "radius.json")))
BG, INK, DIM, GRID = "#12131a", "#f0f0f2", "#a5a7b4", "#2b2d3a"
BLUE, ORANGE, AQUA = "#338ced", "#e76624", "#00a888"
SEQ = LinearSegmentedColormap.from_list("blue", ["#143a6b", "#1b64be", "#519ced", "#cce3fd"])
PI = np.pi
plt.rcParams.update({
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG, "text.color": INK,
    "axes.labelcolor": INK, "xtick.color": DIM, "ytick.color": DIM, "axes.edgecolor": GRID,
    "font.size": 13, "axes.spines.top": False, "axes.spines.right": False, "legend.frameon": False})


def save(fig, name):
    fig.savefig(os.path.join(VIS, name), dpi=200)
    plt.close(fig)
    print("wrote", name)


def filling(space, N=72, M=36):
    """The filling of the Lean proof: positions for drawing, and true distances to the circle."""
    g = 2 * PI * np.arange(N) / N
    d = np.abs((g[:, None] - g[None] + PI) % (2 * PI) - PI)
    tri = [0, N // 3, 2 * N // 3]
    if space == "sup":
        c, m = d, d[tri].max(0) - PI / 3
        norm = lambda x: np.abs(x).max(-1)
    else:
        c, m = np.eye(N), np.eye(N)[tri].mean(0)

        def norm(x):
            F = np.cumsum(x, -1)
            return 2 * PI / N * np.abs(F - np.median(F, -1, keepdims=True)).sum(-1)
    hat = np.maximum(0, 1 - 3 / PI * d[tri])
    P = np.c_[np.cos(g), np.sin(g), 0 * g]
    top = np.array([0, 0, 1.0])
    pos, dep = [], []
    for t in np.linspace(0, 1, M + 1):
        def G(C, mid):
            return (1 - t) * C + t * (mid + (1 - t) * sum(hat[i][:, None] * (C[tri[i]] - mid) for i in range(3)))
        x = G(c, m)
        pos.append(G(P, top))
        dep.append(norm(x[:, None] - c[None]).min(1))
    pos, dep = np.array(pos), np.array(dep)
    return np.concatenate([pos, pos[:, :1]], 1), np.concatenate([dep, dep[:, :1]], 1)


def fillings():
    fig = plt.figure(figsize=(15, 8.4))
    nm = Normalize(0, 4 / 9)
    for k, (space, title) in enumerate((("sup", "L$^\\infty$: farthest point at π/3"),
                                        ("free", "Lipschitz-free space: farthest point at 4π/9"))):
        ax = fig.add_axes([.0 + .45 * k, .02, .46, .8], projection="3d")
        pos, dep = filling(space)
        print(space, "largest distance", dep.max() / PI, "pi")
        c = SEQ(nm((dep[1:, 1:] + dep[1:, :-1] + dep[:-1, 1:] + dep[:-1, :-1]) / 4 / PI))
        ax.plot_surface(*pos.transpose(2, 0, 1), facecolors=c, rcount=80, ccount=80, shade=False,
                        antialiased=False, lw=0)
        t = np.linspace(0, 2 * PI, 200)
        ax.plot(np.cos(t), np.sin(t), 0 * t, color=ORANGE, lw=3)
        ax.view_init(32, -75)
        ax.set_box_aspect((2, 2, 1), zoom=1.25)
        ax.set_axis_off()
        fig.text(.225 + .45 * k, .80, title, ha="center", fontsize=16)
    cb = fig.colorbar(ScalarMappable(nm, SEQ), cax=fig.add_axes([.92, .2, .014, .5]), ticks=[0, 1/9, 2/9, 1/3, 4/9])
    cb.ax.set_yticklabels(["0", "π/9", "2π/9", "π/3", "4π/9"])
    cb.set_label("distance to the circle, in the Banach space")
    cb.outline.set_visible(False)
    fig.text(.03, .93, "The same circle, filled as closely as two Banach spaces allow", fontsize=21)
    fig.text(.03, .885, "Colours are true distances to the circle (orange). The shape is schematic: the spaces are "
             "infinite-dimensional.", color=DIM)
    save(fig, "00_fillings.png")


def landscape():
    fig, axs = plt.subplots(1, 3, figsize=(17, 6.6))
    fig.subplots_adjust(left=.02, right=.9, top=.76, bottom=.1, wspace=.05)
    N = J["N"]
    nm = Normalize(1 / 3, 1 / 2)
    for ax, k, name, val in zip(axs, ("sup", "l1", "free"),
                                ("L$^\\infty$", "L$^1$", "Lipschitz-free space"), ("π/3", "π/3", "4π/9")):
        x, y, v = [], [], []
        seen = set()
        for r in J["rows"]:
            a, b, c = r["a"], r["b"], r["c"]
            for p in ((a, b, c), (b, c, a), (c, a, b), (a, c, b), (c, b, a), (b, a, c)):
                if p not in seen:
                    seen.add(p)
                    x.append((p[1] - p[0]) / N)
                    y.append(3**.5 * (p[2] / N - 1 / 3))
                    v.append(r[k] / PI)
        ax.scatter(x, y, c=v, cmap=SEQ, norm=nm, s=205, marker="h", lw=0)
        ax.plot(0, 0, "o", ms=11, mfc="none", mec=ORANGE, mew=2.5)
        ax.text(0, -.72, f"least, at the centre: {val}", ha="center", fontsize=14)
        ax.set_title(name, fontsize=16)
        ax.set_aspect("equal")
        ax.set(xlim=(-.58, .58), ylim=(-.78, .36))
        ax.set_axis_off()
    cb = fig.colorbar(ScalarMappable(nm, SEQ), cax=fig.add_axes([.92, .2, .012, .5]), ticks=[1/3, 4/9, 1/2])
    cb.ax.set_yticklabels(["π/3", "4π/9", "π/2"])
    cb.set_label("circumradius")
    cb.outline.set_visible(False)
    fig.text(.03, .92, "The filling radius is the least circumradius of three points of the circle", fontsize=20)
    fig.text(.03, .865, "One hexagon per triple, placed by its three arcs (each at most π). The centre is the equilateral triple.",
             color=DIM)
    save(fig, "01_circumradius.png")


def area():
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(17, 7.6), constrained_layout=True, width_ratios=[1.25, 1])
    t, up = np.array(J["t"]), np.array(J["short_loops"])
    s = np.linspace(0, PI / 3, 200)
    ax.fill_between(s, 0, 2 * PI - 6 * s, color=BLUE, alpha=.2, lw=0)
    ax.plot(s, 2 * PI * np.cos(s), color=AQUA, lw=2.4, label="hemisphere: 2π cos t")
    ax.plot(np.r_[0, t], np.r_[2 * PI, up], color=ORANGE, lw=2.4, label="shortest loops found in L$^\\infty$")
    ax.plot(s, 2 * PI - 6 * s, color=BLUE, lw=2.4, label="proved from the filling radius: 2π − 6t")
    ax.set(xlim=(0, PI / 3), ylim=(0, 8.6), xticks=[0, PI / 12, PI / 6, PI / 4, PI / 3],
           xlabel="distance t to the boundary", ylabel="length of the level curve")
    ax.set_xticklabels(["0", "π/12", "π/6", "π/4", "π/3"])
    ax.set_title("How short can level curves get?", loc="left", fontsize=17, pad=10)
    ax.legend(loc="upper right")
    ax.text(.12, .8, f"area at least {J['area_from_radius']:.2f}", color=INK, fontsize=15)
    names = ["filling radius: π²/3", "ceiling of this method", "two distance functions: π²/2",
             "best known, any genus", "hemisphere: 2π"]
    v = [J["area_from_radius"], J["area_ceiling"], PI**2 / 2, 6.0289, 2 * PI]
    cols = [BLUE, ORANGE, DIM, DIM, AQUA]
    y = np.arange(5)[::-1]
    bx.barh(y, v, color=cols, height=.5)
    for i, a, n in zip(y, v, names):
        bx.text(0, i + .32, n, va="bottom", fontsize=14)
        bx.text(a + .08, i, f"{a:.2f}  ({a / 2 / PI:.0%})", va="center")
    bx.set(xlim=(0, 8), ylim=(-.5, 4.8), yticks=[], xlabel="area")
    bx.spines["left"].set_visible(False)
    bx.set_title("Lower bounds for the filling area", loc="left", fontsize=17, pad=10)
    for a in (ax, bx):
        a.grid(axis="both" if a is ax else "x", color=GRID, lw=.6)
        a.set_axisbelow(True)
    save(fig, "02_area.png")


if __name__ == "__main__":
    fillings()
    landscape()
    area()
