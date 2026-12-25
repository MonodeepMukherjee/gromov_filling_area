"""Figures from results/metric_structures/*.json."""
import json

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import shapely
from matplotlib.collections import PolyCollection
from matplotlib.colors import LinearSegmentedColormap
from shapely.geometry import Polygon

from stability import PI, shrink, tile

RES, OUT = "results/metric_structures", "visualizations/metric_structures"
BG, PAGE, INK, SUB, GRID = "#191919", "#0b0b0b", "#efefef", "#9c9c9c", "#303030"
BLUE, ORANGE, AQUA = "#338ced", "#e76624", "#00a888"
SEQ = LinearSegmentedColormap.from_list("b", ["#10253d", "#1f5a9c", "#338ced", "#a9d0fa"])
plt.rcParams.update({"font.size": 11, "text.color": INK, "axes.labelcolor": SUB,
                     "xtick.color": SUB, "ytick.color": SUB, "axes.edgecolor": "#474747",
                     "axes.facecolor": BG, "figure.facecolor": PAGE, "legend.frameon": False,
                     "axes.spines.top": False, "axes.spines.right": False, "axes.titlesize": 13,
                     "axes.titlelocation": "left", "lines.linewidth": 2})
S = json.load(open(f"{RES}/stability.json"))
B = json.load(open(f"{RES}/berger.json"))


def head(fig, title, sub):
    h = fig.get_size_inches()[1]
    fig.text(.045, 1 - .42 / h, title, fontsize=18, weight="bold", va="center")
    fig.text(.045, 1 - .72 / h, sub, fontsize=11.5, color=SUB, va="top", linespacing=1.45)


def save(fig, name):
    fig.savefig(f"{OUT}/{name}", dpi=200, facecolor=PAGE); plt.close(fig)


def project(X, tilt=np.radians(38)):
    """Orthographic view from above; returns plane coordinates and depth."""
    y = X[..., 1] * np.sin(tilt) + X[..., 2] * np.cos(tilt)
    d = -X[..., 1] * np.cos(tilt) + X[..., 2] * np.sin(tilt)
    return np.stack([X[..., 0], y], -1), d


def sph(th, ph):
    return np.stack([np.sin(th) * np.cos(ph), np.sin(th) * np.sin(ph), np.cos(th) * np.ones_like(ph)], -1)


def view(ax, polys, vals, norm, lw):
    P = [project(p) for p in polys]
    order = np.argsort([d.mean() for _, d in P])
    ax.add_collection(PolyCollection([P[i][0] for i in order], array=np.array(vals)[order], cmap=SEQ,
                                     norm=norm, edgecolors=BG if lw else "face", linewidths=lw or .3))
    ax.set(xlim=(-1.05, 1.05), ylim=(-.68, 1.05), aspect="equal"); ax.axis("off")


def stability():
    e = np.array([r["eps"] for r in S if 0 < r["eps"] <= .02])
    b = np.array([r["certified"] for r in S if 0 < r["eps"] <= .02])
    fig, ax = plt.subplots(figsize=(10, 6.4)); fig.subplots_adjust(top=.77, left=.09, right=.96, bottom=.11)
    ax.axhline(2 * PI, color=SUB, lw=1); ax.text(1.05e-5, 2 * PI + .03, "2π, the hemisphere", color=SUB)
    ax.axhline(6.0289, color=ORANGE); ax.text(1.05e-5, 6.0289 - .1, "6.0289: this repository's bound for all oriented surfaces")
    ax.axhline(PI ** 2 / 2, color=AQUA); ax.text(1.05e-5, PI ** 2 / 2 + .04, "π²/2: bound for all metric spaces (μH²)")
    ax.semilogx(e, b, "-o", color=BLUE, ms=7, mec=BG, mew=1.5)
    ax.annotate("new bound", (e[8], b[8]), (12, -2), textcoords="offset points", color=INK)
    ax.set(xlabel="ε: largest error of the distances to the rim, compared with the hemisphere",
           ylabel="lower bound for the area", ylim=(4.4, 6.5), xlim=(9e-6, .022)); ax.grid(color=GRID, lw=.6)
    head(fig, "Near the hemisphere, no handle saves more than a little area",
         "Any genus, orientable or not. The bound holds for Riemannian area and for Gromov's mass* of Finsler metrics.\n"
         "It loses about 25 ε^(2/3) and beats the general bound up to ε = 0.001.")
    save(fig, "01_stability.png")


EYE = np.array([0, -np.cos(np.radians(38)), np.sin(np.radians(38))])


def curve(ax, X, **kw):
    """Draw the part of a curve on the sphere that faces the viewer."""
    P = project(X)[0].copy(); P[X @ EYE < -.01] = np.nan
    ax.plot(*P.T, **kw)


def mesh(t1, t2, n, k=240):
    T, F = np.meshgrid(np.linspace(t1, t2, n + 1), np.linspace(0, 2 * PI, k + 1), indexing="ij")
    X = sph(T, F)
    return [np.array([X[i, j], X[i + 1, j], X[i + 1, j + 1], X[i, j + 1]]) for i in range(n) for j in range(k)]


def tilings():
    fig, axs = plt.subplots(1, 3, figsize=(14, 6.2)); fig.subplots_adjust(top=.80, bottom=.13, left=.03, right=.97, wspace=.05)
    norm = plt.Normalize(.5, 1)
    for ax, eps in zip(axs, (1e-4, 1e-3, 1e-2)):
        r = next(q for q in S if q["eps"] == eps)
        polys, vals = [], []
        for t1, t2, m, a in r["rows"]:
            q = mesh(t1, t2, max(1, int((t2 - t1) / .03))); polys += q
            vals += [a / (2 * PI * (np.cos(t1) - np.cos(t2)))] * len(q)
        view(ax, polys, vals, norm, 0)
        for t1, t2, m, a in r["rows"]:
            kw = {"color": BG, "lw": .9 if m < 200 else .35}
            curve(ax, sph(np.full(400, t2), np.linspace(0, 2 * PI, 400)), **kw)
            for j in range(m if m > 1 else 0):
                curve(ax, sph(np.linspace(t1, t2, 20), np.full(20, (2 * j + 1) * PI / m)), **kw)
        ax.set_title(f"ε = {eps:g}: area ≥ {r['certified']:.3f}", loc="center", fontsize=14)
    cax = fig.add_axes([.35, .11, .3, .022])
    cb = fig.colorbar(plt.cm.ScalarMappable(norm, SEQ), cax=cax, orientation="horizontal", extend="min")
    cb.set_label("share of the tile's area that every nearby filling must have"); cb.outline.set_visible(False)
    head(fig, "The tilings behind the bound",
         "Each tile is measured by two distances to the rim. Smaller tiles distort less but lose more to the error ε at their edges.")
    save(fig, "02_tilings.png")


def one_tile():
    eps = 1e-2
    t1, t2, m = next(r for r in S if r["eps"] == eps)["rows"][1][:3]
    P = tile(t1, t2, m, 60)
    su, sv = (shrink(eps, P[:, i].min(), P[:, i].max()) for i in (0, 1))
    off = np.array([[-su, -sv], [su, -sv], [su, sv], [-su, sv]])
    A, C = P, np.roll(P, -1, 0)
    R = Polygon(P).difference(shapely.union_all(shapely.convex_hull(
        shapely.multipoints(np.concatenate([A[:, None] + off, C[:, None] + off], 1)))))
    R = np.array(max(getattr(R, "geoms", [R]), key=lambda g: g.area).exterior.coords)
    fig, axs = plt.subplots(1, 2, figsize=(12, 6.4)); fig.subplots_adjust(top=.72, bottom=.1, left=.03, right=.97, wspace=.14)
    ax = axs[0]
    T, F = np.meshgrid(np.linspace(0, PI / 2, 46), np.linspace(0, 2 * PI, 121), indexing="ij")
    X = sph(T, F)
    polys = [np.array([X[i, j], X[i + 1, j], X[i + 1, j + 1], X[i, j + 1]]) for i in range(45) for j in range(120)]
    view(ax, polys, [.12 + .25 * p.mean(0)[2] for p in polys], plt.Normalize(0, 1), 0)
    rot = -PI / 3  # the first rim point is at this azimuth, the second a quarter turn further
    b, k = PI / m, 40
    up, on = np.linspace(-b, b, k), np.linspace(t2, t1, k)
    ph = np.r_[up, np.full(k, b), up[::-1], np.full(k, -b)] + rot
    ax.fill(*project(sph(np.r_[np.full(k, t2), on, np.full(k, t1), on[::-1]], ph))[0].T, color=BLUE)
    c = sph(np.array((t1 + t2) / 2), np.array(rot))
    for a, name, dx in ((np.array([np.cos(rot), np.sin(rot), 0]), "u", (.04, -.03)),
                        (np.array([-np.sin(rot), np.cos(rot), 0]), "v", (-.1, .02))):
        o = np.arccos(c @ a); s = np.linspace(0, 1, 60)[:, None]
        g = project((np.sin((1 - s) * o) * c + np.sin(s * o) * a) / np.sin(o))[0]
        ax.plot(*g.T, color=ORANGE); ax.plot(*g[-1], "o", color=ORANGE, ms=9, mec=BG)
        ax.text(*(g[len(g) // 2] + dx), name, fontsize=15, style="italic")
    ax.set_title("A tile, with its two distances to the rim", loc="center")
    ax = axs[1]
    ax.fill(*P.T, color=BLUE, alpha=.45, lw=0); ax.fill(*R.T, color=BLUE, lw=0)
    ax.set(aspect="equal", xlabel="u: distance to the first rim point", ylabel="v: distance to the second rim point")
    ax.grid(color=GRID, lw=.6); ax.set_axisbelow(True)
    ax.set_title(f"Its image under (u, v). Dark edge: lost to the error ε = {eps:g}", loc="center")
    head(fig, "Why handles cannot hide",
         "In any filling with nearly the same rim distances, the pair (u, v) must still cover the bright region.\n"
         "Otherwise the surface could be pushed onto its rim, which is impossible. The pair (u, v) does not increase area.")
    save(fig, "03_one_tile.png")


def berger():
    C, R = np.array(B["curve"]), B["rows"]
    fig = plt.figure(figsize=(13, 6.4))
    ax = fig.add_axes([.07, .11, .44, .63])
    ax.loglog(C[:, 0], C[:, 1], color=BLUE); ax.loglog(C[:, 0], PI ** 2 / 2 * C[:, 0], "--", color=ORANGE, lw=1.5)
    ax.axhline(2 * PI, color=SUB, lw=1)
    ax.text(4.2, 6.6, "2π: lower bound, every genus", color=SUB)
    ax.text(3.2, 26, "area of the hemisphere", ha="right"); ax.text(9, 33, "(π²/2) λ")
    ax.set(xlabel="λ: stretch of the Hopf fibres", ylabel="area", xlim=(1, 30), ylim=(4.5, 200)); ax.grid(color=GRID, lw=.6)
    ax.set_xticks([1, 2, 5, 10, 30], ["1", "2", "5", "10", "30"]); ax.set_yticks([5, 10, 20, 50, 100], ["5", "10", "20", "50", "100"])
    ax.minorticks_off()
    T, F = np.meshgrid(np.linspace(0, PI / 2, 61), np.linspace(0, 2 * PI, 181), indexing="ij")
    X = sph(T, F); polys = [np.array([X[i, j], X[i + 1, j], X[i + 1, j + 1], X[i, j + 1]]) for i in range(60) for j in range(180)]
    y = np.array([p.mean(0)[1] for p in polys]); norm = plt.Normalize(1, 3)
    for lam, x0 in ((1.5, .54), (3, .77)):
        a = fig.add_axes([x0, .24, .22, .5])
        view(a, polys, np.sqrt(1 + (lam ** 2 - 1) * (1 - y ** 2)), norm, 0); a.set_title(f"λ = {lam:g}", loc="center")
    cax = fig.add_axes([.64, .2, .25, .02]); cb = fig.colorbar(plt.cm.ScalarMappable(norm, SEQ), cax=cax, orientation="horizontal")
    cb.set_label("area compared with the round hemisphere, point by point"); cb.outline.set_visible(False)
    head(fig, "Towards a space that is not Riemannian",
         "Stretch the Hopf fibres of the 3-sphere by λ. A horizontal great circle keeps all its distances, but the hemisphere it spans\n"
         "gets heavier without limit. For λ → ∞ the space is sub-Riemannian, and its surfaces have Hausdorff dimension 3.")
    save(fig, "04_towards_subriemannian.png")


for f in (stability, tilings, one_tile, berger):
    f()
