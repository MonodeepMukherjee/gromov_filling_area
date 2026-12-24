"""Figures for visualizations/finsler_areas. Every number is read from results/finsler_areas or
recomputed by the scripts next to this one.

    .venv/bin/python3 scripts/finsler_areas/figures.py            # all of them
    .venv/bin/python3 scripts/finsler_areas/figures.py ranges disks family wind times handles
    .venv/bin/python3 scripts/finsler_areas/figures.py race       # the animation
"""

from __future__ import annotations

import json
import sys

import numpy as np
from matplotlib.collections import PolyCollection
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.patches import Polygon, Rectangle

import style as st
from densities import NAMES, RANGES, regular
from domes import ELEV, TIME, count, dome, race
from randers import share_latitude
from rhombus_disk import directions, share, tiling

plt = st.plt


# ---------------------------------------------------------------- 1. ranges of the definitions
def end_mark(ax, x, y, P, label, side, color, inches=0.34):
    """At the end (x, y) of a range: the extremal unit ball P, then its value."""
    fig = ax.figure
    box = ax.get_position()
    ux = np.diff(ax.get_xlim())[0] / (box.width * fig.get_figwidth())
    uy = np.diff(ax.get_ylim())[0] / (box.height * fig.get_figheight())
    s = inches / np.sqrt(np.ptp(P[:, 0]) * np.ptp(P[:, 1]))
    near, far = (P[:, 0].min(), P[:, 0].max()) if side > 0 else (P[:, 0].max(), P[:, 0].min())
    cx = x + (0.11 * side - s * near) * ux
    mid = 0.5 * (P[:, 1].min() + P[:, 1].max())
    Q = np.column_stack([cx + s * P[:, 0] * ux, y + s * (P[:, 1] - mid) * uy])
    ax.add_patch(Polygon(Q, closed=True, facecolor=color + "38", edgecolor=color, lw=1.6,
                         zorder=6, clip_on=False))
    ax.plot([cx], [y - s * mid * uy], "o", ms=2.8, color=st.INK, zorder=7, clip_on=False)
    ax.text(cx + (s * far + 0.09 * side) * ux, y, label, ha="left" if side > 0 else "right",
            va="center", fontsize=11.5, color=st.INK, zorder=8, path_effects=st.ring(3))


def swarm(ax, v, y, color, rng, height=0.27):
    """Dots at the values v, spread vertically in proportion to their local density."""
    h, e = np.histogram(v, bins=np.linspace(v.min() - 1e-9, v.max() + 1e-9, 70))
    c = 0.5 * (e[1:] + e[:-1])
    dens = np.sqrt(np.interp(v, c, h / h.max()))
    ax.scatter(v, y + height * dens * rng.uniform(-1, 1, len(v)), s=5, color=color, alpha=0.6,
               lw=0, zorder=4, rasterized=True)


def ranges():
    R = np.load(st.RES / "census.npy").astype(float)
    data = json.loads((st.RES / "densities.json").read_text())
    rng = np.random.default_rng(3)
    ell = regular(240) @ np.array([[1.25, 0.25], [0.25, 0.8]])
    par = np.array([[1.1, 0.25], [-0.2, 1], [-1.1, -0.25], [0.2, -1]])
    tri = regular(3, np.pi / 2)
    hexa = regular(6) @ np.array([[1.05, 0.12], [0.12, 0.95]])
    # the one-way norm that makes the area small: the origin sits near the edge of the ball
    drop = regular(240) * [1, 1.25] + [0, -1.1]
    mass, bh, riem = (RANGES[k] for k in ("gromov_mass", "busemann", "riemannian"))
    top = data["one_way_busemann"]["exact"][1]
    rows = [
        ("Gromov's mass", "two-way norms", st.MASS, R[:, NAMES.index("gromov_mass")],
         mass[0], mass[1], par, hexa),
        ("Busemann–Hausdorff", "one-way norms allowed", st.BUSEMANN, R[:, -1],
         0.0, top, drop, tri),
        ("Busemann–Hausdorff", "two-way norms", st.BUSEMANN, R[:, NAMES.index("busemann")],
         bh[0], bh[1], ell, par),
        ("Riemannian copy", "two-way norms, any genus", st.RIEMANN,
         R[:, NAMES.index("riemannian")], riem[0], riem[1], ell, par),
    ]
    fig = plt.figure(figsize=(14, 9.6))
    ax = fig.add_axes([0.225, 0.155, 0.735, 0.575])
    ax.set_xlim(-0.14, 1.72)
    ax.set_ylim(-0.62, 3.62)
    ax.add_patch(Rectangle((-0.14, -0.62), 1.14, 4.24, color="#10182e", lw=0, zorder=0))
    for t in (0, 0.25, 0.5, 0.75, 1.25, 1.5):
        ax.axvline(t, color=st.GRID, lw=0.8, zorder=1)
    ax.axvline(1, color=st.INK2, lw=1.4, ls=(0, (6, 4)), zorder=3)
    for q, (name, sub, col, v, lo, hi, Plo, Phi) in enumerate(rows):
        y = 3 - q
        swarm(ax, v, y + 0.1, col, rng)
        ax.plot([lo, hi], [y - 0.27] * 2, color=col, lw=3.4, zorder=5)
        end_mark(ax, lo, y - 0.27, Plo, f"{lo:.3f}" if lo else "0", -1, col)
        end_mark(ax, hi, y - 0.27, Phi, f"{hi:.3f}", 1, col)
        fig.text(0.05, ax.transData.transform((0, y + 0.16))[1] / fig.bbox.height, name,
                 fontsize=14.5, fontweight="semibold", va="center")
        fig.text(0.05, ax.transData.transform((0, y - 0.13))[1] / fig.bbox.height, sub,
                 fontsize=11.5, color=st.INK2, va="center")
    ax.text(0.985, 3.70, "smaller than Holmes–Thompson", ha="right", va="bottom", fontsize=12,
            color=st.INK2)
    ax.text(1.015, 3.70, "larger", ha="left", va="bottom", fontsize=12, color=st.INK2)
    ax.set_yticks([])
    ax.set_xticks([0, 0.25, 0.5, 0.75, 1, 1.25, 1.5], ["0", "0.25", "0.5", "0.75", "1", "1.25",
                                                       "1.5"], fontsize=11.5)
    ax.tick_params(pad=8)
    for sp in ("left", "right", "top"):
        ax.spines[sp].set_visible(False)
    ax.set_xlabel("area ÷ Holmes–Thompson area", fontsize=12, labelpad=10)
    st.heading(fig, "Only Gromov's mass and one-way norms can undercut Holmes–Thompson area",
               "The area of one flat cell under other definitions, divided by its Holmes–Thompson "
               "area. Each dot is a random norm, 6,000 per row.\nBars show the exact range, with "
               "the unit balls that attain its ends. For disks Holmes–Thompson area is at least "
               "2π (Ivanov),\nso only something left of the dashed line can beat the hemisphere.")
    st.footer(fig, "Two-way (reversible) norms: v and −v are equally long. Riemannian copy: the "
              "least area of a Riemannian surface that replaces the cell without shortcuts.\nThat "
              "the third row never crosses the line is the Blaschke–Santaló inequality, proved in "
              "Lean in this repository. Data: results/finsler_areas.")
    st.save(fig, "01_which_areas_go_below")


# ---------------------------------------------------------------- 2. rhombus disks
GEMS = LinearSegmentedColormap.from_list(
    "gems", ["#5b5bff", "#9a4dff", "#e645e6", "#ff4d8d", "#ff6a3d", "#ff9f1c", "#ffd02e", "#b6e82e",
             "#35dc7a", "#12d6c5"])


def rhombi(n, offsets=None):
    """Corner coordinates and colours of the tiles, scaled to circumradius 1."""
    U = directions(n)
    quads, cols = [], []
    for i, j, s in tiling(n, offsets):
        b = s @ U - U.sum(0) / 2
        quads.append([b, b + U[i], b + U[i] + U[j], b + U[j]])
        k = min(j - i, n - (j - i)) / (n / 2)  # 1 for a square, 0 for a needle
        d = U[i] + U[j] if j - i < n / 2 else U[i] - U[j]
        t = np.arctan2(d[1], d[0])
        shade = 0.93 + 0.09 * np.cos(2 * (t - 0.9))
        cols.append(np.array(GEMS(k)[:3]) * shade)
    R = 0.5 / np.sin(np.pi / (2 * n))
    return np.array(quads) / R, np.clip(np.array(cols), 0, 1), R


def draw_disk(ax, n, offsets=None, gap=1.0):
    Q, C, R = rhombi(n, offsets)
    th = np.pi * np.arange(n) / n
    phi = np.pi * (np.arange(2 * n + 1) + 0.5) / n - np.pi / 2
    U = directions(n)
    corner = np.array([((np.cos(p - th) > 0) - 0.5) @ U for p in phi]) / R
    h = np.cos(np.pi / (2 * n))  # inradius
    outer = corner * (1 + 0.5 / R / h)
    col = [[corner[m], corner[m + 1], outer[m + 1], outer[m]] for m in range(2 * n)]
    shade = 0.80 + 0.12 * np.cos(np.pi * (np.arange(2 * n) + 0.5) / n - 2.2)
    ax.add_collection(PolyCollection(col, facecolors=st.oklch(shade, 0.035, 0.72),
                                     edgecolors=st.SURFACE, linewidths=gap, zorder=2))
    ax.add_collection(PolyCollection(Q, facecolors=C, edgecolors=st.SURFACE, linewidths=gap,
                                     zorder=3))
    m = np.abs(outer).max() * 1.01
    ax.set_xlim(-m, m)
    ax.set_ylim(-m, m)
    ax.set_aspect("equal")
    ax.axis("off")


def disks():
    fig = plt.figure(figsize=(16, 8.7))
    specs = [(4, [1.0, -0.42, 0.42, -1.0], 2.2), (9, None, 1.4), (25, None, 0.55)]
    for q, (n, off, gap) in enumerate(specs):
        x0 = 0.05 + q * 0.305
        ax = fig.add_axes([x0, 0.215, 0.29, 0.29 * 16 / 8.7])
        draw_disk(ax, n, off, gap)
        v = 100 * share(n, "gromov_mass")
        cells = n * (n + 1) // 2
        fig.text(x0 + 0.006, 0.15, f"{v:.1f}%", fontsize=34, fontweight="semibold", va="center")
        fig.text(x0 + 0.121, 0.15, f"{cells} unit cells: {n * (n - 1) // 2} rhombi\n"
                 f"and a collar worth {n}", fontsize=12.5, color=st.INK2, va="center",
                 linespacing=1.5)
    st.heading(fig, "Taxicab disks beat the hemisphere, if area means Gromov's mass",
               "Every rhombus is the same cell, a unit square in which lengths add up along the "
               "two side directions. The drawing distorts it; the metric does not.\nEach disk has "
               "a rim of length 2π and no shortcuts. Percentages compare its Gromov mass with the "
               "hemisphere's 2π. As the number of cells grows they fall to 78.5%.", top=0.95)
    st.footer(fig, "Colour shows the shape of the rhombus in the drawing. The pale collar, half a "
              "cell wide, is what removes the shortcuts. In Holmes–Thompson area the same disks "
              "cost 125.0%, 111.1% and 104.0%.\nNo shortcuts and the areas: Lean, "
              "RhombusDisk.lean; rim distances also checked in integers for 36 tilings.")
    st.save(fig, "02_rhombus_disks")


# ---------------------------------------------------------------- 3. one family, four areas
def family():
    n = np.arange(3, 65)
    lines = [("riemannian", "Riemannian copy", "any genus, at least", st.RIEMANN),
             ("busemann", "Busemann–Hausdorff", "", st.BUSEMANN),
             ("holmes", "Holmes–Thompson", "", st.HOLMES),
             ("gromov_mass", "Gromov's mass", "", st.MASS)]
    fig = plt.figure(figsize=(14, 9))
    ax = fig.add_axes([0.085, 0.15, 0.65, 0.62])
    ax.set_xscale("log")
    ax.set_xlim(2.85, 66)
    ax.set_ylim(60, 216)
    for t in (75, 125, 150, 175, 200):
        ax.axhline(t, color=st.GRID, lw=0.8, zorder=1)
    ax.axhspan(60, 100, color="#10182e", lw=0, zorder=0)
    ax.axhline(100, color=st.INK2, lw=1.4, ls=(0, (6, 4)), zorder=2)
    for key, name, sub, col in lines:
        y = np.array([100 * share(int(k), key) for k in n])
        ax.plot(n, y, color=col, lw=2.4, zorder=4)
        mk = [k for k in (3, 4, 5, 6, 8, 12, 16, 24, 32, 48, 64)]
        ax.plot(mk, [100 * share(k, key) for k in mk], "o", ms=8, color=col, mec=st.SURFACE,
                mew=1.8, zorder=5)
        end, lim = y[-1], 100 * share(10**9, key)
        yt = end
        fig_y = ax.transData.transform((66, yt))[1] / fig.bbox.height
        fig.add_artist(plt.Line2D([0.752, 0.752], [fig_y - 0.021, fig_y + 0.021], color=col,
                                  lw=4.5, solid_capstyle="round"))
        fig.text(0.765, fig_y + 0.014, name, fontsize=14, fontweight="semibold", va="center")
        fig.text(0.765, fig_y - 0.019, (sub + " " if sub else "tends to ") + f"{lim:.1f}%",
                 fontsize=12, color=st.INK2, va="center")
    ax.annotate("98.2% with 10 cells:\nthe first disk below the hemisphere", (4, 98.17),
                xytext=(3.02, 83.5), fontsize=12, color=st.INK, va="center", linespacing=1.45,
                arrowprops=dict(arrowstyle="-", color=st.INK2, lw=1, shrinkB=6, shrinkA=2,
                                relpos=(0.295, 1)))
    ax.text(64, 97.5, "hemisphere, 2π", fontsize=12, color=st.INK2, va="top", ha="right")
    ax.set_xticks([3, 4, 6, 8, 12, 16, 24, 32, 48, 64],
                  ["3", "4", "6", "8", "12", "16", "24", "32", "48", "64"], fontsize=11.5)
    ax.minorticks_off()
    ax.set_yticks([75, 100, 125, 150, 175, 200],
                  [f"{t}%" for t in (75, 100, 125, 150, 175, 200)], fontsize=11.5)
    ax.tick_params(pad=8)
    ax.set_xlabel("n, half the number of rim edges", fontsize=12, labelpad=10)
    for sp in ("left", "right", "top"):
        ax.spines[sp].set_visible(False)
    st.heading(fig, "The same disks under four notions of area: only one goes below 2π",
               "Area of the rhombus disk with 2n rim edges, as a share of the hemisphere's 2π. The "
               "top line is the least area of a Riemannian surface\nthat imitates the disk, "
               "whatever its genus. So these disks do not lead to a Riemannian counterexample.")
    st.footer(fig, "All four are exact: 100% · c · (1 + 1/n) with c = π/4, 1, π²/8 and π/2. "
              "Formulas for the first three and the price of a Riemannian copy are proved in Lean "
              "(RhombusDisk, RiemannianCellPrice).")
    st.save(fig, "03_one_family_four_areas")


# ---------------------------------------------------------------- 4. the one-way wind
def rim_point(t):
    """Screen position of the rim point at arc distance t from the left end, front side."""
    return -np.cos(t), -np.sin(t) * np.sin(np.radians(ELEV))


def show_dome(ax, img, ext, lw=2.6):
    ax.imshow(img, extent=ext, interpolation="antialiased", zorder=2)
    ax.plot(*rim_point(np.linspace(0, np.pi, 400)), color=st.INK, lw=lw, zorder=3, clip_on=False)
    ax.set_xlim(ext[0], ext[1])
    ax.set_ylim(ext[2], ext[3])
    ax.axis("off")


def wind():
    r = 0.036
    W, H = 16, 7.9
    fig = plt.figure(figsize=(W, H))
    specs = [(0.0, "no wind", 0.126), (0.6, "wind 0.6", 0.126), (0.9, "wind 0.9", 0.103)]
    for q, (s, name, dx) in enumerate(specs):
        img, ext = dome(s, r, 1500, over=2)
        x0 = 0.05 + q * 0.305
        w = 0.29
        h = w * W / H * (ext[3] - ext[2]) / (ext[1] - ext[0])
        ax = fig.add_axes([x0, 0.268, w, h])
        show_dome(ax, img, ext)
        v = 100 * float(share_latitude(s))
        fig.text(x0 + 0.006, 0.175, f"{v:.1f}%" if s else "100%", fontsize=34,
                 fontweight="semibold", va="center")
        fig.text(x0 + dx, 0.175, f"{name}\n{count(s, r):,} balls fit", fontsize=12.5,
                 color=st.INK2, va="center", linespacing=1.5)
    st.heading(fig, "A one-way wind empties the Busemann area of the hemisphere",
               "Walking uphill costs more, walking downhill gives the same amount back, so every "
               "trip between two rim points costs exactly what it did before.\nEach drop is a "
               "ball: everything within one fixed distance of its bright point. Balls grow with "
               "the wind, fewer of them fit, and that is what Busemann area counts.", top=0.95,
               gap=0.066)
    st.footer(fig, "Percentages: Busemann–Hausdorff area as a share of 2π, exactly (1 − s²)^(3/2) "
              "for wind strength s. Holmes–Thompson area stays at 100% for every s. Both are "
              "proved in Lean, RandersBusemannCollapse.lean.\nThe drops are exact metric balls of "
              "radius 0.036, ray-traced. This needs a metric in which A to B and B to A can "
              "differ; for two-way metrics it is impossible.")
    st.save(fig, "04_one_way_wind")


# ---------------------------------------------------------------- 5. rim times do not change
def rim_ticks(ax, size=11.5, upto=np.pi):
    """Marks on the rim every pi/6, labelled with the distance from the left end."""
    names = ["0", "π/6", "π/3", "π/2", "2π/3", "5π/6", "π"]
    for k, name in enumerate(names):
        t = k * np.pi / 6
        x, y = rim_point(t)
        ax.plot([x], [y], "o", ms=0.62 * size, color=st.INK if t <= upto + 1e-9 else st.AXIS,
                mec=st.SURFACE, mew=1.2, zorder=5, clip_on=False)
        ax.text(x + 0.085 * (x - np.sign(x) * 0.25), y - 0.075 - 0.02 * (1 - abs(x)), name,
                fontsize=size, color=st.INK2, ha="center", va="top", zorder=6, clip_on=False)


def times():
    W, H = 16, 9.4
    s = 0.9
    fig = plt.figure(figsize=(W, H))
    w = 0.4
    for q, (wind_, name, note) in enumerate((
            (0.0, "No wind", f"the top is reached halfway, at time {np.pi / 2:.2f}"),
            (s, "Wind 0.9 against climbing",
             f"the top is reached almost last, at time {(1 + s) * np.pi / 2:.2f}"))):
        img, ext = race(wind_, np.pi, 2000)
        x0 = 0.05 + q * 0.46
        h = w * W / H * (ext[3] - ext[2]) / (ext[1] - ext[0])
        ax = fig.add_axes([x0, 0.265, w, h])
        show_dome(ax, img, ext)
        rim_ticks(ax)
        fig.text(x0, 0.187, name, fontsize=17, fontweight="semibold", va="center")
        fig.text(x0, 0.152, note, fontsize=12.5, color=st.INK2, va="center")
    cax = fig.add_axes([0.51, 0.095, 0.4, 0.014])
    cax.imshow(TIME((np.arange(12) + 0.5) / 12)[None], aspect="auto", extent=(0, 12, 0, 1))
    cax.set_yticks([])
    cax.set_xticks([0, 6, 12], ["0", "π/2", "π"], fontsize=11)
    cax.tick_params(pad=5)
    for sp in cax.spines.values():
        sp.set_visible(False)
    fig.text(0.05, 0.102, "colour: time of arrival, in steps of π/12, for a walk that starts at the "
             "left end", fontsize=12, color=st.INK2, va="center")
    st.heading(fig, "The wind delays every climb, yet each rim point is reached on time",
               "Start at the left end of the rim and walk in all directions at once. Climbing against "
               "the wind takes longer, so the top of the dome is reached late.\nA route that comes "
               "back down to the rim gets the lost time back. So the coloured bands bend, but meet the "
               "rim at the same marks in both pictures.", top=0.955, gap=0.056)
    st.footer(fig, "Exact distances d(p, q) + 0.9 · latitude(q), ray-traced. The shortest routes are "
              "the same in both pictures. Busemann–Hausdorff area of the right dome: 8.3% of the "
              "left one.", y=0.024)
    st.save(fig, "05_same_rim_times")


def race_movie(frames=84, hold=26, px=1440):
    """The same picture as a film: both walks reach every rim point at the same moment."""
    from io import BytesIO

    from PIL import Image
    W, H, dpi = 12.0, 5.7, px / 12.0
    pics = []
    for f in range(frames + 1):
        t = np.pi * f / frames
        fig = plt.figure(figsize=(W, H))
        for q, (s, name) in enumerate(((0.0, "no wind"), (0.9, "wind 0.9 against climbing"))):
            img, ext = race(s, t, px // 5 * 2, over=2)
            w = 0.4
            h = w * W / H * (ext[3] - ext[2]) / (ext[1] - ext[0])
            ax = fig.add_axes([0.05 + q * 0.5, 0.155, w, h])
            show_dome(ax, img, ext, lw=2.2)
            rim_ticks(ax, 11, upto=t)
            x, y = rim_point(t)
            ax.plot([x], [y], "o", ms=13, color="#ffffff", mec=st.SURFACE, mew=1.5, zorder=7,
                    clip_on=False)
            fig.text(0.05 + q * 0.5 + w / 2, 0.055, name, fontsize=14, fontweight="semibold",
                     ha="center", va="center")
        fig.text(0.5, 0.93, "Same rim times, whatever the wind", fontsize=17,
                 fontweight="semibold", ha="center", va="center")
        fig.text(0.5, 0.56, "time", fontsize=12, color=st.INK2, ha="center", va="center")
        fig.text(0.5, 0.505, f"{t:.2f}", fontsize=20, fontweight="semibold", ha="center",
                 va="center")
        buf = BytesIO()
        fig.savefig(buf, dpi=dpi, format="png")
        plt.close(fig)
        pics.append(Image.open(buf).convert("RGB"))
    out = st.FIG / "05_same_rim_times.webp"
    ms = [45] * frames + [45 * hold]
    pics[0].save(out, save_all=True, append_images=pics[1:], duration=ms, loop=0, quality=82,
                 method=4)
    print("wrote", out.relative_to(st.ROOT), f"{out.stat().st_size / 1e6:.1f} MB", flush=True)


# ---------------------------------------------------------------- 6. tunnels
def handles():
    data = json.loads((st.RES / "handles.json").read_text())
    F = np.load(st.RES / "handle_metrics.npz")
    N = data["figure_grid"]
    fig = plt.figure(figsize=(16, 8.4))
    top = 3.0
    side = 0.212
    H = side * 16 / 8.4
    for q, g in enumerate(("1", "4", "9")):
        x0 = 0.05 + q * 0.2235
        ax = fig.add_axes([x0, 0.312, side, H])
        cost = F[f"genus{g}"].astype(float) ** 2 / 2
        im = ax.imshow(cost.T, origin="lower", cmap=st.HEAT, vmin=0, vmax=top,
                       interpolation="bicubic", extent=(-0.5, N + 0.5, -0.5, N + 0.5))
        for kind, x, y, m, s, t in data["figure"][g]["slits"]:
            for u, v in ((x + 0.5, y + 0.5), (x + s + 0.5, y + t + 0.5)):
                X, Y = ([u, u], [v, v + m]) if kind == "v" else ([u, u + m], [v, v])
                ax.plot(X, Y, color=st.SURFACE, lw=6, zorder=4)
                ax.plot(X, Y, color="#7df3ff", lw=2.8, zorder=5)
            c = (x + 0.5, y + 0.5 + m / 2) if kind == "v" else (x + 0.5 + m / 2, y + 0.5)
            ax.plot([c[0], c[0] + s], [c[1], c[1] + t], color="#7df3ff", lw=1.3,
                    ls=(0, (1, 2.4)), zorder=4)
        ax.set_xlim(0, N)
        ax.set_ylim(0, N)
        ax.axis("off")
        fig.text(x0 + 0.002, 0.235, f"{data['figure'][g]['area']:.2f}", fontsize=34,
                 fontweight="semibold", va="center")
        fig.text(x0 + 0.083, 0.235, f"with {g} tunnel{'s' if g != '1' else ''}\ngenus {g}",
                 fontsize=12.5, color=st.INK2, va="center", linespacing=1.5)
    cax = fig.add_axes([0.05, 0.149, 0.212, 0.016])
    cb = fig.colorbar(im, cax=cax, orientation="horizontal", ticks=[0, 1, 2, 3])
    cb.ax.set_xticklabels(["0", "1", "2", "3 or more"], fontsize=11)
    cb.outline.set_visible(False)
    cb.ax.tick_params(pad=6)
    cb.ax.get_xticklabels()[-1].set_ha("right")
    fig.text(0.2735, 0.157, "local price of the best metric; 1 is the flat copy without tunnels",
             fontsize=12, color=st.INK2, va="center")
    ax = fig.add_axes([0.767, 0.312, 0.19, H])
    ax.set_xlim(-0.55, 6.6)
    ax.set_ylim(1.72, 4.55)
    for t in (3, 4):
        ax.axhline(t, color=st.GRID, lw=0.8, zorder=1)
    ax.axhline(2, color=st.INK2, lw=1.4, ls=(0, (6, 4)), zorder=2)
    rng = np.random.default_rng(5)
    G = np.array([r["genus"] for r in data["surfaces"]])
    A = np.array([r["area"] for r in data["surfaces"]])
    ax.scatter(G + rng.uniform(-0.17, 0.17, len(G)), A, s=30, color=st.RIEMANN, alpha=0.75, lw=0,
               zorder=3)
    ax.plot([0], [2], "o", ms=9, color=st.RIEMANN, mec=st.SURFACE, mew=1.8, zorder=4)
    ax.text(6.55, 1.95, "2, proved for every genus", ha="right", va="top", fontsize=11.5,
            color=st.INK2)
    ax.set_xticks(range(7), [str(k) for k in range(7)], fontsize=11.5)
    ax.set_yticks([2, 3, 4], ["2", "3", "4"], fontsize=11.5)
    ax.tick_params(pad=6)
    for sp in ("left", "right", "top"):
        ax.spines[sp].set_visible(False)
    ax.set_xlabel("genus", fontsize=12, labelpad=6)
    fig.text(0.767, 0.312 + H + 0.014, f"area of {len(G)} optimised surfaces", fontsize=12,
             color=st.INK2)
    st.heading(fig, "Tunnels never make a Riemannian copy cheaper",
               "Can a Riemannian surface with handles imitate the unit taxicab square for less "
               "than area 2? Cut slits and glue partners crosswise: in at one, out at the other.\n"
               "Then let an optimiser find the cheapest metric without shortcuts. It has to heat "
               "up the tunnel mouths, and no surface gets below 2.", top=0.95, gap=0.062)
    st.footer(fig, "Conformal metrics on a 60 × 60 grid (left) and a 16 × 16 grid (right), solved "
              "to a certified gap below 0.02 by convex duality. Each dot is the start or the end "
              "of a local search over the slits.\nTheorem for piecewise flat surfaces of any "
              "genus: Lean, RiemannianCellPrice.lean. Data: results/finsler_areas/handles.json.")
    st.save(fig, "06_tunnels_never_pay")


FIGURES = {"ranges": ranges, "disks": disks, "family": family, "wind": wind, "times": times,
           "handles": handles, "race": race_movie}

if __name__ == "__main__":
    for name in sys.argv[1:] or FIGURES:
        FIGURES[name]()
