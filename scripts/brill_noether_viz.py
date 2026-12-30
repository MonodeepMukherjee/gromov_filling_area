#!/usr/bin/env python3
"""Figures for results/brill_noether (run scripts/brill_noether_monodromy.py first)."""
import json
import math

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.colors import ListedColormap  # noqa: E402

import brill_noether_monodromy as bn  # noqa: E402

FIG = bn.ROOT / "visualizations" / "brill_noether"
RES = json.load(open(bn.OUT / "results.json"))
BLUE, ORANGE, AQUA, VIOLET = "#257de0", "#f47230", "#00b894", "#6a4ce2"
INK, MUTE, GRID = "#191919", "#666666", "#e6e6e6"
plt.rcParams.update({
    "font.size": 10, "axes.edgecolor": "#bbbbbb", "axes.labelcolor": MUTE, "text.color": INK,
    "xtick.color": MUTE, "ytick.color": MUTE, "axes.spines.top": False,
    "axes.spines.right": False, "axes.titlesize": 11, "axes.titlelocation": "left",
    "legend.frameon": False, "savefig.dpi": 220, "savefig.bbox": "tight"})


def save(fig, name):
    fig.savefig(FIG / name)
    plt.close(fig)


def fig_systole():
    fig = plt.figure(figsize=(10.5, 4.3))
    ax = fig.add_subplot(121, projection="3d", computed_zorder=False)
    r = 0.22
    t, u = np.meshgrid(np.linspace(0, 2 * np.pi, 121), np.linspace(r, np.pi / 2, 50))
    kw = dict(linewidth=0, antialiased=True, rstride=1, cstride=1)
    ax.plot_surface(np.sin(u) * np.cos(t), np.sin(u) * np.sin(t), np.cos(u), color="#a9cdf5", **kw)
    s, z0 = math.sin(r), math.cos(r)
    h = math.pi * s / 2
    t, z = np.meshgrid(np.linspace(0, 2 * np.pi, 61), np.linspace(z0, z0 + h, 12))
    ax.plot_surface(s * np.cos(t), s * np.sin(t), z, color="#fbc4a5", **kw)
    t, q = np.meshgrid(np.linspace(0, 2 * np.pi, 61), np.linspace(0, s, 8))
    ax.plot_surface(q * np.cos(t), q * np.sin(t), 0 * q + z0 + h, color="#fbc4a5", **kw)
    a = np.linspace(0, np.pi, 40)
    for c in (-0.1, 0.1):
        ax.plot(c + 0.06 * np.cos(a), 0 * a, z0 + h + 0.1 * np.sin(a), color="#b8430c", lw=5,
                solid_capstyle="butt")
    t = np.linspace(0, 2 * np.pi, 200)
    ax.plot(np.cos(t), np.sin(t), 0 * t, color=INK, lw=2)
    ax.set_box_aspect((2, 2, 1.45))
    ax.set_xlim(-0.8, 0.8), ax.set_ylim(-0.8, 0.8), ax.set_zlim(0, 1.35)
    ax.view_init(20, -65)
    ax.set_axis_off()
    ax.set_title("A genus-2 isometric filling with\narbitrarily short handle loops")
    ax = fig.add_subplot(122)
    x = np.logspace(-3, -0.4, 100)
    ax.plot(x, [bn.handle_filling(v) / (2 * math.pi) for v in x], color=BLUE, lw=2)
    ax.axhline(1, color=MUTE, lw=1)
    ax.text(1.1e-3, 0.985, "conjectured minimum 2π", color=MUTE, va="top")
    ax.set_xscale("log")
    ax.set_ylim(0.9, 1.3)
    ax.grid(color=GRID, lw=0.6)
    ax.set_axisbelow(True)
    ax.set_xlabel("neck radius r (every handle loop is shorter than this)")
    ax.set_ylabel("area / 2π, any genus")
    ax.set_title("Area tends to 2π in every genus, so no\nbound that grows with g can hold")
    save(fig, "fig1_systole_counterexample.png")


def fig_monodromy():
    rng = np.random.default_rng(11)
    draw, picks = bn.Sampler(3, 6), []
    for want in ((1, 1, 1), (2, 1), (3,)):
        ts, a = draw(rng)
        while bn.cycle_type(a) != want:
            ts, a = draw(rng)
        picks.append((ts, a))
    g = np.linspace(-1, 1, 700)
    X, Y = np.meshgrid(g, g)
    rho = np.hypot(X, Y)
    ok = rho < 1
    # equal-area picture of the plane of lines
    R = rho[ok]
    f = np.sqrt(2 - R ** 2)
    n = np.stack([X[ok] * f, Y[ok] * f, 1 - R ** 2], 1)
    fig, axs = plt.subplots(1, 3, figsize=(10.5, 4.1))
    cm = ListedColormap([BLUE, ORANGE, AQUA])
    pts = bn.random_points(6, np.random.default_rng(5))
    for ax, (ts, a) in zip(axs, picks):
        c = bn.LineCover(pts, ts, a)
        k = np.sort(bn.cycle_lengths(c.sigma(n)), 1)
        typ = np.where(k[:, 0] == 3, 2, np.where(k[:, 2] == 1, 0, 1))
        im = np.full(X.shape, np.nan)
        im[ok] = typ
        ax.imshow(im, extent=(-1, 1, -1, 1), origin="lower", cmap=cm, vmin=0, vmax=2,
                  interpolation="nearest")
        for p in c.pts:  # lines through a branch point: white walls
            v = np.full(X.shape, np.nan)
            v[ok] = n @ p
            ax.contour(X, Y, v, levels=[0], colors="white", linewidths=1.6)
        sh = [np.mean(typ == i) for i in range(3)]
        ax.set_title(f"p = {sh[0]:.2f}   q = {sh[1]:.2f}   r = {sh[2]:.2f}\n"
                     f"B = 3p + q + r/3 = {3 * sh[0] + sh[1] + sh[2] / 3:.2f}")
        ax.set_axis_off()
    names = ["identity: 3 odd loops (weight 3)", "transposition: 1 short odd loop (weight 1)",
             "3-cycle: 1 long odd loop (weight 1/3)"]
    fig.legend([plt.Rectangle((0, 0), 1, 1, color=c) for c in (BLUE, ORANGE, AQUA)], names,
               loc="lower center", ncol=3)
    fig.suptitle("Every point is a line of RP²; colour is its monodromy in a genus-2, degree-3 "
                 "cover.\nSame six branch points, three different covers.", x=0.02, ha="left",
                 y=1.08, fontsize=12)
    save(fig, "fig2_line_monodromy.png")


def fig_scatter():
    s = np.load(bn.OUT / "surveys.npz")["d3_g2"]
    p, r = s[:, 3], s[:, 4]
    groups = [(s[:, 0] >= 1, BLUE, "closed criterion r ≤ 3p"),
              ((s[:, 0] < 1) & (s[:, 2] >= 1), ORANGE, "only with better weights"),
              ((s[:, 0] < 1) & (s[:, 2] < 1), INK, "not certified")]
    fig, ax = plt.subplots(figsize=(7, 5.2))
    for m, c, lab in groups:
        big = c == INK
        ax.scatter(p[m], r[m], s=60 if big else 14, color=c, alpha=1 if big else 0.55, lw=0,
                   marker="X" if big else "o", label=f"{lab}  ({100 * m.mean():.1f}%)")
    x = np.array([0, 0.3])
    ax.plot(x, 3 * x, color=MUTE, lw=1.5)
    ax.text(0.235, 0.735, "r = 3p", color=MUTE, ha="right")
    ax.set_xlim(-0.01, 0.75), ax.set_ylim(-0.01, 0.85)
    ax.grid(color=GRID, lw=0.6)
    ax.set_axisbelow(True)
    ax.set_xlabel("p = share of lines with trivial monodromy")
    ax.set_ylabel("r = share of lines with 3-cycle monodromy")
    ax.legend(loc="upper right")
    ax.set_title(f"{len(s)} random genus-2 covers of degree 3 (sampled bounds)")
    save(fig, "fig3_genus2_survey.png")


def fig_averages():
    fig, ax = plt.subplots(figsize=(7.6, 4.8))
    for d, c in zip((3, 5, 7, 9), (BLUE, ORANGE, AQUA, VIOLET)):
        q = [(r["g"], r["value"]) for r in RES["averages"] if r["d"] == d]
        x, y = np.array(q).T
        ax.plot(x, y, "-o", color=c, lw=2, ms=5, label=f"degree {d}: new average / old bound 1/{d}")
        ax.plot(x, 0 * x + 1 / d, "--", color=c, lw=1.5)
    ax.axhline(1, color=INK, lw=1)
    ax.text(12.1, 0.985, "sharp value 2π", ha="right", va="top", color=MUTE)
    ax.text(12.1, 0.36, "old bound: Cauchy–Schwarz over all sheets", ha="right", color=MUTE)
    ax.set_ylim(0, 1.6), ax.set_xticks(range(1, 13))
    ax.grid(color=GRID, lw=0.6)
    ax.set_axisbelow(True)
    ax.set_xlabel("filling genus g")
    ax.set_ylabel("lower bound for area / 2π")
    ax.legend(loc="upper left", ncol=2, fontsize=8.5)
    ax.set_title("Exact mean of B over all connected covers (solid)\n"
                 "against the degree penalty (dashed)")
    save(fig, "fig4_no_degree_penalty.png")


def fig_clusters():
    fig, axs = plt.subplots(1, 3, figsize=(10.5, 3.7), sharey=True)
    for ax, kind in zip(axs, ("identity", "transposition", "3-cycle")):
        q = [c for c in RES["clusters"] if c[0] == kind]
        x = [c[1] for c in q]
        for i, (lab, col) in enumerate((("B", BLUE), ("N", ORANGE), ("N_opt", AQUA))):
            ax.plot(x, [c[2][i] for c in q], "-o", color=col, lw=2, ms=5, label=lab)
        ax.axhline(1, color=INK, lw=1)
        ax.grid(color=GRID, lw=0.6)
        ax.set_axisbelow(True)
        ax.set_title(f"far lines: {kind}")
        ax.set_xlabel("radius of the cap holding all branch points")
    axs[0].set_ylabel("mean bound for area / 2π")
    axs[0].set_ylim(0, 3.1)
    axs[1].legend(loc="upper left", ncol=3)
    fig.suptitle("Pinched covers with 3-cycle monodromy: B and N drop well below 1, "
                 "N_opt falls towards it",
                 x=0.07, ha="left", y=1.03, fontsize=12)
    save(fig, "fig5_pinching.png")


def fig_crosscheck():
    rows = RES["mesh_crosscheck"]
    fig, ax = plt.subplots(figsize=(6, 5.4))
    for kept, col, lab in ((True, BLUE, "τ keeps every sheet"), (False, ORANGE, "τ swaps two")):
        q = [r for r in rows if r["kept"] == kept]
        ax.scatter([r["R_hi"] for r in q], [r["N_opt"] for r in q], s=36, color=col,
                   edgecolor="white", lw=0.8, label=f"{lab} ({len(q)})")
    ax.plot([1, 3.1], [1, 3.1], color=INK, lw=1)
    ax.text(2.02, 2.1, "bound = true value", rotation=45, color=MUTE, ha="center", va="center",
            rotation_mode="anchor")
    ax.set_xlim(1.4, 3.1), ax.set_ylim(1.4, 3.1)
    ax.set_aspect("equal")
    ax.grid(color=GRID, lw=0.6)
    ax.set_axisbelow(True)
    ax.set_xlabel("R: least area on the mesh / 2π  (earlier run, level 3)")
    ax.set_ylabel("N_opt: monodromy bound / 2π")
    ax.legend(loc="upper left")
    ax.set_title(f"Independent check on {len(rows)} curves:\n"
                 "the bound should not pass the diagonal")
    save(fig, "fig6_mesh_crosscheck.png")


def fig_two_pencils():
    d = json.load(open(bn.OUT / "two_pencils.json"))
    s = np.array(d["samples"])
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(11, 4.9))
    for i, c, lab in ((0, BLUE, "B"), (1, ORANGE, "N"), (2, AQUA, "N_opt")):
        ax.scatter(s[:, 0, i], s[:, 1, i], s=12, color=c, alpha=0.6, lw=0, label=lab)
    ax.axhline(1, color=INK, lw=1), ax.axvline(1, color=INK, lw=1)
    ax.set_xlim(0.2, 3), ax.set_ylim(0.2, 3)
    ax.set_aspect("equal")
    ax.set_xlabel("bound for area / 2π from the first pencil")
    ax.set_ylabel("from the second pencil")
    ax.legend(loc="upper left", markerscale=2)
    ax.set_title(f"{len(s)} random genus-2 classes:\nthe two pencils nearly agree")
    rows = ([("search 1: beat each pencil", t["final"], [t["joint"]]) for t in d["attacks"]]
            + [("search 2: beat the joint bound", t["single"], t["joint"])
               for t in d["joint_attacks"]])
    for y, (_, single, joint) in enumerate(rows):
        y = -y - (y >= 6)
        q = [single[0][2], single[1][2], min(j[2] for j in joint)]
        bx.plot([min(q), max(q)], [y, y], color=GRID, lw=2, zorder=1)
        bx.scatter(q[:2], [y, y], s=44, color=AQUA, edgecolor="white", zorder=2,
                   label="each pencil alone (N_opt)" if y == 0 else None)
        bx.scatter(q[2:], [y], s=60, color=VIOLET, marker="D", edgecolor="white", zorder=3,
                   label="both pencils jointly" if y == 0 else None)
    bx.axvline(1, color=INK, lw=1)
    bx.set_yticks([-2.5, -9.5],
                  ["search 1:\nagainst each\npencil", "search 2:\nagainst the\njoint bound"])
    bx.tick_params(axis="y", length=0)
    bx.set_ylim(-13, 2.4)
    bx.legend(loc="upper left", ncol=2)
    bx.set_xlabel("bound for area / 2π (fresh samples)")
    bx.set_title("Worst curves found by adversarial search")
    for q in (ax, bx):
        q.grid(color=GRID, lw=0.6)
        q.set_axisbelow(True)
    save(fig, "fig7_two_pencils.png")


def fig_degeneration():
    d = json.load(open(bn.OUT / "degeneration.json"))
    m = json.load(open(bn.OUT / "smoothing.json"))
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(11, 4.6))
    q = sorted((r["delta"], r["bound"]) for r in d if r["L"] == 8 and len(r["pencils"]) == 2)
    x, y = np.array(q).T
    ax.plot(np.degrees(np.r_[0, x]), np.r_[1, y], "-o", color=VIOLET, lw=2, ms=6)
    ax.text(38, 1.02, "both pencils jointly", color=INK)
    for i, c, lab in ((0, AQUA, "first pencil alone"), (1, ORANGE, "second pencil alone")):
        q = sorted((r["delta"], r["bound"]) for r in d if r["pencils"] == [i])
        x, y = np.array(q).T
        ax.plot(np.degrees(x), y, "-o", color=c, lw=2, ms=5)
        ax.text((12, 16)[i], (0.88, 0.33)[i], lab, color=INK)
    ax.axhline(1, color=INK, lw=1)
    ax.set_ylim(0.2, 1.08), ax.set_xlim(0, 93)
    ax.set_xlabel("angle between the two pinched handles (degrees)")
    ax.set_ylabel("cap on the provable area / 2π")
    ax.set_title("Limit of pinched handles: explicit densities\ncap what the two pencils can prove")
    for i, c, lab in ((2, VIOLET, "both pencils jointly"), (0, AQUA, "first pencil alone")):
        pts = np.array([(r["t"], r["bounds"][i]) for r in m if "bounds" in r])
        t = np.unique(pts[:, 0])
        bx.scatter(pts[:, 0], pts[:, 1], s=22, color=c, alpha=0.5, lw=0)
        bx.plot(t, [pts[pts[:, 0] == v, 1].mean() for v in t], color=c, lw=2, label=lab)
    cap = min(r["bound"] for r in d if len(r["pencils"]) == 2)
    bx.axhline(1, color=INK, lw=1)
    bx.axhline(cap, color=VIOLET, lw=1.5, ls="--")
    bx.text(0.13, cap - 0.012, f"joint cap in\nthe limit: {cap:.3f}", color=MUTE, va="top")
    bx.set_xscale("log")
    bx.invert_xaxis()
    bx.set_xlabel("distance t from the pinched curve (handles 90° apart)")
    bx.set_ylabel("bound for area / 2π")
    bx.legend(loc="upper right")
    bx.set_title("Smooth genus-4 curves approaching it:\nthe joint bound falls below 1")
    for q in (ax, bx):
        q.grid(color=GRID, lw=0.6)
        q.set_axisbelow(True)
    save(fig, "fig8_degeneration.png")


if __name__ == "__main__":
    FIG.mkdir(parents=True, exist_ok=True)
    for f in (fig_systole, fig_monodromy, fig_scatter, fig_averages, fig_clusters, fig_crosscheck,
              fig_two_pencils, fig_degeneration):
        f()
