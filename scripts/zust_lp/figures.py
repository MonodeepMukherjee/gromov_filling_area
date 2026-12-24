#!/usr/bin/env python3
"""Figures for visualizations/zust_lp (300 dpi).  Data: results/zust_lp.

    .venv/bin/python3 scripts/zust_lp/figures.py [trend mesh weights hemisphere lemma discs]
"""
from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "finsler"))
import style as S  # noqa: E402

import program as P  # noqa: E402
import trend as T  # noqa: E402
from matplotlib.collections import PolyCollection  # noqa: E402
from matplotlib.colors import PowerNorm  # noqa: E402

plt = S.plt
S.FIG = ROOT / "visualizations" / "zust_lp"
TAU = 2 * math.pi
MAGENTA, VIOLET = "#e0368c", "#6a4ce2"
MESH = {1: S.BLUE, 2: S.ORANGE, 3: S.AQUA, 4: S.YELLOW}
FRAC = {1: "1", 2: "½", 3: "⅓", 4: "¼"}
GLOW = plt.get_cmap("plasma")


def clean(ax, keep=("left", "bottom")):
    for k, s in ax.spines.items():
        s.set_visible(k in keep)


def trend():
    R, L = T.rows(), json.loads((T.OUT / "trend.json").read_text())
    D = json.loads((T.OUT / "discs.json").read_text())["hemisphere"]
    lim = [r["limit"] for r in L]
    fig, ax = plt.subplots(figsize=(13, 8))
    fig.subplots_adjust(left=.07, right=.8, top=.8, bottom=.11)
    X = lambda n: -1 / np.asarray(n, float)  # noqa: E731
    ax.axhspan(max(lim), TAU, color=MAGENTA, alpha=.09, lw=0)
    ax.axhspan(min(lim), max(lim), color=MAGENTA, alpha=.55, lw=0)
    n = np.arange(4, 25, 2)
    ax.plot(np.append(X(n), 0), np.append([D[str(k)] for k in n], TAU), color=S.INK2, lw=2,
            ls=(0, (1, 1.6)))
    ax.axhline(TAU, color=S.INK, lw=2)
    for m, c in MESH.items():
        a, v = T.series(R, m)
        fit = [r for r in L if r["mesh"] == m]
        if fit:
            f = min(fit, key=lambda r: len(r["points"]))
            q = np.array([f["points"][-1], 1e9])
            ax.plot(X(q), f["limit"] - f["slope"] / q, color=c, lw=2, ls=(0, (4, 2.5)))
        ax.plot(X(a), v, "-o", color=c, lw=2.6, ms=10, mec="white", mew=1.6, zorder=4)
    for m, n0, off in ((4, 8, (0, 15)), (3, 12, (0, 15)), (2, 8, (0, -27)), (1, 8, (22, -27))):
        a, v = T.series(R, m)
        ax.annotate(f"mesh {FRAC[m]}", (X(n0), v[a == n0][0]), off, textcoords="offset points",
                    fontsize=13, fontweight="semibold", ha="center", color=S.INK)
    e = X(4), 11 * math.pi ** 2 / 20
    ax.plot(*e, "D", ms=11, color=MAGENTA, mec="white", mew=1.6, zorder=6)
    ax.annotate("Züst's exact value\n11π²/20 = 5.428", e, (-8, 15), textcoords="offset points",
                fontsize=12, ha="left", linespacing=1.2)
    ax.text(.004, TAU, "2π = 6.283\nconjectured area", va="center", fontsize=12.5, linespacing=1.35)
    ax.text(.004, sum(lim) / len(lim), f"{min(lim):.2f} to {max(lim):.2f}\nestimated limit",
            va="center", fontsize=12.5, fontweight="semibold", linespacing=1.35)
    ax.text(.004, (max(lim) + TAU) / 2, "estimated gap of\nthis program", va="center",
            fontsize=12.5, color=S.INK2, linespacing=1.35)
    ax.annotate("the hemisphere seen by\nn anchors does reach 2π", (X(8), D["8"]), (-150, 34),
                textcoords="offset points", fontsize=12, color=S.INK2, linespacing=1.35,
                arrowprops=dict(arrowstyle="-", color=S.AXIS, lw=1))
    t = [4, 6, 8, 10, 12, 16, 24]
    ax.set_xticks(list(X(t)) + [0], [str(k) for k in t] + ["∞"])
    ax.set_xlim(-.262, .0015), ax.set_ylim(4.85, 6.4)
    ax.set_xlabel("Number n of anchor points on the half circle, spaced by 1/n")
    ax.set_ylabel("Lower bound for the filling area")
    ax.grid(axis="y", color=S.GRID, lw=.8), ax.set_axisbelow(True)
    clean(ax)
    S.heading(fig, "Züst's bounds rise with n, but towards about 5.8 rather than 2π",
              "Each dot is the optimum of one linear program, a bound checked in exact arithmetic. "
              "All meshes must share one limit.\nDashed: straight-line fits in 1/n through the last "
              "three points.")
    S.save(fig, "01_trend")


def mesh():
    R = T.rows()
    D = json.loads((T.OUT / "discs.json").read_text())["disc"]
    fig, axs = plt.subplots(1, 3, figsize=(14, 7.4), sharey=True)
    fig.subplots_adjust(left=.06, right=.98, top=.76, bottom=.12, wspace=.08)
    for ax, n, c in zip(axs, (4, 6, 8), (S.BLUE, S.ORANGE, S.AQUA)):
        p = sorted((m, r["bound"]) for (k, m), r in R.items() if k == n)
        m, v = np.array(p).T
        top, d = max(v), D[str(n)]["mass"]
        x = np.arange(len(m))
        ax.axhspan(top, d, color=c, alpha=.16, lw=0)
        ax.axhline(d, color=S.INK, lw=2)
        ax.plot(x, v, "-o", color=c, lw=2.4, ms=9, mec="white", mew=1.4, zorder=3)
        ax.set_xticks(x, [f"1/{int(k)}" if k > 1 else "1" for k in m], fontsize=9.5)
        ax.set_title(f"n = {n}", fontsize=16, fontweight="semibold", loc="left", color=S.INK, pad=12)
        ax.text(len(m) - 1, d + (.022 if n == 4 else .013), f"cheapest disc found  {d:.3f}", ha="right", fontsize=12)
        ax.annotate(f"best bound  {top:.4f}", (x[np.argmax(v)], top), (len(m) - 1, top - .07),
                    textcoords="data", ha="right", va="top", fontsize=12, fontweight="semibold")
        if d - top > .05:
            ax.text((len(m) - 1) / 2, (d + top) / 2, f"gap {100 * (d - top) / d:.1f}%",
                    ha="center", va="center", fontsize=14, fontweight="semibold")
        ax.set_xlim(-.5, len(m) - .5)
        ax.grid(axis="y", color=S.GRID, lw=.8), ax.set_axisbelow(True)
        clean(ax)
        ax.set_xlabel("Mesh of the linear program")
    axs[0].set_ylim(4.9, 5.92)
    axs[0].set_ylabel("Ambrosio–Kirchheim mass")
    S.heading(fig, "Finer meshes settle quickly, and leave a gap from n = 6 on",
              "Dots: optimum of the program on each mesh, a lower bound for the mass of every surface "
              "with the same rim.\nBlack line: mass of an explicit disc. For n = 4 both agree with "
              "Züst's exact 11π²/20 to within 0.07%.")
    S.save(fig, "02_mesh")


def right_angle(n, k):
    """Curve in R_k of the hemisphere points that see the two anchors at a right angle."""
    c = math.cos(math.pi * k / n)
    if abs(c) < 1e-12:
        return [np.array([[-n / 2, 0], [n / 2, 0]]), np.array([[0, -n / 2], [0, n / 2]])]
    ds = np.linspace(1e-6, math.pi - 1e-6, 20001)
    with np.errstate(divide="ignore"):
        q = c / np.cos(ds)
    ok = np.abs(q) <= 1
    dt = np.arccos(np.clip(q, -1, 1))
    pts = np.column_stack([ds, dt]) * n / math.pi - n / 2
    s, t = pts.T
    ok &= (np.abs(s - t) <= k + 1e-9) & (np.abs(s + t) <= n - k + 1e-9)
    cut = np.flatnonzero(np.diff(ok.astype(int)))
    return [q for q in np.split(pts, cut + 1) if len(q) > 2 and ok[
        np.flatnonzero((pts == q[1]).all(1))[0]]]


def weights(n=16, m=None):
    m = m or max(int(p.stem[-2:]) for p in P.OUT.glob(f"n{n:02d}_m*.npz"))
    var, _ = P.orbits(n, m)
    F = P.table(np.load(P.path(n, m).with_suffix(".npz"))["x"], var)[0]
    fig, axs = plt.subplots(2, 4, figsize=(15, 10))
    fig.subplots_adjust(left=.035, right=.905, top=.81, bottom=.04, wspace=.1, hspace=.2)
    top = .25
    for ax, k in zip(axs.flat, range(1, n // 2 + 1)):
        I = np.where(var[k] >= 0, F[k], np.nan)
        im = ax.imshow(I, origin="lower", extent=(-n / 2, n / 2) * 2, cmap=GLOW, norm=PowerNorm(.5, 0, top),
                       interpolation="nearest")
        c = np.array([[-n / 2, k - n / 2], [k - n / 2, -n / 2], [n / 2, n / 2 - k],
                      [n / 2 - k, n / 2]])
        clip = plt.Polygon(c, transform=ax.transData, fc="none", ec="none")
        ax.add_patch(clip)
        im.set_clip_path(clip)
        ax.add_patch(plt.Polygon(c, fill=False, ec=S.INK, lw=1.6))
        for q in right_angle(n, k):
            ax.plot(*q.T, color="white", lw=4.2, solid_capstyle="butt", clip_path=clip)
            ax.plot(*q.T, color=S.AQUA, lw=2, solid_capstyle="butt", clip_path=clip)
        g = Fraction(180 * k, n)
        ax.set_title(f"anchors {float(g):g}° apart", fontsize=13.5, color=S.INK, pad=8)
        ax.set_xlim(-n / 2 - .1, n / 2 + .1), ax.set_ylim(-n / 2 - .1, n / 2 + .1)
        ax.set_xticks([-n / 2, 0, n / 2], ["0", "π/2", "π"])
        ax.set_yticks([-n / 2, 0, n / 2], ["0", "π/2", "π"] if k in (1, 5) else [""] * 3)
        clean(ax, ())
        print(n, m, k, "max", np.nanmax(I))
    cb = fig.colorbar(im, cax=fig.add_axes([.925, .2, .012, .45]), extend="max")
    cb.outline.set_visible(False)
    cb.set_label("weight f (square-root colour scale)")
    S.heading(fig, f"The optimal weights gather where the hemisphere sees right angles (n = {n}, mesh 1/{m})",
              "Axes: distance to the first and to the second anchor. Black outline: distances that "
              "can occur. Green: hemisphere points\nthat see the two anchors at exactly 90°. Only there "
              "does a weight lose nothing.", gap=.047)
    S.save(fig, "03_weights")


def efficiency(n, m, Q):
    """Density of the calibration at unit vectors Q of the hemisphere, using exact gradients."""
    var, _ = P.orbits(n, m)
    F = P.table(np.load(P.path(n, m).with_suffix(".npz"))["x"], var)[0]
    lat, lon = np.arcsin(np.clip(Q[:, 2], 0, 1)), np.arctan2(Q[:, 1], Q[:, 0])
    a = np.arange(n) * math.pi / n
    x = a[None] - lon[:, None]
    d = np.arccos(np.clip(np.cos(lat)[:, None] * np.cos(x), -1, 1))
    th = np.arctan2(np.sin(x), np.sin(lat)[:, None] * np.cos(x))
    c = np.clip((d * n * m / math.pi).astype(int), 0, n * m - 1)
    out = np.zeros(len(Q))
    for i in range(n):
        for j in range(i + 1, n):
            out += F[j - i, c[:, i], c[:, j]] * np.sin(th[:, j] - th[:, i])
    return out


def hemisphere(px=1500):
    """The hemisphere in perspective-free oblique view, coloured by the density."""
    R = T.rows()
    pick = [(4, 20), (6, 12), (8, 8), (16, 2)]
    fig, axs = plt.subplots(2, 2, figsize=(13, 12.2))
    fig.subplots_adjust(left=.03, right=.89, top=.85, bottom=.02, hspace=.04, wspace=.03)
    tilt = math.radians(52)                       # 90 = from above
    g = np.linspace(-1.02, 1.02, px)
    X, Y = np.meshgrid(g, g)
    r2 = X ** 2 + Y ** 2
    norm = plt.Normalize(.5, 1)
    e = np.array([[1, 0, 0], [0, math.sin(tilt), math.cos(tilt)], [0, -math.cos(tilt), math.sin(tilt)]])
    rng = np.random.default_rng(0)
    for ax, (n, m) in zip(axs.flat, pick):
        img = np.ones((px, px, 4))
        Z = np.sqrt(np.clip(1 - r2, 0, 1))
        W = np.stack([X, Y, Z], -1) @ e
        ok = (r2 < 1) & (W[..., 2] > 0)
        dens = np.concatenate([efficiency(n, m, q) for q in np.array_split(W[ok], 40)])
        img[ok] = GLOW(norm(dens))
        img[ok, :3] *= (.84 + .16 * Z[ok] ** .6)[:, None]     # slight shading
        ax.imshow(img, extent=(g[0], g[-1]) * 2, origin="lower", interpolation="antialiased")
        a = np.linspace(-math.pi, 0, 400)         # the half of the rim in front
        rim = np.column_stack([np.cos(a), np.sin(a), 0 * a]) @ e.T
        ax.plot(rim[:, 0], rim[:, 1], color=S.INK, lw=1.3)
        a = -np.arange(n + 1) * math.pi / n
        q = np.column_stack([np.cos(a), np.sin(a), 0 * a]) @ e.T
        ax.plot(q[:, 0], q[:, 1], "o", ms=7, color=S.INK, mec="white", mew=1.2)
        # mean density by equal-area sampling, against Stokes
        z, lon = (np.arange(400000) + .5) / 400000, TAU * rng.random(400000)
        s = np.sqrt(1 - z * z)
        mean = efficiency(n, m, np.column_stack([s * np.cos(lon), s * np.sin(lon), z])).mean()
        assert abs(mean - R[n, m]["share"]) < 3e-3, (n, m, mean, R[n, m]["share"])
        ax.text(-1.03, 1.03, f"n = {n}", fontsize=17, fontweight="semibold", va="top")
        ax.text(-1.03, .92, f"mean {100 * R[n, m]['share']:.1f}%", fontsize=13, color=S.INK2, va="top")
        ax.set_xlim(-1.05, 1.05), ax.set_ylim(-.86, 1.04), ax.axis("off")
        print(n, m, "mean", mean, "bound share", R[n, m]["share"])
    cb = fig.colorbar(plt.cm.ScalarMappable(norm, GLOW), cax=fig.add_axes([.915, .24, .016, .42]),
                      extend="min")
    cb.outline.set_visible(False)
    cb.set_ticks([.5, .6, .7, .8, .9, 1], labels=["50%", "60%", "70%", "80%", "90%", "100%"])
    cb.set_label("share of the area that the calibration counts")
    S.heading(fig, "Where the program loses area on the round hemisphere",
              "Dots: anchors and antipodes on the front half of the rim. A perfect calibration would be "
              "uniformly yellow. The mean is the\nbound divided by 2π. More anchors shrink the dark "
              "collar, but the interior drops from yellow to gold.", gap=.04)
    S.save(fig, "04_hemisphere", dpi=220)


def lemma():
    import gap_lemma as G
    d = json.loads((T.OUT / "gap_lemma.json").read_text())
    pr = d["profile"]
    fig, axs = plt.subplots(1, 2, figsize=(14.5, 7.8), width_ratios=[1.15, 1])
    fig.subplots_adjust(left=.06, right=.9, top=.69, bottom=.12, wspace=.17)
    ax = axs[0]
    a = np.linspace(-math.pi, math.pi, 6000)
    lat = .5
    D, K = .9 * G.lipschitz_budget(lat), 30
    base = G.u(0, lat, a, 0, K, 0)
    ax.plot(a, base, color=S.INK, lw=2, zorder=3)
    for om, c in zip((0, 2.1, 4.2), (S.BLUE, S.ORANGE, S.AQUA)):
        w = G.u(0, lat, a, D, K, om)
        assert np.abs(np.diff(w) / np.diff(a)).max() < 1.02
        ax.plot(a, base + 8 * (w - base), color=c, lw=1.8, alpha=.95)
    ax.set_xticks([-math.pi, -math.pi / 2, 0, math.pi / 2, math.pi], ["−π", "−π/2", "0", "π/2", "π"])
    ax.set_yticks([-math.pi / 2, 0, math.pi / 2], ["−π/2", "0", "π/2"])
    ax.set_xlabel("Rim point a, measured from the nearest one")
    ax.set_title("The functions: distance to a hemisphere point (black),\nand wiggled copies "
                 "(wiggle drawn 8 times larger)", fontsize=12.5, loc="left", color=S.INK,
                 linespacing=1.4, pad=12)
    ax.grid(axis="y", color=S.GRID, lw=.8), ax.set_axisbelow(True), clean(ax)
    ax = axs[1]
    x, y = np.array(pr["phase"]), np.array(pr["density"])
    ax.fill_between(x, 1, y, where=y > 1, color=MAGENTA, alpha=.25, lw=0, interpolate=True)
    ax.fill_between(x, 1, y, where=y < 1, color=S.BLUE, alpha=.18, lw=0, interpolate=True)
    ax.plot(x, y, color=MAGENTA, lw=2.6)
    ax.axhline(1, color=S.INK, lw=2)
    i = np.argmin(np.abs(x))
    ax.plot(0, y[i], "o", ms=11, color=MAGENTA, mec="white", mew=1.6)
    ax.annotate(f"at 90°: {y[i]:.3f}", (0, y[i]), (0, 13), textcoords="offset points", ha="center",
                fontsize=13, fontweight="semibold")
    ax.set_xlim(x[0], x[-1])
    ax.text(x[-1] + .4, 1, "round\nhemisphere", va="center", fontsize=12.5)
    ax.text(x[-1] + .4, y[-1] - .001, "wiggled", va="center", fontsize=12.5)
    ax.set_xticks([-2 * math.pi, -math.pi, 0, math.pi, 2 * math.pi],
                  ["−2π/K", "−π/K", "90°", "+π/K", "+2π/K"])
    ax.set_ylim(min(y) - .02, y[i] + .03)
    ax.set_xlabel("Angle at which the point sees the two anchors")
    ax.set_title("Coverage: how often the pair of distances occurs,\nper unit of area", fontsize=12.5,
                 loc="left", color=S.INK, linespacing=1.4, pad=12)
    ax.grid(axis="y", color=S.GRID, lw=.8), ax.set_axisbelow(True), clean(ax)
    S.heading(fig, "Why 2π is out of reach: wiggled functions cover right angles more than once",
              "To reach 2π, all weight would have to sit at right angles, where the hemisphere covers "
              "each pair of distances exactly once.\nWiggled distance functions cover those pairs more "
              f"often, here {100 * (y[i] - 1):.1f}% more, so the weights must stay smaller.", gap=.065)
    S.save(fig, "05_lemma")


def discs():
    """The cheapest discs, coloured by the gap between the anchors that carry the mass."""
    D = json.loads((T.OUT / "discs.json").read_text())["disc"]
    R = T.rows()
    fig, axs = plt.subplots(1, 3, figsize=(15, 7.3))
    fig.subplots_adjust(left=.02, right=.91, top=.76, bottom=.1, wspace=.04)
    norm = plt.Normalize(20, 90)
    for ax, n in zip(axs, (4, 6, 8)):
        q = np.load(T.OUT / f"disc_n{n}.npz")
        V, Tr = q["V"].astype(float), q["T"]
        a = np.arange(n) * math.pi / n
        XY = -V @ np.column_stack([np.cos(a), np.sin(a)])
        XY /= np.abs(np.hypot(*XY.T)).max()
        E, F = V[Tr[:, 1]] - V[Tr[:, 0]], V[Tr[:, 2]] - V[Tr[:, 0]]
        iu, ju = np.triu_indices(n, 1)
        W = np.abs(E[:, iu] * F[:, ju] - E[:, ju] * F[:, iu])
        w = (W / W.max(1, keepdims=True)) ** 60          # pairs that tie share the triangle
        gap = 180 / n * np.minimum(ju - iu, n - ju + iu)
        col = GLOW(norm((w * gap).sum(1) / w.sum(1)))
        ax.add_collection(PolyCollection(XY[Tr], facecolors=col, edgecolors=col, linewidths=.35))
        r = np.array([[math.cos(t), math.sin(t)] for t in np.arange(2 * n) * math.pi / n])
        ax.plot(*(1.04 * r).T, "o", ms=8, color=S.INK, mec="white", mew=1.2)
        ax.set_xlim(-1.1, 1.1), ax.set_ylim(-1.1, 1.1), ax.set_aspect("equal"), ax.axis("off")
        lo = T.fine(R, n)[0]["bound"]
        ax.set_title(f"n = {n}", fontsize=17, fontweight="semibold", color=S.INK, pad=4)
        ax.text(0, -1.2, f"mass {D[str(n)]['mass']:.4f}, program {lo:.4f}", ha="center", fontsize=13)
    cb = fig.colorbar(plt.cm.ScalarMappable(norm, GLOW), cax=fig.add_axes([.93, .2, .012, .46]))
    cb.outline.set_visible(False)
    cb.set_ticks([22.5, 30, 45, 60, 67.5, 90], labels=["22.5°", "30°", "45°", "60°", "67.5°", "90°"])
    cb.set_label("gap between the two anchors")
    S.heading(fig, "The cheapest discs found: anchors 90° apart rule the middle, close pairs the rim",
              "Colour: distance between the two anchors whose shadow of the triangle is largest, "
              "since that shadow is its mass (ties averaged).\nDots: anchors and antipodes. View: "
              "projection to the plane of the first harmonic.", gap=.065)
    S.save(fig, "06_discs")


if __name__ == "__main__":
    for name in sys.argv[1:] or ["trend", "mesh", "weights", "hemisphere", "lemma",
                                  "discs"]:
        globals()[name]()
