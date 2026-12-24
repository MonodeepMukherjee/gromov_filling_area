#!/usr/bin/env python3
"""Figures for the five directions (300 dpi).  Data: results/directions.

    python3 scripts/directions/figures.py [name ...]
"""
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "finsler"))
import style as S  # noqa: E402
from matplotlib.collections import LineCollection, PolyCollection  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap, TwoSlopeNorm  # noqa: E402
from matplotlib.patches import Rectangle  # noqa: E402

plt = S.plt
S.FIG = ROOT / "visualizations" / "directions"
RES = ROOT / "results" / "directions"
VIOLET, MAGENTA, RED = "#6a4ce2", "#ee7fac", "#ec4647"
GLOW = plt.get_cmap("plasma")
DIV = LinearSegmentedColormap.from_list(
    "div", ["#0e3d7e", "#338ced", "#efefef", "#ec4647", "#8c1420"])
TAU = 2 * math.pi


def load(name):
    return json.loads((RES / name).read_text())


def torus():
    return [load(p.name) for p in sorted(RES.glob("torus_*.json"))]


def certified():
    return {(d["n"], d["mesh"]): d for d in load("verified.json")}


def clean(ax):
    for k in ("top", "right"):
        ax.spines[k].set_visible(False)


def bounds():
    best = max(certified().values(), key=lambda d: d["bound"])
    rows = [("Briggs–Wells 2026, discrete", 3 * math.pi**2 / 4 / math.sqrt(3), S.AXIS),
            ("Two anchors", math.pi**2 / 2, S.AXIS),
            ("Chen–Li–Zhong 2026, every filling", 14 * 1.2020569 / math.pi, S.AXIS),
            ("Chen–Li–Zhong 2026, orientable", 5.40154, S.AXIS),
            ("Züst 2026, n = 4", 11 * math.pi**2 / 20, S.AXIS),
            ("Züst's program, n = 10 (this repository)",
             (math.pi / 10)**2 * 11301441 / 200000, S.AXIS),
            (f"Torus calibration, n = {best['n']} (here)", best["bound"], S.ORANGE)]
    fig, ax = plt.subplots(figsize=(12, 6.6))
    fig.subplots_adjust(left=.34, right=.94, top=.76, bottom=.14)
    for i, (t, v, c) in enumerate(rows[::-1]):
        ax.barh(i, v, .62, color=c)
        ax.text(v - .06, i, f"{math.floor(v * 1e4) / 1e4:.4f}   {100 * v / TAU:.1f}%", va="center", ha="right", fontsize=12,
                color="white" if c == S.ORANGE else S.INK, fontweight="semibold")
    ax.axvline(TAU, color=S.INK, lw=1.5)
    ax.text(TAU + .08, 3, "2π,\nthe\nhemi-\nsphere", va="center", fontsize=11.5)
    ax.set_yticks(range(len(rows)), [r[0] for r in rows[::-1]], color=S.INK)
    ax.set_xlim(0, 6.9), ax.set_ylim(-.5, len(rows) - .2)
    ax.set_xlabel("Lower bound for the Riemannian area of a filling of the circle of length 2π")
    clean(ax)
    S.heading(fig, f"The true pointwise constant lifts the area bound to {best['bound']:.3f}",
              "Lower bounds and their share of the conjectured value. The orange bound is for oriented "
              "fillings of every genus;\nit rests on a computer certificate and has not been refereed.")
    S.save(fig, "01_bounds")


def convergence():
    fig, ax = plt.subplots(figsize=(12, 7))
    fig.subplots_adjust(left=.08, right=.83, top=.79, bottom=.12)
    T = torus()
    zust = {4: 26 / 3 * (math.pi / 4)**2, 6: 20 * (math.pi / 6)**2, 8: 215 / 6 * (math.pi / 8)**2,
            10: 56.507205 * (math.pi / 10)**2}
    ax.plot(list(zust), list(zust.values()), "-o", color=S.INK2, lw=2, ms=8, mec="white", mew=1.5)
    ax.text(10.2, zust[10], "W ≥ 0 and ΣW ≤ 1\n(Züst's program,\nmesh ½)", va="center", fontsize=11.5)
    for mesh, c, lab in ((1, S.BLUE, "mesh 1"), (Fraction(1, 2), S.ORANGE, "mesh ½"),
                         (Fraction(1, 4), S.AQUA, "mesh ¼")):
        pts = sorted((d["n"], d["certified"]) for d in T
                     if Fraction(d["grid"][len(d["grid"]) // 2 + 1])
                     - Fraction(d["grid"][len(d["grid"]) // 2]) == mesh
                     and (mesh != 1 or d["n"] % 2 == 0))
        x, y = zip(*pts)
        ax.plot(x, y, "-o", color=c, lw=2, ms=9, mec="white", mew=1.5)
        if mesh == Fraction(1, 4):
            ax.text(x[0], y[0] + .06, lab, ha="center", fontsize=11.5)
        else:
            ax.text(x[-1] + .2, y[-1] - .01, f"true constant,\n{lab}" if mesh == 1 else lab,
                    va="center", fontsize=11.5)
        ax.annotate(f"{y[-1]:.3f}", (x[-1], y[-1]), (0, 11), textcoords="offset points",
                    ha="center", fontsize=11, fontweight="semibold")
    ax.axhline(TAU, color=S.INK, lw=1.5)
    ax.text(2, TAU - .02, "2π", va="top", fontsize=13)
    ax.set_xlabel("Number n of anchor points on the half circle")
    ax.set_ylabel("Area bound")
    ax.set_xticks(range(2, 13)), ax.set_ylim(4.85, 6.38), ax.set_xlim(1.7, 12.6)
    ax.grid(axis="y", color=S.GRID, lw=.8), ax.set_axisbelow(True)
    clean(ax)
    S.heading(fig, "The bounds keep climbing, but slower with each step",
              "Certified value of the optimised calibration. Whether the limit is 2π is open "
              "(Züst's Question 1.1 for his class of forms).")
    S.save(fig, "02_convergence")


def weights():
    d = next(t for t in torus() if t["n"] == 8 and len(t["grid"]) == 17)
    g = [float(Fraction(x)) for x in d["grid"]]
    n = d["n"]
    fig, axs = plt.subplots(2, 4, figsize=(13, 8.8))
    fig.subplots_adjust(left=.05, right=.9, top=.79, bottom=.06, hspace=.3, wspace=.12)
    vals = np.array([t[3] for t in d["table"]])
    top = .3  # larger weights share the last colour
    norm = TwoSlopeNorm(0, -top, top)
    print('weight range', vals.min(), vals.max())
    ax = axs.ravel()
    for k in range(1, n):
        a = ax[k - 1]
        t = [r for r in d["table"] if r[0] == k]
        a.add_collection(PolyCollection(
            [[(g[i], g[j]), (g[i + 1], g[j]), (g[i + 1], g[j + 1]), (g[i], g[j + 1])]
             for _, i, j, _ in t], array=np.array([r[3] for r in t]), cmap=DIV, norm=norm,
            edgecolors="white", linewidths=.5))
        c = np.array([[-n / 2, k - n / 2], [k - n / 2, -n / 2], [n / 2, n / 2 - k],
                      [n / 2 - k, n / 2]])
        a.add_patch(plt.Polygon(c, fill=False, ec=S.INK, lw=1.8))
        q = Fraction(k, n)
        gap = f"{q.numerator if q.numerator > 1 else ''}π/{q.denominator}"
        a.set_title(f"W$_{k}$: anchors {gap} apart", fontsize=11.5, color=S.INK)
        a.set_xlim(-4.2, 4.2), a.set_ylim(-4.2, 4.2), a.set_aspect("equal")
        a.set_xticks([-4, 0, 4]), a.set_yticks([-4, 0, 4])
        for s in a.spines.values():
            s.set_visible(False)
    ax[7].axis("off")
    ax[7].text(0, .72, "Horizontal: scaled distance u$_i$.\nVertical: u$_{i+k}$.\n\nBlack: the curve traced"
               "\nby the rim of the surface.\n\nStokes integrates W$_k$\nover the inside.",
               transform=ax[7].transAxes, va="top", fontsize=11.5, color=S.INK2, linespacing=1.4)
    cb = fig.colorbar(plt.cm.ScalarMappable(norm, DIV), cax=fig.add_axes([.925, .2, .014, .5]),
                      extend="max")
    cb.outline.set_visible(False)
    cb.set_label("weight")
    S.heading(fig, "The optimal weights for eight anchors",
              "Each square is one constant of the calibration ω = Σ W$_{j−i}$(u$_i$, u$_j$) du$_i$ $\\wedge$ du$_j$. "
              "Some weights are slightly negative, which\nZüst's program does not allow.")
    S.save(fig, "03_weights")


def hemisphere():
    from verify_torus import hemisphere_density, load as vload
    pick = [("torus_n4_m1-2.json", "n = 4"), ("torus_n6_m1-2.json", "n = 6"),
            ("torus_n8_m1-2.json", "n = 8"), ("torus_n12_m1.json", "n = 12")]
    fig, axs = plt.subplots(2, 2, figsize=(12, 13))
    fig.subplots_adjust(left=.03, right=.88, top=.87, bottom=.03, hspace=.08, wspace=.03)
    m = 1500
    t = np.linspace(-1, 1, m)
    X, Y = np.meshgrid(t, t)
    # equal-area (Lambert) chart of the hemisphere, so every pixel is the same area
    R2 = (X**2 + Y**2)
    ok = R2 < .99999
    z = 1 - R2[ok]
    s = np.sqrt((1 + z))
    P = np.column_stack([X[ok] * s, Y[ok] * s, z])
    norm = plt.Normalize(.6, 1)
    for a, (f, lab) in zip(axs.ravel(), pick):
        _, n, g, W = vload(str(RES / f))
        d = np.concatenate([hemisphere_density(n, g, W, q) for q in np.array_split(P, 20)])
        I = np.full(X.shape, np.nan)
        I[ok] = d
        a.imshow(I, extent=(-1, 1, -1, 1), origin="lower", cmap=GLOW, norm=norm,
                 interpolation="antialiased")
        th = np.pi * np.arange(2 * n) / n
        a.plot(1.02 * np.cos(th), 1.02 * np.sin(th), "o", ms=7, color=S.INK, mec="white")
        a.text(-1, .98, lab, fontsize=15, fontweight="semibold", va="top")
        a.text(-1, .9, f"mean {np.nanmean(d):.3f}", fontsize=11.5, color=S.INK2, va="top")
        a.set_xlim(-1.06, 1.06), a.set_ylim(-1.06, 1.06), a.axis("off")
        print(lab, "min density", np.nanmin(d))
    cb = fig.colorbar(plt.cm.ScalarMappable(norm, GLOW), cax=fig.add_axes([.91, .25, .016, .4]),
                      extend="min")
    cb.outline.set_visible(False)
    cb.set_label("density of the calibration (1 = no loss)")
    S.heading(fig, "Where each calibration still loses area on the hemisphere",
              "The hemisphere from above in an equal-area chart; dots are the anchors and their antipodes. "
              "The mean density\nis the bound divided by 2π. A perfect calibration would be uniformly "
              "yellow.", gap=.033)
    S.save(fig, "04_hemisphere", dpi=220)


def ribbon(ax, sigma, title, note):
    """Star whose spoke to rim point i leaves the centre in slot sigma^{-1}(i)."""
    N = len(sigma)
    slot = np.empty(N, int)
    slot[list(sigma)] = np.arange(N)
    t = np.linspace(0, TAU, 400)
    ax.plot(np.cos(t), np.sin(t), color=S.INK, lw=2.5)
    for i in range(N):
        a, b = TAU * slot[i] / N, TAU * i / N
        p0 = .13 * np.array([math.cos(a), math.sin(a)])
        p1, p2 = p0 * 4.2, .55 * np.array([math.cos(b), math.sin(b)])
        p3 = np.array([math.cos(b), math.sin(b)])
        u = np.linspace(0, 1, 80)[:, None]
        q = (1 - u)**3 * p0 + 3 * u * (1 - u)**2 * p1 + 3 * u**2 * (1 - u) * p2 + u**3 * p3
        c = GLOW(.05 + .85 * i / N)
        ax.plot(q[:, 0], q[:, 1], color="white", lw=5.5)
        ax.plot(q[:, 0], q[:, 1], color=c, lw=3)
        ax.plot(*p3, "o", ms=11, color=c, mec="white", mew=1.5)
    ax.add_patch(plt.Circle((0, 0), .13, color=S.INK, zorder=5))
    ax.set_aspect("equal"), ax.axis("off"), ax.set_xlim(-1.1, 1.1), ax.set_ylim(-1.45, 1.12)
    ax.text(0, -1.17, title, ha="center", va="top", fontsize=13, fontweight="semibold")
    ax.text(0, -1.31, note, ha="center", va="top", fontsize=11, color=S.INK2)


def stars():
    from genus_calibration import blocks, genus
    N = 16
    ident = list(range(N))
    swap = ident[:4] + ident[10:] + ident[4:10]
    two = ident[:2] + ident[8:11] + ident[5:8] + ident[2:5] + ident[14:] + ident[11:14]
    wrap = sorted(range(N), key=lambda k: ((3 * k) % N, k))
    fig, axs = plt.subplots(1, 4, figsize=(16, 6.2))
    fig.subplots_adjust(left=.02, right=.98, top=.77, bottom=.02, wspace=.04)
    for a, (s, note) in zip(axs, ((ident, "rim order"), (swap, ""), (two, ""),
                                  (wrap, "direction 3p, one fixed sheet order"))):
        g, b = genus(s), blocks(s)
        ribbon(a, s, f"genus {g}", note or f"{b} blocks change places")
    S.heading(fig, "Shortest paths from one point reveal the genus",
              "Spokes run to equally spaced rim points and leave the centre in a permuted order. The least "
              "genus that makes them disjoint is the number of\nblock interchanges needed to sort the "
              "order, so genus g ≥ 1 allows at most 4g blocks.", x=.03, gap=.075)
    S.save(fig, "05_stars")


def genus_fig():
    M = [r for p in sorted(RES.glob("genus_N*.json")) for r in load(p.name)["method"]]
    C = load("genus_N8.json")["census"]
    fig, (a, b) = plt.subplots(1, 2, figsize=(14, 6.8), gridspec_kw=dict(width_ratios=[1, 1.25]))
    fig.subplots_adjust(left=.06, right=.9, top=.75, bottom=.12, wspace=.22)
    ramp = [S.AXIS, "#84b9f3", "#257de0", "#0e3d7e"]
    for r in C:
        tot, x = sum(r["count"].values()), 0
        for g, c in sorted(r["count"].items()):
            w = c / tot
            a.barh(r["N"], w, .7, left=x, color=ramp[int(g)], ec="white", lw=1.5)
            if w > .07:
                a.text(x + w / 2, r["N"], f"{c}", ha="center", va="center", fontsize=10.5,
                       color="white" if int(g) > 1 else S.INK)
            x += w
    a.set_yticks([r["N"] for r in C]), a.set_ylabel("Rim points N"), a.invert_yaxis()
    a.set_xticks([0, .5, 1], ["0", "50%", "100%"]), a.set_xlabel("Share of the (N−1)! cyclic orders")
    for g in range(4):
        a.add_patch(Rectangle((.02 + .24 * g, 1.03), .035, .035, transform=a.transAxes,
                              color=ramp[g], clip_on=False))
        a.text(.065 + .24 * g, 1.047, f"genus {g}", transform=a.transAxes, va="center", fontsize=11)
    clean(a)
    for g, c, lab in ((0, S.BLUE, "genus 0"), (1, S.ORANGE, "genus 1"), (2, S.AQUA, "genus 2"),
                      (None, VIOLET, "any genus")):
        p = sorted((r["N"], r["method_upper"]) for r in M if r["genus"] == g and r["method_upper"])
        x, y = zip(*p)
        b.plot(x, y, "-o", color=c, lw=2, ms=9, mec="white", mew=1.5)
        b.text(x[-1] + .8, y[-1] + (.03 if g == 2 else -.04 if g is None else 0),
               f"{lab}\n{y[-1]:.3f}", va="center", fontsize=11.5)
    b.axhline(TAU, color=S.INK, lw=1.5), b.text(8, TAU + .02, "2π", fontsize=13)
    z = 14 * 1.2020569 / math.pi
    b.axhline(z, color=S.INK2, lw=1.2, ls=(0, (4, 3)))
    b.text(19, 5.235, "dashed: 14ζ(3)/π, limit without constraint", fontsize=11, color=S.INK2)
    b.set_xticks(sorted({r["N"] for r in M})), b.set_ylim(5.15, 6.4), b.set_xlim(7, 33)
    b.set_xlabel("Anchor points N on the full circle"), b.set_ylabel("Most that constant weights prove")
    b.grid(axis="y", color=S.GRID, lw=.8), b.set_axisbelow(True), clean(b)
    S.heading(fig, "Knowing the genus helps constant weights, most of all in genus 0 and 1",
              "Left: all cyclic orders by genus. Right: upper limits of the method, each backed by an "
              "explicit measure on direction maps\nof that genus. The genus 1 value still rises with N; "
              "its limit is not known.", gap=.06)
    S.save(fig, "06_genus")


def santalo():
    d = load("santalo.json")
    u, tau, rho = (np.array(d[k]) for k in ("u", "tau", "rho"))
    fig, axs = plt.subplots(1, 3, figsize=(16, 6.8), gridspec_kw=dict(width_ratios=[1, 1, 1.15]))
    fig.subplots_adjust(left=.03, right=.97, top=.75, bottom=.13, wspace=.18)
    for a, r, t in ((axs[0], lambda v: math.pi, "Hemisphere: every chord ends at the antipode"),
                    (axs[1], lambda v: np.interp(v, u, rho), "Cheapest exact map")):
        th = np.linspace(0, TAU, 300)
        seg, col = [], []
        for v in np.linspace(.015, .985, 34):
            for sg in (1, -1):
                q = r(v) * sg
                # bow each chord by its angle to the normal
                w = np.linspace(0, 1, 60)[:, None]
                A, B = np.array([1., 0]), np.array([math.cos(q), math.sin(q)])
                h = .75 * math.sin(abs(q) / 2)
                k = np.array([1 - h * math.sqrt(1 - v * v), sg * v * h])
                k2 = np.array([math.cos(q) * k[0] + math.sin(q) * k[1],
                               math.sin(q) * k[0] - math.cos(q) * k[1]])
                seg.append((1 - w)**3 * A + 3 * w * (1 - w)**2 * k + 3 * w**2 * (1 - w) * k2
                           + w**3 * B)
                col.append(v)
        a.add_collection(LineCollection(seg, array=np.array(col), cmap=GLOW, lw=1.8, alpha=.9))
        a.plot(np.cos(th), np.sin(th), color=S.INK, lw=2.5)
        a.plot(1, 0, "o", ms=12, color=S.INK, mec="white", zorder=5)
        a.set_aspect("equal"), a.axis("off"), a.set_title(t, fontsize=12.5, color=S.INK)
        a.set_xlim(-1.08, 1.08), a.set_ylim(-1.08, 1.08)
    a = axs[2]
    a.plot(u, tau, color=S.ORANGE, lw=8), a.plot(u, np.abs(rho), color=S.BLUE, lw=2.5)
    a.fill_between(u, np.abs(rho), tau, color=S.ORANGE, alpha=.12, lw=0)
    a.axhline(math.pi, color=S.INK, lw=1.2, ls=(0, (4, 3)))
    a.text(.99, math.pi + .05, "hemisphere: both equal π", ha="right", fontsize=11)
    a.axvline(math.sqrt(2) - 1, color=S.AXIS, lw=1)
    a.text(math.sqrt(2) - .985, .12, "u = √2 − 1", fontsize=11, color=S.INK2)
    a.text(.44, 1.72, "chord length τ and rim distance |ρ|\nagree again after the jump", fontsize=11.5)
    a.plot([], [], color=S.ORANGE, lw=8, label="chord length τ")
    a.plot([], [], color=S.BLUE, lw=2.5, label="rim distance |ρ|")
    a.legend(frameon=False, loc="lower left", fontsize=11, bbox_to_anchor=(0, .08))
    a.set_ylim(0, 3.5), a.set_xlim(0, 1), a.set_xlabel("u = sine of the angle to the normal"), clean(a)
    S.heading(fig, "Santaló's formula alone cannot beat 4.127",
              "Rotation-invariant exact scattering maps with chord length at least rim distance. The cheapest "
              "gives area 2π(4√2 − 5) ≈ 4.127, and dropping\nexactness or the chord through the centre "
              "gives 0. Curves are schematic; colour is u, from 0 (dark) to 1 (yellow).", x=.03, gap=.065)
    S.save(fig, "07_santalo")


def sphere(ax, r, key, T, norm):
    X, f = np.array(r["X"]), np.array(r[key])
    T = np.array(r[T])
    az, el = math.radians(-38), math.radians(28)
    Rz = np.array([[math.cos(az), -math.sin(az), 0], [math.sin(az), math.cos(az), 0], [0, 0, 1]])
    Rx = np.array([[1, 0, 0], [0, math.sin(el), math.cos(el)], [0, -math.cos(el), math.sin(el)]])
    Q = X @ Rz.T @ Rx.T
    nrm = Q[T].mean(1)
    vis = nrm[:, 2] > -.02 if key == "f0" else np.ones(len(T), bool)
    o = np.argsort(nrm[:, 2])
    o = o[vis[o]]
    c = GLOW(norm(f[T[o]].mean(1)))
    c[:, :3] *= (.62 + .38 * np.clip((nrm[o, 2] + 1) / 2, 0, 1))[:, None]
    ax.add_collection(PolyCollection(Q[T[o]][:, :, :2], facecolors=c, edgecolors=c, linewidths=.3))
    ax.set_xlim(-1.04, 1.04), ax.set_ylim(-1.04, 1.04), ax.set_aspect("equal"), ax.axis("off")


def handles():
    R = load("extremal_length.json")
    fig = plt.figure(figsize=(15, 8.6))
    norm = plt.Normalize(0, 2.2)
    one = [r for r in R if r["kind"] == "1 handle" and r["separation"] == .8]
    two = [r for r in R if r["kind"] == "2 handles"]
    show = [(one[1], "f0", "T0", "No handle"), (one[1], "f", "T", "One handle"),
            (two[1], "f", "T", "Two handles")]
    for i, (r, k, T, t) in enumerate(show):
        ax = fig.add_axes([.02 + .215 * i, .25, .21, .5])
        sphere(ax, r, k, T, norm)
        ratio = 1 if i == 0 else r["ratio"]
        ax.set_title(t, fontsize=13, fontweight="semibold", color=S.INK)
        ax.text(0, -1.12, f"least area: {ratio:.2f} × RP²", ha="center", va="top", fontsize=11.5)
    cb = fig.colorbar(plt.cm.ScalarMappable(norm, GLOW), cax=fig.add_axes([.19, .15, .29, .018]),
                      orientation="horizontal", extend="max")
    cb.outline.set_visible(False), cb.set_label("optimal stretch factor f")
    ax = fig.add_axes([.7, .13, .23, .58])
    for sep, c in ((.8, S.BLUE), (1.57, S.ORANGE), (2.34, S.AQUA)):
        p = [(r["radius"], r["ratio"]) for r in R if r["kind"] == "1 handle"
             and r["separation"] == sep]
        ax.plot(*zip(*p), "-o", color=c, lw=2, ms=9, mec="white", mew=1.5,
                label=f"one, discs {sep:g} apart")
    ax.plot(*zip(*[(r["radius"], r["ratio"]) for r in two]), "--s", color=VIOLET, lw=2, ms=8,
            mec="white", mew=1.5, label="two handles, discs 0.8 apart")
    ax.axhline(1, color=S.INK, lw=1.5)
    ax.text(.3, .97, "below 1: counterexample to the route", va="top", ha="right", fontsize=10.5)
    ax.set_xlabel("Radius of the glued discs"), ax.set_ylabel("Least area relative to RP²")
    ax.set_ylim(.75, None), clean(ax), ax.grid(axis="y", color=S.GRID, lw=.8), ax.set_axisbelow(True)
    ax.legend(frameon=False, fontsize=10.5, loc="upper left", bbox_to_anchor=(-.02, 1.17))
    S.heading(fig, "In every conformal class tested, handles make the surface more expensive",
              "Orientation covers of RP² with discs cut out and glued in pairs. The conformal factor is "
              "optimised so that every orientation-reversing\nloop has length at least π.", x=.03)
    S.save(fig, "08_extremal_length")


def triangles():
    import networkx as nx
    D = [load(p.name) for p in RES.glob("triangles_n*.json")]
    D = sorted((d for d in D if d["T_Z"][0] == d["T_Z"][1] == d["T_2"][0]), key=lambda d: d["n"])
    show = [d for d in D if d["n"] >= 6][-4:]
    fig = plt.figure(figsize=(16, 9.4))
    for q, d in enumerate(show):
        ax = fig.add_axes([.025 + .24 * q, .36, .23, .42])
        n = d["n"]
        tri = [t[:3] for t in d["chain_Z"]]
        G = nx.Graph([(t[i], t[j]) for t in tri for i, j in ((0, 1), (1, 2), (0, 2))])
        cnt = {}
        for t in tri:
            for i, j in ((0, 1), (1, 2), (0, 2)):
                e = tuple(sorted((t[i], t[j])))
                cnt[e] = cnt.get(e, 0) + 1
        B = nx.Graph([e for e, c in cnt.items() if c == 1])
        cyc = [u for u, _ in nx.find_cycle(B)]
        assert len(cyc) == n
        pos = {v: np.array([math.cos(math.pi / 2 + TAU * i / n), math.sin(math.pi / 2 + TAU * i / n)])
               for i, v in enumerate(cyc)}
        inn = [v for v in G if v not in pos]
        for v in inn:
            pos[v] = np.zeros(2)
        for _ in range(3000):
            for v in inn:
                pos[v] = np.mean([pos[u] for u in G[v]], 0)
        dist = np.array([min(nx.shortest_path_length(G, v, u) for u in cyc) for v in G])
        depth = dict(zip(G, dist))
        val = [np.mean([np.linalg.norm(pos[v]) for v in t]) for t in tri]
        ax.add_collection(PolyCollection([[pos[v] for v in t] for t in tri], array=-np.array(val),
                                         cmap=GLOW, clim=(-1.0, -.0), edgecolors="white",
                                         linewidths=2.2))
        for v in G:
            ax.plot(*pos[v], "o", ms=8 if depth[v] == 0 else 6, color=S.INK, mec="white", mew=1.2)
        ax.set_xlim(-1.08, 1.08), ax.set_ylim(-1.3, 1.08), ax.set_aspect("equal"), ax.axis("off")
        ax.text(0, -1.14, f"n = {n}: {d['T_Z'][1]} triangles", ha="center", va="top", fontsize=13,
                fontweight="semibold")
    ax = fig.add_axes([.06, .09, .88, .2])
    ns = [d["n"] for d in D]
    share = [d["T_Z"][1] * math.sqrt(3) / 4 * TAU / d["n"]**2 for d in D]
    ax.bar(ns, share, .55, color=S.BLUE)
    for n, s in zip(ns, share):
        ax.text(n, s + .015, f"{s:.2f}", ha="center", fontsize=11)
    ax.axhline(1, color=S.INK, lw=1.5)
    ax.text(ns[-1] + .45, 1.02, "hemisphere", ha="right", fontsize=11)
    ax.set_xticks(ns), ax.set_xlabel("Cycle length n"), ax.set_ylim(0, 1.2), ax.set_yticks([0, .5, 1])
    ax.set_ylabel("Area / hemisphere\n(equilateral)"), clean(ax)
    S.heading(fig, "The cheapest triangle fillings of short cycles are disks",
              "Least number of triangles over all surfaces of every genus, orientable or not, whose edge paths "
              "make no shortcut between rim vertices.\nHandles and cross-caps save nothing for these n. "
              "Areas below 1 are possible because only vertex distances are controlled.", x=.03)
    S.save(fig, "09_triangles")


ALL = dict(bounds=bounds, convergence=convergence, weights=weights, hemisphere=hemisphere,
           stars=stars, genus=genus_fig, santalo=santalo, handles=handles, triangles=triangles)
if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    for k in sys.argv[1:] or ALL:
        ALL[k]()
