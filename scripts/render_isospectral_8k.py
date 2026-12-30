#!/usr/bin/env python3
"""Render the four 7680 x 4320 figures on Sunada-isospectral fillings of the circle.

Every plotted number is read from ``results/isospectral_manifolds.json`` and
``results/isospectral_data.npz`` (written by ``scripts/isospectral_attack.py``) or comes from an
exact formula that is printed on the figure. Nothing is typed in by hand.

    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/render_isospectral_8k.py

``--only 1 3`` renders some figures, ``--out DIR`` changes the output directory and ``--json`` /
``--npz`` change the inputs (used for layout tests with files kept outside the repository).
"""

from __future__ import annotations

import argparse
import gc
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.collections import LineCollection
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.lines import Line2D
from matplotlib.patches import Circle, FancyArrowPatch
from PIL import Image

ROOT = Path(__file__).resolve().parent.parent
DPI, SIZE = 480, (16, 9)
SHEETS = 7
DRAFT = False
TWO_PI = 2 * np.pi

# Reference palette (validated for color-vision deficiency on a white surface).
INK, INK2, GRID, AXIS = "#191919", "#666666", "#e7e7e7", "#c2c2c2"
C1, C2, C3 = "#257de0", "#f47230", "#00b894"        # M1, M2, references / control
VIOLET, RED = "#6a4ce2", "#ec4647"
GEN = [C1, C2, C3, VIOLET, "#ee7fac", "#008a17", "#f2a600"]
BLUES = ["#ffffff", "#cce3fd", "#9dc8f7", "#6aabf1", "#338ced", "#2370cd", "#1757ac", "#0e3d7e"]
SEQ = LinearSegmentedColormap.from_list("seq", BLUES)
SEQ_R = SEQ.reversed()
DIV = LinearSegmentedColormap.from_list(
    "div", ["#0e3d7e", "#257de0", "#84b9f3", "#efefef", "#f2a09f", "#dc3c3d", "#8a1a1b"])
GENUS_C = ["#84b9f3", "#519ced", "#257de0", "#1757ac", "#0e3d7e"]     # ordinal ramp, genus 0-4
GENUS_M = ["o", "s", "^", "D", "v"]

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Helvetica Neue", "Arial", "DejaVu Sans"],
    "mathtext.fontset": "stixsans", "font.size": 10, "axes.titlesize": 11.5,
    "axes.titleweight": "medium", "axes.titlelocation": "left", "axes.labelsize": 10.5,
    "axes.edgecolor": AXIS, "axes.labelcolor": INK2, "axes.titlecolor": INK,
    "text.color": INK, "xtick.color": INK2, "ytick.color": INK2, "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5, "axes.spines.top": False, "axes.spines.right": False,
    "axes.linewidth": 0.8, "grid.color": GRID, "grid.linewidth": 0.6, "axes.axisbelow": True,
    "legend.frameon": False, "legend.fontsize": 9.5, "figure.facecolor": "white",
    "lines.solid_capstyle": "round", "lines.solid_joinstyle": "round",
})


def title(fig, main, sub):
    fig.text(0.03, 0.962, main, fontsize=18, weight="medium", va="center")
    fig.text(0.03, 0.925, sub, fontsize=11, color=INK2, va="center")


def footer(fig, text):
    fig.text(0.03, 0.018, text, fontsize=8.5, color=INK2, va="center")


def save(fig, path):
    if DRAFT:                                           # layout test, never for the final files
        fig.savefig(path.with_suffix(".draft.png"), dpi=120)
        plt.close("all")
        gc.collect()
        return
    fig.savefig(path, dpi=DPI)
    plt.close("all")
    gc.collect()
    im = Image.open(path)
    assert im.size == (7680, 4320), im.size
    im.close()
    print(f"{path}  7680x4320  {path.stat().st_size / 1e6:.2f} MB", flush=True)


# ---------------------------------------------------------------- data helpers

class Data:
    def __init__(self, jpath, npath):
        self.j = json.loads(Path(jpath).read_text())
        self.z = np.load(npath)
        self.fam = {f["id"]: f for f in self.j["families"]}

    def kind(self, k):
        return sorted((f for f in self.fam.values() if f["kind"] == k), key=lambda f: f["genus"])


def cycles(p):
    """Nontrivial cycles of a permutation, 1-based, e.g. '(1 4)(2 7)'."""
    out, seen = "", set()
    for i in range(len(p)):
        c = []
        while i not in seen:
            seen.add(i)
            c.append(str(i + 1))
            i = p[i]
        if len(c) > 1:
            out += "(" + " ".join(c) + ")"
    return out


def boundary_cycle(perms):
    """Sheets in the order in which the boundary circle meets them."""
    out, s = [0], 0
    while True:
        for p in perms:
            s = p[s]
        if s == 0:
            return out
        out.append(s)


def sheet_tri(d, fid):
    """Base triangles drawn separately, so that values may jump across the slits."""
    xy, tri = d.z[f"{fid}_base_xy"], d.z[f"{fid}_base_tri"]
    return xy[tri].reshape(-1, 2), np.arange(3 * len(tri)).reshape(-1, 3)


def lift_path(d, fid, m, perms):
    """Assign a sheet to every segment of the saved path (continuity across cover edges)."""
    xy, tri = d.z[f"{fid}_base_xy"], d.z[f"{fid}_base_tri"]
    cv, cross = d.z[f"{fid}_{m}_cv"], d.z[f"{fid}_base_cross"]
    pts, ends = d.z[f"{fid}_{m}_path_xy"], d.z[f"{fid}_{m}_path"][[0, -1]]
    a, b, c = xy[tri[:, 0]], xy[tri[:, 1]], xy[tri[:, 2]]
    det = (b[:, 0] - a[:, 0]) * (c[:, 1] - a[:, 1]) - (b[:, 1] - a[:, 1]) * (c[:, 0] - a[:, 0])

    def bary(p):
        q = p - a
        u = (q[:, 0] * (c - a)[:, 1] - q[:, 1] * (c - a)[:, 0]) / det
        v = ((b - a)[:, 0] * q[:, 1] - (b - a)[:, 1] * q[:, 0]) / det
        return np.c_[1 - u - v, u, v]

    P = [list(range(SHEETS))] + [list(p) for p in perms]
    lam = [bary(p) for p in pts]
    # state: (triangle, sheet) of the current segment; neighbours share the node on the path
    layers = []
    for i in range(len(pts) - 1):
        ok = np.flatnonzero((lam[i].min(1) > -1e-7) & (lam[i + 1].min(1) > -1e-7))
        nxt = {}
        for t in ok.tolist():
            for s in range(SHEETS):
                if i == 0:
                    v = int(np.argmax(lam[0][t]))
                    if cv[t, s, v] == ends[0]:
                        nxt[(t, s)] = None
                    continue
                for (t0, s0) in layers[-1]:
                    if node_joined(t0, s0, t, s, lam[i], tri, cv, cross, P):
                        nxt[(t, s)] = (t0, s0)
                        break
        assert nxt, "path does not lift"
        layers.append(nxt)
    last = [q for q in layers[-1]
            if cv[q[0], q[1], int(np.argmax(lam[-1][q[0]]))] == ends[1]]
    assert last, "lifted path misses its end point"
    q, out = last[0], []
    for lay in reversed(layers):
        out.append(q[1])
        q = lay[q]
    return pts, out[::-1]


def node_joined(t0, s0, t1, s1, lam, tri, cv, cross, P):
    """Do (t0, s0) and (t1, s1) contain the same cover node (barycentrics ``lam`` in the base)?"""
    k0, k1 = np.flatnonzero(lam[t0] > 1e-7), np.flatnonzero(lam[t1] > 1e-7)
    if len(k0) == 1:                                    # a vertex: compare cover vertices
        return cv[t0, s0, k0[0]] == cv[t1, s1, k1[0]]
    if t0 == t1:
        return s0 == s1
    side = 3 - int(k0.sum())                            # interior of an edge: cross it
    return P[int(cross[t0, side]) + 1][s0] == s1


def slits(d, fid):
    out, g = [], 0
    while f"{fid}_slit{g}_xy" in d.z.files:
        out.append(d.z[f"{fid}_slit{g}_xy"])
        g += 1
    return out


# ---------------------------------------------------------------- figure 1

def fig1(d, out, fid="g1_thin"):
    f, z = d.fam[fid], d.z
    xy, tri = z[f"{fid}_base_xy"], z[f"{fid}_base_tri"]
    bd = z[f"{fid}_base_bdry"]
    sl = slits(d, fid)
    R = np.linalg.norm(xy[bd], axis=1).max()
    perms = {"M1": f["monodromy_points"], "M2": f["monodromy_lines"]}
    fig = plt.figure(figsize=SIZE)
    title(fig, f"A Sunada pair of genus {f['genus']}: same base disk, two different gluings",
          "Two degree-7 branched covers of one disk with cone points. Their Dirichlet, "
          "Neumann and "
          "Steklov spectra agree; the covers are not isometric.")

    ax = fig.add_axes([0.025, 0.42, 0.25, 0.445])
    ax.triplot(xy[:, 0], xy[:, 1], tri, color=GRID, lw=0.5)
    ax.plot(*np.r_[xy[bd], xy[bd[:1]]].T, color=INK, lw=1.6)
    for g, s in enumerate(sl):
        ax.plot(*s.T, color=GEN[g], lw=2.6)
        ax.plot(*s[0], "o", ms=9, mfc=GEN[g], mec="white", mew=1.4, zorder=5)
        e = s[-1] / np.linalg.norm(s[-1])
        ax.text(*(1.1 * R * e), f"$a_{g + 1}$", fontsize=13, ha="center", va="center")
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set(xlim=(-1.18 * R, 1.18 * R), ylim=(-1.18 * R, 1.18 * R))
    fig.text(0.03, 0.873, "Base disk $D$, with branch points and slits", fontsize=12.5,
             weight="medium")
    fig.text(0.15, 0.405, rf"boundary length $2\pi/7$, {len(sl)} branch points"
             "\n(drawn flat; the metric is given by edge lengths)", fontsize=9.5, color=INK2,
             ha="center", va="top")

    y0 = 0.325
    fig.text(0.03, y0, "Gluing of the sheets across each slit", fontsize=12.5, weight="medium")
    for x, t in ((0.07, "$M_1$: 7 points"), (0.17, "$M_2$: 7 lines")):
        fig.text(x, y0 - 0.034, t, fontsize=10, color=INK2)
    dy = min(0.034, 0.17 / len(sl))
    for g in range(len(sl)):
        y = y0 - 0.068 - g * dy
        fig.add_artist(Line2D([0.031, 0.043], [y + 0.005] * 2, color=GEN[g], lw=3,
                              solid_capstyle="round"))
        fig.text(0.048, y, f"$a_{g + 1}$", fontsize=11)
        fig.text(0.07, y, cycles(perms["M1"][g]), fontsize=10.5)
        fig.text(0.17, y, cycles(perms["M2"][g]), fontsize=10.5)
    fig.text(0.03, y0 - 0.068 - len(sl) * dy - 0.012,
             "(1 4) means: crossing the slit moves between sheets 1 and 4.\n"
             "Sheets that are not listed continue straight across.", fontsize=9, color=INK2,
             va="top", linespacing=1.4)

    for m, x0 in (("M1", 0.29), ("M2", 0.65)):
        ax = fig.add_axes([x0, 0.215, 0.345, 0.345 * 16 / 9])
        draw_cover(ax, d, fid, m, perms[m], sl, xy, bd, R)
        name = "points" if m == "M1" else "lines"
        fig.text(x0 + 0.012, 0.873, f"$M_{m[1]}$: sheets = {name} of the Fano plane",
                 fontsize=12.5, weight="medium")
        i, j = f[m]["delta_pair"]
        D, th = z[f"{fid}_{m}_dist"], z[f"{fid}_theta"]
        dc = abs(th[i] - th[j])
        dc = min(dc, TWO_PI - dc)
        fig.text(x0 + 0.1725, 0.205, "red: computed shortest path between two boundary points\n"
                 rf"$d_M = {D[i, j]:.4f}$,  $d_{{S^1}} = {dc:.4f}$,  "
                 rf"$d_M/d_{{S^1}} = {D[i, j] / dc:.4f}$", fontsize=10, ha="center", va="top",
                 linespacing=1.5)

    gap = max(f["max_rel_spectral_gap"].values())
    cells = [("genus of both covers", f"{f['genus']}"),
             ("boundary length of both", f"{f['boundary_length'] / np.pi:.6g}" + r"$\,\pi$"),
             ("area of both", f"{f['area']:.4f}"),
             ("largest relative difference,\n50 eigenvalues, 3 spectra", sci(gap)),
             ("boundary distances differ by at\nleast (over rotations, reflections)",
              f"{f['distance_profile_gap']:.4f}")]
    for q, (lab, val) in enumerate(cells):
        x = 0.31 + q * 0.137
        fig.text(x, 0.105, val, fontsize=15, weight="medium", va="center")
        fig.text(x, 0.082, lab, fontsize=8.8, color=INK2, va="top", linespacing=1.3)
    footer(fig, "Curved links join the sheets swapped at a slit. The outer ring orders "
                "the sheets as "
           "the single boundary circle meets them. Data: results/isospectral_data.npz, family "
           f"{fid}.")
    save(fig, out / "01_sunada_transplantation_covers.png")


def sci(x):
    e = int(np.floor(np.log10(x)))
    return rf"${x / 10 ** e:.1f}\times10^{{{e}}}$"


def draw_cover(ax, d, fid, m, perms, sl, xy, bd, R):
    order = boundary_cycle(perms)
    ring, r = 1.0, 0.3
    cen = {}
    for q, s in enumerate(order):
        a = np.pi / 2 + TWO_PI * q / SHEETS
        cen[s] = ring * np.array([np.cos(a), np.sin(a)])
    ax.add_patch(Circle((0, 0), ring + r + 0.09, fc="none", ec=AXIS, lw=1.0))
    pts, sh = lift_path(d, fid, m, perms)
    used = {}
    for g, p in enumerate(perms):
        for a in range(SHEETS):
            b = p[a]
            if a >= b:
                continue
            n = used.get((a, b), 0)
            used[(a, b)] = n + 1
            u, v = cen[a], cen[b]
            w = v - u
            side = np.sign(w[1] * (u + v)[0] - w[0] * (u + v)[1]) or 1.0
            gap = abs(order.index(a) - order.index(b))
            bend = {1: 0.0, 2: 0.22, 3: 0.08}[min(gap, SHEETS - gap)] + 0.2 * n
            rad = -side * bend                          # bend towards the middle of the ring
            ax.add_patch(FancyArrowPatch(u, v, arrowstyle="-", lw=2.2, color=GEN[g],
                                         shrinkA=0, shrinkB=0, zorder=1,
                                         connectionstyle=f"arc3,rad={rad}"))
            c = 0.5 * (u + v) + rad / 2 * np.array([w[1], -w[0]])
            ax.text(*c, f"$a_{g + 1}$", fontsize=9, ha="center", va="center", zorder=6,
                    bbox=dict(boxstyle="circle,pad=0.12", fc="white", ec="none"))
    for s, c in cen.items():
        q = lambda p: c + r * np.asarray(p) / R
        ax.add_patch(Circle(c, r, fc="white", ec="none", zorder=2))
        ax.plot(*q(np.r_[xy[bd], xy[bd[:1]]]).T, color=INK, lw=1.2, zorder=3)
        for g, t in enumerate(sl):
            on = perms[g][s] != s
            ax.plot(*q(t).T, color=GEN[g] if on else "#d5d5d5", lw=2.0 if on else 1.0, zorder=3)
            ax.plot(*q(t[0]), "o", ms=4.5, mfc=GEN[g] if on else "#d5d5d5", mec="white",
                    mew=0.6, zorder=4)
        seg = [q(pts[i:i + 2]) for i in range(len(sh)) if sh[i] == s]
        if seg:
            ax.add_collection(LineCollection(seg, colors="white", linewidths=4.4, zorder=5,
                                             capstyle="round"))
            ax.add_collection(LineCollection(seg, colors=RED, linewidths=2.6, zorder=5.1,
                                             capstyle="round"))
        e = c / np.linalg.norm(c)
        ax.text(*(e * (ring + r + 0.09)), str(s + 1), fontsize=12, weight="medium", ha="center",
                va="center", bbox=dict(boxstyle="circle,pad=0.25", fc="white", ec=AXIS, lw=0.8))
    for p, s in ((pts[0], sh[0]), (pts[-1], sh[-1])):
        ax.plot(*(cen[s] + r * p / R), "o", ms=7, mfc=RED, mec="white", mew=1.2, zorder=7)
    ax.set_aspect("equal")
    ax.axis("off")
    lim = ring + r + 0.2
    ax.set(xlim=(-lim, lim), ylim=(-lim, lim))


# ---------------------------------------------------------------- figure 2

SPEC = (("dirichlet", r"Dirichlet $\lambda_k$"), ("neumann", r"Neumann $\mu_k$"),
        ("steklov", r"Steklov $\sigma_k$"))


def fig2(d, out, kind="thin", heat_id="g1_thin", mode=1, nk=20):
    fams, z = d.kind(kind), d.z
    fig = plt.figure(figsize=SIZE)
    title(fig, "Spectra of the Sunada pairs, genus 0 to 4: $M_1$ and $M_2$ agree to "
               "rounding error",
          "Finite elements on separately assembled covers. The control has the same "
          "branch data and "
          "sheet number but is not a Sunada partner of $M_1$.")
    fig.legend(handles=[Line2D([], [], color=C1, lw=2.4, label="$M_1$ (points)"),
                        Line2D([], [], color=C2, lw=2.4, label="$M_2$ (lines)")],
               loc="upper right", bbox_to_anchor=(0.985, 0.985), ncol=2, fontsize=10.5)

    for q, (s, lab) in enumerate(SPEC):
        ax = fig.add_axes([0.045 + q * 0.155, 0.545, 0.122, 0.315])
        for f in fams:
            g = f["genus"]
            for m, c, x in (("M1", C1, g - 0.2), ("M2", C2, g + 0.2)):
                y = np.array(f[m][s][:nk])
                ax.hlines(y, x - 0.17, x + 0.17, color=c, lw=1.3)
        ax.set_title(f"{lab}, first {nk}")
        ax.set_xticks([f["genus"] for f in fams])
        ax.set_xlabel("genus")
        ax.grid(axis="y")
        ax.set_ylim(bottom=0)
        ax.tick_params(length=0)

    ax = fig.add_axes([0.545, 0.545, 0.435, 0.315])
    marks = {"dirichlet": "o", "neumann": "s", "steklov": "^"}
    floor = 1e-17
    for f in fams:
        for s, _ in SPEC:
            sk = 0 if s == "dirichlet" else 1
            a = np.array(f["M1"][s][sk:])
            for other, c in (("M2", C1), ("control", C3)):
                b = np.array(f[other][s][sk:])
                r = np.maximum(np.abs(a - b) / np.maximum(a, b), floor)
                ax.plot(np.arange(len(a)) + 1, r, marks[s], ms=3.2, color=c, alpha=0.75,
                        mew=0)
    ax.set_yscale("log")
    ax.set_ylim(floor / 2, 5)
    ax.set_xlim(0, 51)
    ax.grid(axis="y")
    ax.tick_params(length=0)
    ax.set_title(f"Relative difference from $M_1$, all {len(fams)} genera")
    ax.set_xlabel("index $k$ (zero eigenvalue omitted)")
    h = [Line2D([], [], marker="o", ls="", color=C3, label="control against $M_1$"),
         Line2D([], [], marker="o", ls="", color=C1, label="$M_2$ against $M_1$")]
    h += [Line2D([], [], marker=marks[s], ls="", color=INK2, label=s.capitalize())
          for s, _ in SPEC]
    ax.legend(handles=h, loc="center right", bbox_to_anchor=(1.0, 0.56), ncol=5, fontsize=9,
              handletextpad=0.2, columnspacing=1.2)

    heat_panel(fig.add_axes([0.045, 0.09, 0.355, 0.345]), d, heat_id)
    nodal_panel(fig, d, fams, mode, [0.44, 0.07, 0.545, 0.375])
    footer(fig, f"Data: results/isospectral_manifolds.json and isospectral_data.npz, family "
           f"'{kind}'. Differences below $10^{{-17}}$ are drawn at $10^{{-17}}$. "
           "Control points below "
           "$10^{-12}$: eigenvalues of functions lifted from the base disk, shared by "
           "every cover.")
    save(fig, out / "02_steklov_laplace_isospectral_spectra.png")


def heat_panel(ax, d, fid):
    f, z = d.fam[fid], d.z
    area, L = f["area"], f["boundary_length"]
    spec = {m: [np.asarray(z[f"{fid}_{m}_{s}250"]) for s in ("dirichlet", "neumann")]
            for m in ("M1", "M2")}
    lmax = min(v[-1] for p in spec.values() for v in p)
    t = np.geomspace(0.6 / lmax, 400 / lmax, 400)

    def tr(ev):
        return 4 * np.pi * t * np.exp(-t[:, None] * ev[None]).sum(1)

    for m, c, ls, lw in (("M1", C1, "-", 3.2), ("M2", C2, (0, (4, 3)), 1.8)):
        for ev in spec[m]:
            ax.plot(t, tr(ev), color=c, ls=ls, lw=lw)
        ax.plot(t, 0.5 * (tr(spec[m][0]) + tr(spec[m][1])), color=c, ls=ls, lw=lw)
    ax.axhline(area, color=INK2, lw=1.2, ls=(0, (6, 4)))
    cut = 5 / lmax
    ax.axvspan(t[0], cut, color="#f0f0f0", lw=0)
    ax.set_xscale("log")
    ax.set_xlim(t[0], t[-1])
    top = 2.6 * area
    ax.set_ylim(0, top)
    ax.text(cut * 0.93, 0.97 * top, "cut-off range:\n250 eigenvalues\nare too few", fontsize=9,
            color=INK2, ha="right", va="top")
    ax.text(t[-1], area * 1.02, f"Area = {area:.4f}", fontsize=9.5, ha="right", va="bottom")
    dv, nv = tr(spec["M1"][0]), tr(spec["M1"][1])
    for name, v, off, ha in (("Neumann", nv, (-4, 6), "right"), ("mean", 0.5 * (dv + nv), (0, 7),
                             "right"), ("Dirichlet", dv, (6, 4), "left")):
        k = min(230, int(np.argmax(v > 0.9 * top)) or 230)
        ax.annotate(name, (t[k], v[k]), xytext=off, textcoords="offset points", fontsize=9.5,
                    color=INK2, ha=ha)
    ax.grid(axis="y")
    ax.tick_params(length=0)
    ax.tick_params(axis="x", pad=6)
    ax.set_xlabel("time $t$")
    ax.set_title(rf"Heat trace $4\pi t\,\mathrm{{Tr}}\,e^{{-t\Delta}}$, genus {f['genus']}: "
                 "compared with the area")
    err = [w["rel_error"] for w in f["M1"]["heat_trace_250"]["windows"]]
    ax.text(t[-1], 0.6 * area, f"area estimated from {len(err)} time windows:\n"
            f"relative error {min(err):+.1%} to {max(err):+.1%}".replace("-", "−"), fontsize=9,
            color=INK2, ha="right", va="center")


def inner(v, tri, bd):
    """Replace the exact zeros on the boundary by tiny values with the sign found next to it, so
    that the contour shows the zero set inside the surface and not the boundary itself."""
    v = v.reshape(-1, 3).copy()
    on = np.isin(tri, bd)
    mean = (v * ~on).sum(1) / np.maximum((~on).sum(1), 1)
    v[on] = (1e-6 * np.where(mean == 0, 1, mean))[:, None].repeat(3, 1)[on]
    return v.ravel()


def nodal_panel(fig, d, fams, mode, box):
    x0, y0, w, h = box
    fig.text(x0, y0 + h - 0.002, f"Dirichlet eigenfunction number {mode + 1} on the seven sheets",
             fontsize=11.5, weight="medium", va="bottom")
    top = h - 0.055
    rows, cw = len(fams), (w - 0.075) / 14.6
    ch = top / rows
    for m, x in (("M1", x0 + 0.045 + 3.5 * cw), ("M2", x0 + 0.045 + 11.1 * cw)):
        fig.text(x, y0 + top + 0.008, f"$M_{m[1]}$, sheets 1 to 7", fontsize=10, color=INK2,
                 ha="center", va="bottom")
    for r, f in enumerate(fams):
        fid = f["id"]
        y = y0 + top - (r + 1) * ch
        fig.text(x0, y + ch / 2, f"genus {f['genus']}", fontsize=10, color=INK2, va="center")
        P, T = sheet_tri(d, fid)
        xy, bd = d.z[f"{fid}_base_xy"], d.z[f"{fid}_base_bdry"]
        R = np.linalg.norm(xy[bd], axis=1).max()
        for a, m in enumerate(("M1", "M2")):
            u = d.z[f"{fid}_{m}_dirichlet_vec"][:, mode].astype(float)
            u = u / u[np.argmax(np.abs(u))]
            cv = d.z[f"{fid}_{m}_cv"]
            ax = fig.add_axes([x0 + 0.045 + a * 7.6 * cw, y, 7 * cw, ch])
            step = 2.14 * R
            for s in range(SHEETS):
                v = u[cv[:, s]].ravel()
                X, Y = P[:, 0] + s * step, P[:, 1]
                im = ax.tripcolor(X, Y, T, v, shading="gouraud", cmap=DIV, vmin=-1, vmax=1,
                                  rasterized=True)
                if v.min() < 0 < v.max():
                    ax.tricontour(X, Y, T, inner(v, d.z[f"{fid}_base_tri"], bd), levels=[0],
                                  colors=INK, linewidths=0.9)
                ring = np.r_[xy[bd], xy[bd[:1]]]
                ax.plot(ring[:, 0] + s * step, ring[:, 1], color=INK2, lw=0.7)
            ax.set_aspect("equal")
            ax.set(xlim=(-1.06 * R, 6 * step + 1.06 * R), ylim=(-1.06 * R, 1.06 * R))
            ax.axis("off")
    cax = fig.add_axes([x0 + w - 0.022, y0 + 0.03, 0.006, top - 0.06])
    cb = fig.colorbar(im, cax=cax, ticks=[-1, 0, 1])
    cb.outline.set_visible(False)
    cb.ax.tick_params(length=0, labelsize=9)
    fig.text(x0, y0 - 0.008, "Black: zero set. Values at the coarse mesh vertices, "
                             "scaled so that "
             "the largest is 1. Transplantation mixes sheets, so the patterns of $M_1$ and $M_2$ "
             "differ.", fontsize=9, color=INK2, va="top")


# ---------------------------------------------------------------- figure 3

KIND_LABEL = {"thin": "thin base", "collar": "flat collar", "near_extremal": "hemisphere-like",
              "adversarial": "area-minimized"}
KIND_M = {"thin": "o", "collar": "s", "near_extremal": "^", "adversarial": "D"}


def circle_dist(th):
    d = np.abs(th[:, None] - th[None])
    return np.minimum(d, TWO_PI - d)


def aligned(d, f):
    """Boundary distances of M1 and of M2 after the rotation/reflection that fits best."""
    fid = f["id"]
    A, B = (d.z[f"{fid}_{m}_dist"].astype(float) for m in ("M1", "M2"))
    s, r = f["distance_profile_best_symmetry"]
    p = (s * np.arange(len(A)) + r) % len(A)
    return A, B[np.ix_(p, p)]


def heat(ax, M, cmap, lim, ttl):
    im = ax.imshow(M, origin="lower", extent=(0, 2, 0, 2), cmap=cmap, vmin=lim[0], vmax=lim[1],
                   interpolation="nearest")
    t = [0, 0.5, 1, 1.5, 2]
    ax.set_xticks(t, ["0", "π/2", "π", "3π/2", "2π"])
    ax.set_yticks(t, ["0", "π/2", "π", "3π/2", "2π"])
    ax.tick_params(length=0)
    ax.spines[:].set_visible(False)
    ax.set_title(ttl)
    ax.set_xlabel(r"$\theta_j$", labelpad=1)
    return im


def bar(fig, im, box, label):
    cb = fig.colorbar(im, cax=fig.add_axes(box))
    cb.outline.set_visible(False)
    cb.ax.tick_params(length=0, labelsize=9)
    cb.set_label(label, fontsize=10)


def fig3(d, out, first="g1_thin", second="g2_near_extremal"):
    fig = plt.figure(figsize=SIZE)
    title(fig, "Same spectra and same shortcut factor, but boundary distances can differ",
          r"$M_1$ and $M_2$ are Sunada partners. $M_2$ is shown after the rotation or "
          r"reflection of "
          r"the boundary circle that makes its distances closest to those of $M_1$.")
    w = 0.158
    h = w * 16 / 9
    x1, x2, x3 = 0.045, 0.045 + w + 0.02, 0.045 + 2 * w + 0.09
    for q, fid in enumerate((first, second)):
        f = d.fam[fid]
        y = 0.565 - q * 0.445
        dc = circle_dist(d.z[f"{fid}_theta"])
        A, B = aligned(d, f)
        lo = min((A - dc).min(), (B - dc).min())
        gap = np.abs(A - B).max()
        name = f"genus {f['genus']}, {KIND_LABEL[f['kind']]}"
        for x, M, m in ((x1, A, "M_1"), (x2, B, "M_2")):
            ax = fig.add_axes([x, y, w, h])
            im = heat(ax, M - dc, SEQ_R, (lo, 0), f"${m}$: {name}")
            if m == "M_1":
                ax.set_ylabel(r"$\theta_i$", labelpad=0)
            else:
                ax.set_yticklabels([])
        bar(fig, im, [x2 + w + 0.008, y, 0.007, h], r"$d_M-d_{S^1}$")
        ax = fig.add_axes([x3, y, w, h])
        im = heat(ax, A - B, DIV, (-gap, gap), f"difference, at most {gap:.3f}")
        ax.set_yticklabels([])
        bar(fig, im, [x3 + w + 0.008, y, 0.007, h], r"$d_{M_1}-d_{M_2}$")

    fams = sorted(d.fam.values(), key=lambda f: (list(KIND_M).index(f["kind"]), f["genus"]))
    ax = fig.add_axes([0.735, 0.565, 0.245, h])
    ax.plot([0, 1.08], [0, 1.08], color=INK2, lw=1.2, ls=(0, (6, 4)))
    for f in fams:
        ax.plot(f["M1"]["delta"], f["M2"]["delta"], KIND_M[f["kind"]], ms=8, color=C1,
                mec="white", mew=1.0)
    ax.set(xlim=(0, 1.08), ylim=(0, 1.08))
    ax.grid()
    ax.tick_params(length=0)
    ax.set_xlabel(r"$\delta(M_1)$", labelpad=1)
    ax.set_ylabel(r"$\delta(M_2)$")
    ax.set_title(r"Check of the theorem $\delta(M_1)=\delta(M_2)$")
    ax.annotate("collar pairs: $\\delta=1$,\nas for the hemisphere", (1, 1), xytext=(0.55, 0.97),
                fontsize=9.5, color=INK2, ha="center", va="center",
                arrowprops=dict(arrowstyle="-", color=AXIS, shrinkB=6))
    kinds = [k for k in KIND_M if d.kind(k)]
    ax.legend(handles=[Line2D([], [], marker=KIND_M[k], ls="", ms=7, color=C1,
                              label=KIND_LABEL[k]) for k in kinds], loc="lower right")

    ax = fig.add_axes([0.735, 0.12, 0.245, h])
    floor = 1e-17
    lab, ticks, x = [], [], 0
    prev = None
    for f in fams:
        x += 1 if f["kind"] == prev or prev is None else 1.8
        prev = f["kind"]
        dd = max(abs(f["M1"]["delta"] - f["M2"]["delta"]), floor)
        ax.plot(x - 0.16, max(f["distance_profile_gap"], floor), "o", ms=7, color=C2,
                mec="white", mew=0.8)
        ax.plot(x + 0.16, dd, "s", ms=6.5, color=C1, mec="white", mew=0.8)
        ticks.append(x)
        lab.append(str(f["genus"]))
    ax.set_yscale("log")
    ax.set_ylim(floor / 4, 3e4)
    ax.set_yticks([1e-16, 1e-12, 1e-8, 1e-4, 1])
    ax.minorticks_off()
    ax.set_xticks(ticks, lab)
    ax.tick_params(length=0)
    ax.grid(axis="y")
    ax.set_xlabel("genus", labelpad=1)
    ax.set_title("All pairs: what differs and what does not")
    for k in kinds:
        xs = [t for t, f in zip(ticks, fams) if f["kind"] == k]
        ax.text(np.mean(xs), 40, KIND_LABEL[k].replace(" ", "\n").replace("-", "-\n"),
                fontsize=8.8, color=INK2,
                ha="center", va="bottom", linespacing=1.1)
    ax.legend(handles=[Line2D([], [], marker="o", ls="", ms=7, color=C2,
                              label=r"largest $|d_{M_1}-d_{M_2}|$, best alignment"),
                       Line2D([], [], marker="s", ls="", ms=6.5, color=C1,
                              label=r"$|\delta(M_1)-\delta(M_2)|$")],
              loc="center", bbox_to_anchor=(0.5, 0.52), fontsize=9)
    footer(fig, r"$\delta(M)=\min\, d_M/d_{S^1}$ over boundary pairs. Computed distances are "
           "lengths of actual paths, so they are upper bounds. Theorem: results/"
           "isospectral_manifolds.md, section 4. Differences below $10^{-17}$ are drawn "
           "at $10^{-17}$.")
    save(fig, out / "03_boundary_rigidity_vs_isospectrality.png")


# ---------------------------------------------------------------- figure 4

def ref_name(r):
    i = str(r["id"])
    if r["kind"] == "zoll":
        smooth = abs(r["cone_angle_at_pole"] - TWO_PI) < 1e-9
        eps = f"{r['epsilon']:+.3g}".replace("-", "−")
        return f"Zoll{'' if smooth else ', cone pole'}, ε = {eps}"
    return {"hemisphere": "round hemisphere", "flat_disk": "flat unit disk",
            "gww1": "planar drum 1", "gww2": "planar drum 2"}.get(i, i)


def fig4(d, out):
    pts = []
    for f in d.fam.values():
        pts.append(dict(s=f["M1"]["steklov"][1], dl=f["M1"]["delta"], a=f["area"] / TWO_PI,
                        g=f["genus"], k=f["kind"]))
    refs = [dict(s=r["steklov"][1], dl=r["delta"], a=r["area"] / TWO_PI, name=ref_name(r),
                 id=str(r["id"])) for r in d.j["references"]
            if r.get("delta") is not None and r.get("steklov")]
    fig = plt.figure(figsize=SIZE)
    title(fig, r"Sunada pairs and reference disks in the space ($\sigma_1$, $\delta$, area)",
          r"Each Sunada pair is one point: $M_1$ and $M_2$ have equal $\sigma_1$, equal "
          r"$\delta$ and "
          r"equal area. All surfaces have boundary length $2\pi$.")
    draw4(fig, pts, refs, d.j["hemisphere_limit"], d.j["adversary"])
    footer(fig, r"$\delta=\min\,d_M/d_{S^1}$ is computed as an upper bound, so "
           r"Area$/(2\pi\delta^2)$ is a lower estimate; for the minimized metrics it still rises "
           r"with refinement. $\sigma_1$: first nonzero Steklov eigenvalue. The covers have cone "
           "points. Solid curve: results/isospectral_manifolds.md, section 6.")
    save(fig, out / "04_zoll_hemisphere_isospectral_moduli.png")


def limit_panel(ax, lim, adv, dash):
    """Area / (2 pi delta^2) for longer and longer hemisphere-like ends, and optimized metrics."""
    for g in sorted({r["genus"] for r in lim}):
        rs = sorted((r for r in lim if r["genus"] == g), key=lambda r: r["cylinder_height"])
        ax.plot([r["cylinder_height"] for r in rs], [r["ratio_M1"] for r in rs], "-^", lw=1.8,
                ms=7.5, color=GENUS_C[g], mec="white", mew=1.0)
    best = {}
    for r in adv:
        k, e = (r["genus"], r["cylinder_height"]), max(r["evaluation"],
                                                        key=lambda e: e["steiner_m"])
        v = (-e["steiner_m"], e["ratio_M1"])            # finest distances first, then smallest
        best[k] = min(best.get(k, v), v)
    for (g, h), (_, ratio) in best.items():
        ax.plot(h + 0.09 * (g - 2), ratio, "D", ms=6, color=GENUS_C[g], mec="white",
                mew=0.8, zorder=4)
    ax.axhline(1, **dash)
    ax.grid()
    ax.tick_params(length=0)
    ax.set_ylim(0.9, None)
    ax.set_xlabel("length $T$ of the hemisphere-like end", labelpad=2)
    ax.set_ylabel(r"Area$\,/\,(2\pi\delta^2)$")
    ax.set_title("Longer ends approach 1 from above")
    ax.legend(handles=[Line2D([], [], marker="^", lw=1.8, ms=7, color=C1, label="round metric"),
                       Line2D([], [], marker="D", ls="", ms=6, color=C1,
                              label="after minimizing the area")], loc="upper right")
    hs = " and ".join(f"{h:g}" for h in sorted({h for _, h in best}))
    ax.text(0.97, 0.80, f"diamonds: $T$ = {hs},\nspread sideways for legibility", fontsize=9,
            color=INK2, ha="right", va="top", transform=ax.transAxes)


def draw4(fig, pts, refs, lim, adv):
    def scatter(box, fx, fy, xl, yl, ttl):
        ax = fig.add_axes(box)
        for p in pts:
            ax.plot(fx(p), fy(p), KIND_M[p["k"]], ms=8.5, color=GENUS_C[p["g"]], mec="white",
                    mew=1.0, zorder=3)
        for r in refs:
            hemi = r["id"].startswith("hemi")
            ax.plot(fx(r), fy(r), "*" if hemi else "P", ms=15 if hemi else 9, color=C2,
                    mec="white", mew=1.0, zorder=4)
        ax.grid()
        ax.tick_params(length=0)
        ax.set_xlabel(xl, labelpad=2)
        ax.set_ylabel(yl)
        ax.set_title(ttl)
        return ax

    dash, solid = dict(color=INK2, lw=1.3, ls=(0, (6, 4))), dict(color=INK2, lw=1.3)
    smax = 1.12 * max(p["s"] for p in pts + refs)

    ax = scatter([0.05, 0.555, 0.28, 0.305], lambda p: p["dl"], lambda p: p["a"], r"$\delta$",
                 r"Area$\,/\,2\pi$", "Area against shortcut factor")
    t = np.linspace(0, 1.08, 200)
    ax.plot(t, t ** 2, **dash)
    ax.set(xlim=(0, 1.08), ylim=(0, None))
    for q, off, ha in (("hemi", (-16, -46), "center"), ("flat", (-9, 5), "right"),
                       ("gww1", (9, 6), "left")):
        for p in (p for p in refs if p["id"].startswith(q)):
            ax.annotate("planar drums 1, 2" if q == "gww1" else p["name"], (p["dl"], p["a"]),
                        xytext=off, textcoords="offset points", ha=ha, fontsize=9, color=INK2,
                        arrowprops=dict(arrowstyle="-", color=AXIS, shrinkB=6)
                        if q == "hemi" else None)

    ax = scatter([0.05, 0.10, 0.28, 0.345], lambda p: p["s"], lambda p: p["a"] / p["dl"] ** 2,
                 r"$\sigma_1$", r"Area$\,/\,(2\pi\delta^2)$", "Normalized area against "
                 r"$\sigma_1$ (log scale)")
    ax.axhline(1, **dash)
    t = np.linspace(1e-3, smax, 200)
    ax.plot(t, np.pi ** 2 * t / 12, **solid)
    ax.set_yscale("log")
    ax.set(xlim=(0, smax), ylim=(0.3, None))

    limit_panel(fig.add_axes([0.375, 0.10, 0.25, 0.345]), lim, adv, dash)

    kinds = [k for k in KIND_M if any(p["k"] == k for p in pts)]
    lg = fig.add_axes([0.375, 0.555, 0.25, 0.305])
    lg.axis("off")
    lg.set_title("Key")
    h = [Line2D([], [], marker=KIND_M[k], ls="", ms=8, color="#257de0",
                label=f"Sunada pairs, {KIND_LABEL[k]}") for k in kinds]
    h += [Line2D([], [], marker="*", ls="", ms=13, color=C2, label="round hemisphere"),
          Line2D([], [], marker="P", ls="", ms=8, color=C2,
                 label="Zoll hemispheres, flat disk, planar drums"),
          Line2D([], [], label=r"conjectural bound: Area $\geq 2\pi\delta^2$", **dash),
          Line2D([], [], label=r"bound proved on paper: Area $\geq (\pi^3/6)\,\sigma_1\delta^2$",
                 **solid)]
    lg.add_artist(lg.legend(handles=h, loc="upper left", bbox_to_anchor=(-0.03, 1.0),
                            fontsize=10.5, labelspacing=0.65))
    lg.legend(handles=[Line2D([], [], marker="o", ls="", ms=8, color=c, label=str(g))
                       for g, c in enumerate(GENUS_C)], loc="lower left", ncol=5,
              bbox_to_anchor=(-0.03, -0.04), title="genus of the pair", alignment="left",
              title_fontsize=10, fontsize=10, handletextpad=0.1, columnspacing=1.2)

    ax = fig.add_axes([0.77, 0.10, 0.21, 0.76])
    rows = sorted([(p["a"] / p["dl"] ** 2, f"genus {p['g']}, {KIND_LABEL[p['k']]}", p)
                   for p in pts] + [(r["a"] / r["dl"] ** 2, r["name"], r) for r in refs],
                  key=lambda r: -r[0])
    for y, (v, _, p) in enumerate(rows):
        ref = "name" in p
        mk = ("*" if p["id"].startswith("hemi") else "P") if ref else KIND_M[p["k"]]
        ax.plot(v, y, mk, ms=12 if mk == "*" else 7.5, color=C2 if ref else GENUS_C[p["g"]],
                mec="white", mew=0.8, zorder=3)
        ax.annotate(f"{v:.3f}" if v < 100 else f"{v:.0f}", (v, y), xytext=(8, 0),
                    textcoords="offset points", va="center", fontsize=9, color=INK2,
                    bbox=dict(boxstyle="square,pad=0.1", fc="white", ec="none"))
    ax.axvline(1, **dash)
    ax.set_xscale("log")
    ax.set_xlim(0.8, 6 * max(r[0] for r in rows))
    ax.set_ylim(-0.7, len(rows) - 0.3)
    ax.set_yticks(range(len(rows)), [r[1] for r in rows], fontsize=9.5)
    ax.grid(axis="y")
    ax.tick_params(length=0, which="both")
    ax.spines["left"].set_visible(False)
    ax.set_xlabel(r"Area$\,/\,(2\pi\delta^2)$, log scale")
    ax.set_title("Every surface; the conjecture says at least 1")


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--json", default=ROOT / "results/isospectral_manifolds.json")
    ap.add_argument("--npz", default=ROOT / "results/isospectral_data.npz")
    ap.add_argument("--out", type=Path, default=ROOT / "visualizations/isospectral")
    ap.add_argument("--only", type=int, nargs="*", default=[1, 2, 3, 4])
    ap.add_argument("--draft", action="store_true", help="1920 x 1080 layout test")
    a = ap.parse_args()
    global DRAFT
    DRAFT = a.draft
    a.out.mkdir(parents=True, exist_ok=True)
    d = Data(a.json, a.npz)
    for i, f in enumerate((fig1, fig2, fig3, fig4), 1):
        if i in a.only:
            f(d, a.out)


if __name__ == "__main__":
    main()
