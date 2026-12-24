#!/usr/bin/env python3
"""Figures for GromovFillingArea/CategoricalFilling.lean (written to visualizations/categorical).

Everything plotted is computed here from closed formulas on the round unit hemisphere, or is the
constant of a kernel-checked theorem. Grids are small; memory stays well under 1 GB.
"""
import os

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch

OUT = os.path.join(os.path.dirname(__file__), "..", "visualizations", "categorical")
BG, PANEL, INK, MUTED = "#10101a", "#191927", "#f4f4f8", "#a9a9bd"
BLUE, ORANGE, AQUA, YELLOW = "#3987e5", "#d95926", "#199e70", "#c98500"
PINK, VIOLET, RED = "#d55181", "#9085e9", "#e66767"

plt.rcParams.update({
    "figure.facecolor": BG, "savefig.facecolor": BG, "axes.facecolor": PANEL,
    "text.color": INK, "axes.labelcolor": INK, "axes.edgecolor": "#3a3a52",
    "xtick.color": MUTED, "ytick.color": MUTED, "font.size": 11,
    "axes.titlesize": 12, "axes.titleweight": "bold", "font.family": "DejaVu Sans",
})


def save(fig, name):
    fig.savefig(os.path.join(OUT, name), dpi=170, bbox_inches="tight")
    plt.close(fig)


def title(fig, main, sub, y=1.0):
    fig.text(0.5, y + 0.05, main, ha="center", fontsize=18, fontweight="bold")
    fig.text(0.5, y + 0.005, sub, ha="center", fontsize=11, color=MUTED)


def sphere(lat, lon):
    return np.stack([np.cos(lat) * np.cos(lon), np.cos(lat) * np.sin(lon), np.sin(lat)], -1)


def profile(pts, theta):
    """Yoneda embedding: distance from each point to each boundary point e^{i theta}."""
    b = np.stack([np.cos(theta), np.sin(theta), np.zeros_like(theta)], -1)
    return np.arccos(np.clip(pts @ b.T, -1, 1))


def dark3d(ax):
    ax.set_facecolor(BG)
    ax.set_axis_off()


# 1. The diagram -----------------------------------------------------------------------------
def diagram():
    fig, ax = plt.subplots(figsize=(13, 7.4))
    ax.set_xlim(0, 13)
    ax.set_ylim(0, 7.4)
    ax.axis("off")
    ax.set_facecolor(BG)

    def box(x, y, w, h, color, head, body):
        ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.08,rounding_size=0.2",
                                    fc=color + "33", ec=color, lw=2.5))
        ax.text(x + w / 2, y + h - 0.32, head, ha="center", fontsize=14, fontweight="bold")
        ax.text(x + w / 2, y + (h - 0.55) / 2, body, ha="center", va="center", fontsize=10.5,
                color=INK, linespacing=1.6)

    def arrow(a, b, color, label, dx=0.0, dy=0.0, rad=0.0):
        ax.add_patch(FancyArrowPatch(a, b, arrowstyle="-|>", mutation_scale=22, lw=2.8,
                                     color=color, connectionstyle=f"arc3,rad={rad}"))
        ax.text((a[0] + b[0]) / 2 + dx, (a[1] + b[1]) / 2 + dy, label, ha="center",
                fontsize=10.5, color=INK, fontweight="bold")

    box(0.2, 4.6, 3.8, 2.2, BLUE, "Fill", "compact metric fillings M\nmorphisms: 1-Lipschitz,\n"
        "identity on the circle")
    box(8.9, 4.6, 3.8, 2.2, PINK, "Fill (Yoneda-reduced)", "y(M) ⊂ C(S¹)\n"
        "points = boundary\ndistance profiles")
    box(0.2, 0.6, 3.8, 2.2, AQUA, "([0,∞], ≥)", "area = μH²\nantitone along\n"
        "surjective morphisms")
    box(8.9, 0.6, 3.8, 2.2, YELLOW, "Conjecture", "8 ≤ μH²(M) for all M\n  ⇔\n"
        "8 ≤ μH²(y(M)) for all M")
    box(4.75, 2.55, 3.4, 1.7, VIOLET, "Kan extensions", "lan ⊣ restrict ⊣ ran\n"
        "(McShane, Whitney)")
    arrow((4.15, 6.0), (8.75, 6.0), ORANGE, "unit  y : M → y(M)   (surjective)", dy=0.18)
    arrow((8.75, 5.2), (4.15, 5.2), MUTED, "inclusion;   y(y(M)) ≅ y(M)", dy=-0.38)
    arrow((2.1, 4.45), (2.1, 2.95), AQUA, "area", dx=0.45)
    arrow((10.8, 4.45), (10.8, 2.95), YELLOW, "reduction", dx=0.8)
    ax.text(6.45, 1.7, "area y(M) ≤ area M", ha="center", fontsize=13, fontweight="bold",
            color=AQUA)
    title(fig, "The category of fillings",
          "Kernel-checked. Applies to all compact metric fillings (wider than surfaces); "
          "no new numerical bound.", 0.93)
    save(fig, "01_category.png")


# 2. Yoneda embedding of the hemisphere -------------------------------------------------------
def embedding():
    fig = plt.figure(figsize=(14, 6.4))
    ax = fig.add_subplot(1, 2, 1, projection="3d")
    lat, lon = np.meshgrid(np.linspace(0, np.pi / 2, 60), np.linspace(0, 2 * np.pi, 160))
    p = sphere(lat, lon)
    hue = plt.cm.hsv(lon / (2 * np.pi))
    hue[..., :3] = hue[..., :3] * (1 - 0.75 * (lat / (np.pi / 2))[..., None]) \
        + 0.75 * (lat / (np.pi / 2))[..., None]
    ax.plot_surface(p[..., 0], p[..., 1], p[..., 2], facecolors=hue, rstride=1, cstride=1,
                    linewidth=0, antialiased=False, shade=False)
    ax.set_box_aspect((1, 1, 0.5))
    ax.view_init(32, -60)
    dark3d(ax)
    ax.set_title("points of the hemisphere (hue = longitude)")

    ax2 = fig.add_subplot(1, 2, 2)
    theta = np.linspace(0, 2 * np.pi, 400)
    for la, alpha in [(0.0, 1.0), (0.75, 0.9), (np.pi / 2, 1.0)]:
        lons = np.linspace(0, 2 * np.pi, 12, endpoint=False) if la < 1.5 else [0.0]
        prof = profile(sphere(np.full(len(lons), la), np.array(lons)), theta)
        for row, lo in zip(prof, lons):
            c = "white" if la > 1.5 else plt.cm.hsv(lo / (2 * np.pi))
            ax2.plot(theta, row, color=c, alpha=alpha, lw=2 if la != 0.75 else 1.4,
                     ls="-" if la != 0.75 else "--")
    ax2.set_xticks([0, np.pi, 2 * np.pi], ["0", "π", "2π"])
    ax2.set_yticks([0, np.pi / 2, np.pi], ["0", "π/2", "π"])
    ax2.set_xlabel("boundary point θ")
    ax2.set_ylabel("d(x, θ)")
    ax2.set_title("their images y(x) = d(x, ·)")
    ax2.text(np.pi, np.pi / 2 + 0.08, "north pole: constant π/2", ha="center", fontsize=10,
             bbox={"fc": BG, "ec": "white", "boxstyle": "round"}, zorder=5)
    ax2.text(0.02, -0.17, "solid: boundary points · dashed: latitude 0.75",
             transform=ax2.transAxes, color=MUTED, fontsize=10)
    title(fig, "The Yoneda embedding of the hemisphere",
          "Each point becomes a 1-Lipschitz function on the circle.", 0.96)
    save(fig, "02_yoneda_embedding.png")


# 3. How much of the metric N anchors see ----------------------------------------------------
def defect():
    r, a = np.meshgrid(np.linspace(0, 1, 160), np.linspace(0, 2 * np.pi, 361))
    lat = (1 - r) * np.pi / 2
    pts = sphere(lat, a).reshape(-1, 3)
    x = sphere(np.array(0.55), np.array(0.7))
    true = np.arccos(np.clip(pts @ x, -1, 1))
    ns = [3, 5, 11, 49]
    errs = []
    for n in ns:
        th = 2 * np.pi * np.arange(n) / n
        seen = np.max(np.abs(profile(pts, th) - profile(x[None], th)), axis=1)
        errs.append((true - seen).reshape(r.shape))
    vmax = max(e.max() for e in errs)
    fig, axs = plt.subplots(1, 4, figsize=(16, 4.6), subplot_kw={"projection": "polar"})
    for ax, n, e in zip(axs, ns, errs):
        im = ax.pcolormesh(a, r, e, cmap="magma", vmin=0, vmax=vmax, shading="auto")
        ax.plot(0.7, 1 - 0.55 / (np.pi / 2), "o", ms=10, mfc=AQUA, mec="white", mew=2)
        th = 2 * np.pi * np.arange(n) / n
        ax.plot(th, np.ones(n), "o", ms=7 if n < 10 else 3, color="white", clip_on=False)
        ax.set_xticks([])
        ax.set_yticks([])
        ax.set_title(f"N = {n}   max defect {e.max():.3f}", pad=14)
    cb = fig.colorbar(im, ax=axs, shrink=0.8, pad=0.02)
    cb.set_label("d(x,y) − maxₐ |d(x,a) − d(y,a)|")
    title(fig, "Yoneda defect: what N boundary anchors fail to see",
          "Top view of the hemisphere; x is the green dot, anchors are white. "
          "Odd N: antipodal anchors add nothing.", 0.93)
    save(fig, "03_yoneda_defect.png")


# 4. Two-anchor shadows ----------------------------------------------------------------------
def shadows():
    gaps = [np.pi / 6, np.pi / 3, np.pi / 2, 5 * np.pi / 6]
    names = ["π/6", "π/3", "π/2", "5π/6"]
    cols = [BLUE, AQUA, ORANGE, PINK]
    fig, axs = plt.subplots(1, 4, figsize=(16, 4.6))
    lons = np.linspace(0, 2 * np.pi, 721)
    lats = np.linspace(0, np.pi / 2, 200)
    for ax, g, nm, c in zip(axs, gaps, names, cols):
        th = np.array([0.0, g])
        for i, la in enumerate(np.linspace(0, np.pi / 2, 16)):
            d = profile(sphere(np.full_like(lons, la), lons), th)
            ax.plot(d[:, 0], d[:, 1], color=plt.cm.plasma(0.15 + 0.8 * i / 15), lw=1)
        for lo in np.linspace(0, 2 * np.pi, 24, endpoint=False):
            d = profile(sphere(lats, np.full_like(lats, lo)), th)
            ax.plot(d[:, 0], d[:, 1], color="white", lw=0.5, alpha=0.3)
        corners = np.array([[0, g], [g, 0], [np.pi, np.pi - g], [np.pi - g, np.pi], [0, g]])
        ax.plot(corners[:, 0], corners[:, 1], color=c, lw=3)
        ax.set_title(f"gap φ = {nm}\narea 2φ(π−φ) = {2 * g * (np.pi - g):.3f}")
        ax.set_aspect("equal")
        ax.set_xticks([0, np.pi], ["0", "π"])
        ax.set_yticks([0, np.pi], ["0", "π"])
        ax.set_xlabel("d(x, a)")
    axs[0].set_ylabel("d(x, b)")
    title(fig, "Shadows of the hemisphere on two anchors",
          "Projections y(M) → ℝ² (sup norm). Averaging these rectangle areas gives "
          "the N-anchor bound.", 1.0)
    save(fig, "04_anchor_shadows.png")


# 5. Kan extensions --------------------------------------------------------------------------
def kan():
    th = np.linspace(0, 2 * np.pi, 241)
    circ = np.stack([np.cos(th), np.sin(th)], -1)
    f = 0.55 * np.sin(2 * th) + 0.2 * np.cos(3 * th)
    r, a = np.meshgrid(np.linspace(0, 1, 60), th)
    X, Y = r * np.cos(a), r * np.sin(a)
    P = np.stack([X, Y], -1).reshape(-1, 2)
    D = np.linalg.norm(P[:, None, :] - circ[None], axis=2)
    lip = np.max(np.abs(f[:, None] - f[None])
                 / (np.linalg.norm(circ[:, None] - circ[None], axis=2) + np.eye(len(th))))
    lan = np.max(f - lip * D, axis=1).reshape(X.shape)
    ran = np.min(f + lip * D, axis=1).reshape(X.shape)
    fig = plt.figure(figsize=(15, 5.4))
    data = [(lan, "cool", "lan f  (smallest)"), ((lan + ran) / 2, "viridis",
            "g = (lan f + ran f)/2"), (ran, "autumn", "ran f  (largest)")]
    for k, (Z, cm, nm) in enumerate(data):
        ax = fig.add_subplot(1, 3, k + 1, projection="3d")
        ax.plot_surface(X, Y, Z, cmap=cm, rstride=2, cstride=2, linewidth=0, antialiased=True)
        ax.plot(circ[:, 0], circ[:, 1], f, color="white", lw=3, zorder=10)
        ax.set_zlim(lan.min(), ran.max())
        ax.view_init(24, -55)
        dark3d(ax)
        ax.set_title(nm)
    title(fig, "Kan extensions: every Lipschitz filling of the boundary data is sandwiched",
          f"lan f ≤ g ≤ ran f, all with Lipschitz constant {lip:.2f} and equal to f on the "
          "white rim.", 0.95)
    save(fig, "05_kan_extensions.png")


# 6. Where the bounds stand ------------------------------------------------------------------
def ladder():
    rows = [("diamond bound\nevery filling", np.pi ** 2 / 2, BLUE),
            ("3 anchors, 16π²/27\nLipschitz param.", 16 * np.pi ** 2 / 27, AQUA),
            ("N anchors, 2π²/3\nLipschitz param.", 2 * np.pi ** 2 / 3, YELLOW),
            ("CLZ route, 56ζ(3)/π²\nextra hypotheses", 56 * 1.2020569031595942 / np.pi ** 2,
             ORANGE),
            ("Pu–Crofton\nconformal hemisphere only", 8.0, PINK)]
    fig, (ax, ax2) = plt.subplots(1, 2, figsize=(15, 5), gridspec_kw={"width_ratios": [1.3, 1]})
    for i, (nm, v, c) in enumerate(rows):
        ax.barh(i, v, color=c, height=0.62)
        ax.text(v + 0.1, i, f"{v:.3f}  ({v / 8:.0%})", va="center", fontweight="bold")
    ax.set_yticks(range(len(rows)), [r[0] for r in rows], fontsize=10)
    ax.invert_yaxis()
    ax.set_xlim(0, 10)
    ax.axvline(8, color="white", ls="--", lw=1.5)
    ax.set_title("proven lower bounds on μH² (conjecture: 8)")
    n = np.arange(3, 62, 2)
    ax2.plot(n, 2 * np.pi ** 2 / 3 * (1 - 1 / n ** 2), "o-", color=YELLOW, lw=2, ms=5)
    ax2.axhline(2 * np.pi ** 2 / 3, color=MUTED, ls=":")
    ax2.axhline(8, color="white", ls="--", lw=1.5)
    ax2.text(61, 8.08, "conjecture: 8", ha="right")
    ax2.text(61, 6.75, "limit 2π²/3", ha="right", color=MUTED)
    ax2.set_ylim(4.5, 8.5)
    ax2.set_xlabel("number of anchors N")
    ax2.set_title("N-anchor bound (2π²/3)(1 − 1/N²)")
    title(fig, "The gap that remains",
          "The categorical reduction changes none of these numbers. "
          "Genus ≥ 2 is still open.", 0.98)
    fig.tight_layout()
    save(fig, "06_bounds.png")


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    for fn in (diagram, embedding, defect, shadows, kan, ladder):
        fn()
        print("ok", fn.__name__)
