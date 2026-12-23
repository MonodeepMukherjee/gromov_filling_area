"""Figure: the bound HT >= 3 pi / 2 in three pictures."""

from __future__ import annotations

import numpy as np
from matplotlib.patches import Polygon

from style import AXIS, BLUE, GRID, INK, INK2, SURFACE, footer, heading, plt, save

TINT = ["#cce3fd", "#9dc8f7"]


def panel(fig, x, w=0.255, y=0.262):
    ax = fig.add_axes([x, y, w, w * 14 / 7.6])
    ax.set_aspect("equal"), ax.axis("off")
    return ax


def caption(fig, x, step, title, text):
    fig.text(x, 0.232, f"{step}  {title}", fontsize=14, fontweight="semibold", va="top")
    fig.text(x, 0.19, text, fontsize=11.5, color=INK2, va="top", linespacing=1.45)


def main():
    fig = plt.figure(figsize=(14, 7.6))
    heading(fig, "Three quarters of Gromov's bound, in every genus, from four distance functions",
            "Let M be any oriented surface with a reversible Finsler metric that fills a circle of "
            "length 2π without shortcuts. Then HT(M) ≥ 3π/2.\nNo assumption on the genus is used.")
    xs = (0.05, 0.372, 0.694)
    # 1: anchors on the circle
    ax = panel(fig, xs[0])
    t = np.linspace(0, 2 * np.pi, 400)
    ax.add_patch(plt.Circle((0, 0), 1, fc="#f7f7f7", ec="none"))
    ax.plot(np.cos(t), np.sin(t), color=INK, lw=1.8)
    for i in range(8):
        a = np.pi * i / 4 + np.pi / 8
        p = np.array([np.cos(a), np.sin(a)])
        ax.plot(*p, "o", ms=12, color=BLUE if i < 4 else SURFACE, mec=SURFACE if i < 4 else BLUE,
                mew=2 if i < 4 else 2.2, zorder=5)
        name = "x" + "₀₁₂₃"[i % 4] + ("" if i < 4 else "′")
        ax.text(*(1.15 * p), name, fontsize=14, ha="center", va="center")
        if i < 4:
            ax.plot([p[0], -p[0]], [p[1], -p[1]], color=AXIS, lw=1, zorder=1)
    ax.text(0, 0.0, "gᵢ = ½ ( d(·, xᵢ) − d(·, xᵢ′) + π )", fontsize=12, ha="center", va="center",
            bbox=dict(boxstyle="round,pad=0.45", fc="#f7f7f7", ec="none"), zorder=6)
    ax.set_xlim(-1.27, 1.27), ax.set_ylim(-1.27, 1.27)
    caption(fig, xs[0], "1", "Four 1-Lipschitz functions",
            "Averaging over an antipodal pair keeps gᵢ 1-Lipschitz\non M, and on the circle gᵢ is "
            "the distance to xᵢ.")
    # 2: the rectangle traced by a pair on the boundary
    ax = panel(fig, xs[1])
    s = np.linspace(0, 2 * np.pi, 1601)
    d = lambda c: np.minimum((s - c) % (2 * np.pi), (c - s) % (2 * np.pi))  # noqa: E731
    X, Y = d(0), d(np.pi / 4)
    ax.fill(X, Y, color=TINT[0], lw=0)
    ax.plot(X, Y, color=BLUE, lw=2.2)
    ax.plot([0, np.pi], [0, 0], color=AXIS, lw=1), ax.plot([0, 0], [0, np.pi], color=AXIS, lw=1)
    for v, name in ((0, "0"), (np.pi, "π")):
        ax.text(v, -0.17, name, fontsize=11.5, color=INK2, ha="center", va="top")
        ax.text(-0.15, v, name, fontsize=11.5, color=INK2, ha="right", va="center")
    ax.text(np.pi / 2, -0.17, "g₀", fontsize=14, ha="center", va="top")
    ax.text(-0.15, np.pi / 2, "g₁", fontsize=14, ha="right", va="center")
    ax.text(np.pi / 2, np.pi / 2, "area 3π²/8", fontsize=14, ha="center", va="center", rotation=45,
            fontweight="semibold")
    ax.set_xlim(-0.42, 3.4), ax.set_ylim(-0.46, 3.36)
    caption(fig, xs[1], "2", "The boundary fixes the flux",
            "By Stokes, ∫ dg₀∧dg₁ over M is the area enclosed by the\nboundary curve, whatever M is. "
            "The pairs 01, 12, 23, 03\ngive 4 · 3π²/8 = 3π²/2.")
    # 3: octagon in the dual ball
    ax = panel(fig, xs[2])
    ball = lambda u: 1.13 / (np.abs(np.cos(u - 0.2))**2.7 + np.abs(np.sin(u - 0.2) * 1.12)**2.7  # noqa: E731
                             + 0.12 * np.cos(u - 0.9)**2)**(1 / 2.7)
    P = np.column_stack([ball(t) * np.cos(t), ball(t) * np.sin(t)])
    ax.add_patch(Polygon(P, fc="#f0f0f0", ec=INK, lw=1.8, zorder=1))
    ang = np.array([0.16, 0.86, 1.62, 2.42])
    r = ball(ang) * np.array([0.985, 0.93, 0.97, 0.94])
    V = np.column_stack([r * np.cos(ang), r * np.sin(ang)])
    O = np.vstack([V, -V])
    for i in range(8):
        a, b = O[i], O[(i + 1) % 8]
        ax.add_patch(Polygon([(0, 0), a, b], fc=TINT[i % 2], ec=SURFACE, lw=2, zorder=2))
    for i in range(8):
        ax.annotate("", O[i], (0, 0), zorder=4, arrowprops=dict(
            arrowstyle="-|>,head_width=0.28,head_length=0.55", color=BLUE if i < 4 else "#84b9f3",
            lw=2, shrinkA=0, shrinkB=0))
    for i, name in enumerate(("dg₀", "dg₁", "dg₂", "dg₃")):
        ax.text(*(V[i] * (1 + 0.25 / np.linalg.norm(V[i]))), name, fontsize=13.5, ha="center",
                va="center", zorder=6, bbox=dict(boxstyle="round,pad=0.12", fc=SURFACE, ec="none",
                                                 alpha=0.9))
    ax.text(1.06, -1.13, "dual unit\nball B°", fontsize=12, color=INK2, ha="center", va="center",
            linespacing=1.3)
    ax.set_xlim(-1.42, 1.42), ax.set_ylim(-1.42, 1.42)
    caption(fig, xs[2], "3", "At each point an octagon fits in B°",
            "The sum of the four determinants is at most the area of\nconv{±dgᵢ}, which is at most "
            "|B°| = π × (HT density).\nIntegrate: 3π²/2 ≤ π · HT(M).")
    footer(fig, "Formal proof: GromovFillingArea/FinslerFourAnchor.lean (step 3) and "
                "FinslerPLFilling.lean (piecewise-linear surfaces). Step 3 is an equality when the "
                "four covectors are in convex position.", y=0.02)
    save(fig, "05_four_anchor_proof")


if __name__ == "__main__":
    main()
