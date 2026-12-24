#!/usr/bin/env python3
"""Figure 6: smoothing the norm, and the obstruction for every finite-dimensional norm."""
from __future__ import annotations

import numpy as np

from cap import CORNERS, PI, arc, norm, rim
from style import BLUE, INK, INK2, ORANGE, footer, heading, plain, plt, save


def main():
    fig = plt.figure(figsize=(15, 8.6))
    heading(fig, "Neither a smoother norm nor another curve repairs the rim",
            "Left: the same rim measured in ℓp³. Right: the reason why no curve in any normed "
            "space of finite dimension has the distances of the circle.", top=0.955)
    ax = fig.add_axes([0.07, 0.15, 0.40, 0.62])
    p = np.geomspace(1, 64, 200)
    mid = [norm(rim(PI / 4) - rim(5 * PI / 4), q) for q in p]
    cor = [norm(CORNERS[0] - CORNERS[2], q) for q in p]
    for q in (1, 2, 8, 64):                          # the sides are parallel to the axes
        assert abs(sum(norm(CORNERS[k] - CORNERS[k - 1], q) for k in range(4)) - 2 * PI) < 1e-12
    ax.axhline(PI, color=INK2, lw=1.4, ls=(0, (5, 4)))
    ax.text(64, PI + 0.06, "needed: π", ha="right", fontsize=13, color=INK2)
    ax.plot(p, cor, color=ORANGE, lw=2.6)
    ax.plot(p, mid, color=BLUE, lw=2.6)
    ax.text(3.1, 2.13, "opposite corners", fontsize=13)
    ax.text(3.1, PI / 2 - 0.17, "opposite middles of sides: π/2 for every p", fontsize=13)
    ax.set_xscale("log")
    ax.set_xticks([1, 2, 4, 8, 16, 32, 64], ["1", "2", "4", "8", "16", "32", "64"])
    ax.minorticks_off()
    ax.set_yticks([0, PI / 2, PI], ["0", "π/2", "π"])
    ax.set_xlim(1, 64)
    ax.set_ylim(0, 3.5)
    plain(ax)
    ax.set_xlabel("exponent p of the norm", fontsize=12.5)
    fig.text(0.07, 0.79, "Distance between opposite rim points", fontsize=14,
             fontweight="semibold")

    s = np.linspace(0, 2 * PI, 2001)
    pts = [PI / 8, 3 * PI / 8, 5 * PI / 8, 7 * PI / 8]
    fig.text(0.55, 0.79, "Distance to t on the circle, for four points t", fontsize=14,
             fontweight="semibold")
    for i, t in enumerate(pts):
        ax = fig.add_axes([0.62, 0.645 - 0.155 * i, 0.33, 0.115])
        y = arc(s, t)
        ax.fill_between(s, 0, y, color=BLUE, alpha=0.10, lw=0)
        ax.plot(s, y, color=BLUE, lw=2.2)
        ax.plot([t, t + PI], [0, PI], "o", ms=9, color=ORANGE, mec="white", mew=1.5, zorder=5,
                clip_on=False)
        for k in ("top", "right", "left"):
            ax.spines[k].set_visible(False)
        ax.set_xlim(0, 2 * PI)
        ax.set_ylim(0, PI * 1.12)
        ax.set_yticks([])
        lab = f"t = {2 * i + 1}π/8" if i else "t = π/8"
        ax.text(-0.18, PI * 0.5, lab, ha="right", va="center", fontsize=13)
        if i < 3:
            ax.set_xticks([])
        else:
            ax.set_xticks([0, PI / 2, PI, 3 * PI / 2, 2 * PI], ["0", "π/2", "π", "3π/2", "2π"])
            ax.set_xlabel("position on the circle", fontsize=12.5)
    footer(fig, "In a normed space, the linear function that realises the distance π from t to its "
           "opposite point must give the whole curve on the right for that t. Each curve has its "
           "kinks (orange) in its own place,\nso no curve is a combination of others. There are "
           "infinitely many t, and a space of finite dimension has only finitely many independent "
           "linear functions. Lean: not_isometry_circle.", y=0.025)
    save(fig, "06_repairs")


if __name__ == "__main__":
    main()
