#!/usr/bin/env python3
"""Figure 2: area against n, with the floor for every genus and the two proposed targets."""
from __future__ import annotations

import json
from math import pi

import numpy as np

from core import RES
from style import (AQUA, AXIS, BLUE, GRID, INK, INK2, MAGENTA, ORANGE, VIOLET, footer, heading, plt,
                   save)


def main():
    dom = json.loads((RES / "domes.json").read_text())
    mini = json.loads((RES / "minimise.json").read_text())
    n = np.array([d["n"] for d in dom], float)
    fig = plt.figure(figsize=(14, 9.6))
    heading(fig, "More coordinates cost more area, not less",
            "Area of surfaces in ℓ₁ⁿ whose rim is the cube curve, the circle’s copy with 2n corners. "
            "The proposed values π³/8 and π\nare the two areas of the flat square, n = 2. From there "
            "both areas climb to 2π.", top=0.962, gap=0.05)
    ax = fig.add_axes([0.07, 0.115, 0.70, 0.69])
    t = np.geomspace(2, 64, 400)
    fl = 2 * pi * (1 - 1 / t)
    ax.fill_between(t, 2.55, fl, color=BLUE, alpha=0.10, lw=0)
    ax.axhline(2 * pi, color=INK, lw=1.6)
    ax.plot(t, pi ** 3 / 4 * (1 - 1 / t), color=ORANGE, lw=2)
    ax.scatter(n, [d["square_hemisphere_bh"] for d in dom], s=48, color=ORANGE, zorder=4,
               ec="white", lw=1.2)
    ax.plot(n, [d["bh"] for d in dom], color=MAGENTA, lw=2.4)
    ax.scatter(n, [d["bh"] for d in dom], s=70, color=MAGENTA, zorder=5, ec="white", lw=1.2)
    ax.plot(t, fl, color=BLUE, lw=2.4)
    ax.scatter(n, [d["ht"] for d in dom], s=48, color=BLUE, zorder=5, ec="white", lw=1.2)
    for v, s in ((pi ** 3 / 8, "π³/8 = 3.876"), (pi, "π = 3.142")):
        ax.plot([2, 64], [v, v], color=VIOLET, lw=1.4, zorder=1)
        ax.text(64, v + 0.05, f"proposed: {s}", ha="right", va="bottom", fontsize=12, color=INK)
    ax.text(9.5, 4.62, "No surface of any genus here", fontsize=13.5, color=INK, ha="center",
            fontweight="semibold")
    ax.text(9.5, 4.40, "Holmes–Thompson area is at least 2π(1 − 1/n)", fontsize=12, color=INK2,
            ha="center")
    ax.set_xscale("log")
    ax.set_xticks([2, 3, 4, 6, 8, 12, 16, 24, 32, 64], [2, 3, 4, 6, 8, 12, 16, 24, 32, 64])
    ax.minorticks_off()
    ax.set_xlim(1.85, 66)
    ax.set_ylim(2.55, 8.05)
    ax.set_xlabel("Number of coordinates n (log scale)")
    ax.grid(axis="y", color=GRID, lw=0.8)
    ax.set_axisbelow(True)
    for s in ("top", "right", "left"):
        ax.spines[s].set_visible(False)
    ax.spines["bottom"].set_color(AXIS)
    fig.text(0.07, 0.822, "Area", fontsize=12.5, color=INK2)
    X = 1.025
    tr = ax.get_yaxis_transform()
    for y, c, a, b in (
            (7.63, ORANGE, "n(n − 1)/2 flat squares", "Busemann–Hausdorff,\ntends to π³/4 = 7.752"),
            (6.70, INK, "Round hemisphere, 2π", None),
            (6.30, MAGENTA, "Lune dome", "Busemann–Hausdorff"),
            (5.72, BLUE, "Lune dome = floor", "Holmes–Thompson, 2π(1 − 1/n),\nleast in every genus")):
        ax.plot([X - .004, X + .018], [y, y], color=c, lw=4, transform=tr, clip_on=False)
        ax.text(X + 0.03, y, a, transform=tr, va="center", fontsize=12.5, color=INK)
        if b:
            ax.text(X + 0.03, y - 0.13, b, transform=tr, va="top", fontsize=11, color=INK2,
                    linespacing=1.35)
    best = {}
    for r in mini:
        best[r["n"]] = min(best.get(r["n"], 9), r["bh"], r["dome_bh"])
    ax.scatter(list(best), list(best.values()), s=34, marker="D", color=AQUA, zorder=6, ec="white",
               lw=0.9)
    ax.scatter([X + .007], [4.80], s=40, marker="D", color=AQUA, transform=tr, clip_on=False)
    ax.text(X + 0.03, 4.80, "Best of 7 descents per n", transform=tr, va="center", fontsize=12.5)
    ax.text(X + 0.03, 4.67, "Busemann–Hausdorff, at most\n0.45% below the dome", transform=tr,
            va="top", fontsize=11, color=INK2, linespacing=1.35)
    gap = max(1 - best[r["n"]] / r["dome_bh"] for r in mini)
    assert 0.0040 < gap <= 0.0045, gap
    footer(fig, "The rim is not yet isometric at finite n: opposite points are up to π/n too close. "
           "Repairing that by scaling costs a factor of (1 − 1/n)⁻², which puts every value above 2π.",
           x=0.07)
    save(fig, "02_area_climbs")


if __name__ == "__main__":
    main()
