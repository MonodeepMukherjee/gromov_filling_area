#!/usr/bin/env python3
"""Figure 7: how round the unit balls must be before Finsler savings survive John's transfer."""
from __future__ import annotations

import json
import math

import numpy as np

from budget import CEILING
from style import (AQUA, AXIS, BLUE, GRID, INK, INK2, MAGENTA, ORANGE, RES, VIOLET, YELLOW, footer,
                   heading, plt, save)


def main():
    d = json.loads((RES / "budget.json").read_text())
    N = np.array([r["N"] for r in d["regular"]])
    y = np.array([r["john_over_ht"] for r in d["regular"]])
    lim = 1 / CEILING
    fig = plt.figure(figsize=(14, 8.6))
    heading(fig, "Hexagons are not round enough: Finsler savings need decagons to survive",
            "Riemannian (John) area divided by Holmes–Thompson area of a face, by number of sides of "
            "its unit ball.\nThe best shape with 2N sides is the regular one. The best known Finsler "
            "saving is 6.6%, for rims that run round several times.", top=0.955, gap=0.056)
    ax = fig.add_axes([0.075, 0.13, 0.885, 0.66])
    ax.axhspan(1, lim, color=AQUA, alpha=0.14, lw=0)
    for v in (1.0, 1.1, 1.2, 1.3, 1.4, 1.5):
        ax.axhline(v, color=GRID if v > 1 else AXIS, lw=0.8, zorder=0)
    ax.axhline(lim, color=INK2, lw=1.5, ls=(0, (4, 3)))
    ax.text(12.4, lim + 0.008, f"saving is lost above 1 / 0.934 = {lim:.3f}", fontsize=12,
            color=INK, ha="right", va="bottom")
    rng = np.random.default_rng(0)
    cols = {2: BLUE, 3: ORANGE, 4: YELLOW, 5: AQUA, 6: MAGENTA, 7: VIOLET, 8: "#008a17"}
    R = np.array(d["random"])
    for k in range(2, 9):
        v = R[R[:, 0] == k, 1]
        ax.plot(k + rng.uniform(-.27, .27, len(v)), v, "o", ms=3.4, color=cols[k], alpha=0.35,
                mew=0, zorder=2)
    ax.plot(N[N <= 12], y[N <= 12], color=INK, lw=2, zorder=3)
    for n, v in zip(N, y):
        if n <= 12:
            ax.plot(n, v, "o", ms=11, color=cols.get(n, "#4a5568"), mec="white", mew=2, zorder=4)
        t = math.pi / 2 - np.arange(2 * n + 1) * math.pi / n + math.pi / (2 * n)
        if n <= 12:                                          # the ball itself, as an icon
            s = 0.17
            q = (1.69 - 0.985) / (12.4 - 1.6) * (0.885 * 14) / (0.66 * 8.6)
            ax.fill(n + s * np.cos(t), 1.645 + s * q * np.sin(t), color=cols.get(
                n, "#4a5568"), alpha=0.9, lw=0, clip_on=False)
    for n, dx, dy in ((2, .34, .0), (3, .16, .012), (4, .12, .014), (5, .02, -.028)):
        v = y[n - 2]
        ax.text(n + dx, v + dy, f"{v:.3f}", fontsize=12.5, fontweight="semibold", color=INK,
                ha="left" if n < 5 else "center", va="center")
    ax.set_xlim(1.6, 12.4)
    ax.set_ylim(0.985, 1.69)
    ax.set_xticks(range(2, 13))
    ax.set_xticklabels([f"{2 * k}" for k in range(2, 13)])
    ax.set_xlabel("sides of the unit ball (icons: the regular ball)", labelpad=8)
    ax.set_ylabel("John area / Holmes–Thompson area")
    for s in ax.spines.values():
        s.set_visible(False)
    footer(fig, "Line and large dots: π / (N sin(π/N)), the exact minimum over all norms with 2N "
           "sides. Small dots: 4000 random norms with up to 16 sides. Shaded: ratios at which a "
           "6.6% saving survives.", x=0.05, y=0.022)
    save(fig, "07_distortion_budget")


if __name__ == "__main__":
    main()
