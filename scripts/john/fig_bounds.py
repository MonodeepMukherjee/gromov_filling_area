#!/usr/bin/env python3
"""Figure 4: two-sided bounds on J_n and the two versions of the counterexample test."""
from __future__ import annotations

import json
import math

import numpy as np

from bounds_table import table
from style import (AQUA, AXIS, BLUE, GRID, INK, INK2, MAGENTA, ORANGE, RES, YELLOW, footer, heading,
                   plt, save)


def main():
    rows, mesh = table()
    n = np.array([r["n"] for r in rows])
    lo, up = np.array([r["lower"] for r in rows]), np.array([r["upper"] for r in rows])
    fig = plt.figure(figsize=(16, 9))
    heading(fig, "John area is squeezed from both sides, and a counterexample must clear a much "
            "lower bar",
            "Jₙ is the least John area of oriented surfaces, of any genus, that fill the rim as seen "
            "by n anchor pairs in ℓ∞ⁿ.\nJₙ tends to the true Riemannian infimum. The conjecture says "
            "that the limit is 2π.", top=0.955, gap=0.055)
    ax = fig.add_axes([0.05, 0.13, 0.545, 0.655])
    x = np.linspace(2, 12.6, 300)
    bar = 2 * math.pi * (1 - 1 / x) ** 2
    ax.fill_between(x, 1.3, bar, color=MAGENTA, alpha=0.13, lw=0)
    ax.plot(x, bar, color=MAGENTA, lw=2.4)
    for v in (2, 3, 4, 5, 6):
        ax.axhline(v, color=GRID, lw=0.8, zorder=0)
    ax.axhline(2 * math.pi, color=INK2, lw=1.5, ls=(0, (4, 3)))
    ax.text(2.0, 2 * math.pi + 0.07, "2π, the wrong test at finite n: the hemisphere is below it",
            fontsize=12, color=INK)
    ax.vlines(n, lo, up, color=INK2, lw=3, zorder=3)
    ax.plot(n, up, "o", ms=10, color=ORANGE, mec="white", mew=1.6, zorder=5)
    ax.plot(n, lo, "o", ms=10, color=BLUE, mec="white", mew=1.6, zorder=4)
    ax.text(6.1, 3.35, "a surface down here\nwould disprove the conjecture", fontsize=13.5,
            color=INK, ha="left", va="center", fontweight="semibold", linespacing=1.4)
    ax.annotate("corrected test\n2π (1 − 1/n)²", (4.0, 2 * math.pi * 0.5625), (2.05, 4.15),
                fontsize=12, color=INK, va="center",
                arrowprops=dict(arrowstyle="-", color=INK2, lw=1))
    ax.set_xlim(1.7, 12.6)
    ax.set_ylim(1.3, 6.75)
    ax.set_xticks(n)
    ax.set_xlabel("anchor pairs n")
    ax.set_ylabel("area")
    for h, (c, t) in enumerate(((ORANGE, "cheapest explicit surface (upper bound)"),
                                (BLUE, "certified calibration (lower bound, every genus)"))):
        ax.plot(6.25, 2.32 - h * .33, "o", ms=10, color=c, mec="white", mew=1.6)
        ax.text(6.5, 2.32 - h * .33, t, fontsize=12, va="center")
    # right: convergence at n = 3 and n = 4
    ax2 = fig.add_axes([0.665, 0.13, 0.31, 0.655])
    out = {}
    for k, (m, cu, cl) in enumerate(((3, ORANGE, BLUE), (4, YELLOW, AQUA))):
        L = sorted((float(eval(a, {}, {})), b) for a, b in mesh[m].items() if a != "1")[::-1]
        U = json.loads((RES / f"disc_n{m}.json").read_text())["levels"]
        xl, xu = np.arange(len(L)), np.arange(len(U))
        yl, yu = [b for _, b in L], [b for _, b in U]
        ax2.fill_between(np.linspace(0, 4.3, 50), np.interp(np.linspace(0, 4.3, 50), xl, yl),
                         np.interp(np.linspace(0, 4.3, 50), xu, yu), color=cu, alpha=0.12, lw=0)
        ax2.plot(xu, yu, "-o", color=cu, ms=9, lw=2, mec="white", mew=1.5)
        ax2.plot(xl, yl, "-o", color=cl, ms=9, lw=2, mec="white", mew=1.5)
        ax2.text(4.42, (yl[-1] + yu[-1]) / 2, f"J{'₃₄'[k]} ≈ {(yl[-1] + yu[-1]) / 2:.2f}",
                 fontsize=14, fontweight="semibold", va="center")
        out[m] = (yl[-1], yu[-1])
    for v in (5.3, 5.4, 5.5, 5.6, 5.7):
        ax2.axhline(v, color=GRID, lw=0.8, zorder=0)
    ax2.set_xlim(-0.25, 5.6)
    ax2.set_ylim(5.25, 5.74)
    ax2.set_xticks(range(5))
    ax2.set_xlabel("refinement step (each one halves the mesh)")
    ax2.set_title("The two sides meet: n = 4 above, n = 3 below", fontsize=13.5, loc="left",
                  fontweight="semibold", pad=10)
    for a in (ax, ax2):
        for s in a.spines.values():
            s.set_visible(False)
    w = [r["window"] for r in rows if r["n"] >= 3]
    footer(fig, f"Windows for n ≥ 3 are {100 * min(w):.2f}% to {100 * max(w):.1f}% wide, so at "
           "these n no handle can save more than that. Upper bounds: descent on triangulated discs "
           "for n ≤ 7, the hemisphere itself for n ≥ 8.", x=0.05, y=0.03)
    save(fig, "04_two_sided_bounds")


if __name__ == "__main__":
    main()
