#!/usr/bin/env python3
"""Figure 5: area of the pyramid at every size, against the distance it can keep."""
from __future__ import annotations

import numpy as np

from cap import PI, bh_area, ht_area
from style import BLUE, INK, INK2, ORANGE, footer, heading, plain, plt, save


def main():
    fig = plt.figure(figsize=(15, 8.4))
    heading(fig, "A pyramid large enough to have no shortcuts is no cheaper than the hemisphere",
            "Area of the pyramid at every size. A filling of the circle of length 2π needs "
            "opposite rim points at least π apart.", top=0.955)
    ax = fig.add_axes([0.075, 0.14, 0.87, 0.67])
    d = np.linspace(0, 3.9, 400)
    ax.axvspan(0, PI, color="#f4f4f4", lw=0)
    ax.axhline(2 * PI, color=INK2, lw=1.4, ls=(0, (5, 4)))
    ax.text(0.05, 2 * PI + 0.14, "hemisphere, 2π ≈ 6.283", fontsize=13, color=INK2)
    ax.plot(d, bh_area(d), color=BLUE, lw=2.6)
    ax.plot(d, ht_area(d), color=ORANGE, lw=2.6)
    ax.text(2.28, 4.45, "Busemann–Hausdorff area", ha="right", fontsize=13)
    ax.text(2.28, 2.75, "Holmes–Thompson area", fontsize=13)
    ring = dict(ms=12, mec="white", mew=2, zorder=6)
    ax.plot(PI / 2, bh_area(PI / 2), "o", color=BLUE, **ring)
    ax.annotate("the proposed pyramid\nπ³/16 ≈ 1.938", (PI / 2, bh_area(PI / 2)), (0.72, 3.0),
                fontsize=13, ha="center", arrowprops=dict(arrowstyle="-", color=INK2, lw=1,
                                                          shrinkB=8))
    ax.plot(PI, PI ** 3 / 8, "X", ms=13, color=INK, mec="white", mew=1.5, zorder=6)
    ax.text(PI + 0.07, PI ** 3 / 8, "what the proposal claims:\nπ apart, area π³/8 ≈ 3.876",
            fontsize=13, va="center")
    ax.plot(PI, bh_area(PI), "o", color=BLUE, **ring)
    ax.text(PI - 0.08, bh_area(PI) + 0.12, "twice the size: π³/4 ≈ 7.752", fontsize=13, ha="right")
    ax.plot(PI, ht_area(PI), "o", color=ORANGE, **ring)
    ax.text(PI + 0.07, ht_area(PI) - 0.2, "twice the size: exactly 2π", fontsize=13, va="top")
    ax.text(PI / 2, 10.12, "shortcuts: not a filling", ha="center", fontsize=13.5,
            fontweight="semibold", color=INK2)
    ax.text((PI + 3.9) / 2, 10.12, "no shortcuts", ha="center", fontsize=13.5,
            fontweight="semibold", color=INK2)
    plain(ax)
    ax.set_xlim(0, 3.9)
    ax.set_ylim(0, 10)
    ax.set_xticks([0, PI / 4, PI / 2, 3 * PI / 4, PI], ["0", "π/4", "π/2", "3π/4", "π"])
    ax.set_xlabel("distance between opposite rim points", fontsize=12.5)
    ax.set_ylabel("area", fontsize=12.5)
    footer(fig, "At twice the size the rim has length 4π, and distances on it are at least those of "
           "the circle. Lean: eight_lt_of_no_shortcut, where μH² > 8 is area > 2π for the "
           "Busemann–Hausdorff measure.", y=0.03)
    save(fig, "05_rescale")


if __name__ == "__main__":
    main()
