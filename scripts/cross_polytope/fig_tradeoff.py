#!/usr/bin/env python3
"""Figure 6: every way to save area shortens the rim distances."""
from __future__ import annotations

import json
from math import pi

import numpy as np

from core import RES
from style import (AXIS, BLUE, GRID, INK, INK2, MAGENTA, ORANGE, VIOLET, footer, heading, plt, save)


def main():
    dom = json.loads((RES / "domes.json").read_text())
    sl = json.loads((RES / "slices.json").read_text())
    fig = plt.figure(figsize=(14, 9.8))
    heading(fig, "Cheap or free of shortcuts, never both",
            "Area against the worst shortcut between two rim points, for a rim of length 2π. A filling "
            "must sit on the right edge.\nThe domes in ℓ₁ⁿ reach it only in the limit, at the "
            "hemisphere. Flat slices stay far away.", top=0.962, gap=0.05)
    ax = fig.add_axes([0.07, 0.135, 0.87, 0.675])
    al = np.linspace(1e-3, pi / 2, 300)
    ax.plot(2 * al / (pi * np.sin(al)), 2 * pi / (1 + np.cos(al)), color=ORANGE, lw=2.6, zorder=2)
    ax.plot([d["rim_ratio"] for d in dom] + [1], [d["bh"] for d in dom] + [2 * pi], color=MAGENTA,
            lw=2, zorder=3)
    ax.scatter([d["rim_ratio"] for d in dom], [d["bh"] for d in dom], s=80, color=MAGENTA, zorder=4,
               ec="white", lw=1.2)
    ax.scatter([d["worst_chord_over_arc"] for d in sl], [d["bh_area"] for d in sl], s=80, color=BLUE,
               zorder=4, ec="white", lw=1.2)
    ax.plot([1, 1], [1.6, 1.5 * pi], color=VIOLET, lw=9, alpha=0.30, solid_capstyle="butt")
    ax.annotate("below 3π/2: ruled out for\norientable fillings", (1, 1.5 * pi), (-14, -4),
                textcoords="offset points", ha="right", va="top", fontsize=12.5, linespacing=1.35)
    ax.axvline(1, color=INK, lw=1.6)
    ax.scatter([1], [2 * pi], s=200, color=INK, zorder=6, ec="white", lw=1.5)
    ax.annotate("Round hemisphere, 2π", (1, 2 * pi), (-14, 10), textcoords="offset points", ha="right",
                fontsize=13.5, fontweight="semibold")
    for v, s in ((pi ** 3 / 8, "π³/8"), (pi, "π")):
        ax.scatter([1], [v], s=150, marker="X", color=VIOLET, zorder=6, ec="white", lw=1.2)
        ax.annotate(f"proposed {s}: impossible", (1, v), (-20, 0), textcoords="offset points",
                    ha="right", va="center", fontsize=12.5)
    for d in dom:
        if d["n"] in (2, 3, 4, 6, 8, 12):
            ax.annotate(f"n = {d['n']}", (d["rim_ratio"], d["bh"]), (-9, 9),
                        textcoords="offset points", ha="right", fontsize=11.5, color=INK2)
    for d in sl:
        if d["n"] in (2, 3, 4):
            ax.annotate(f"n = {d['n']}", (d["worst_chord_over_arc"], d["bh_area"]), (10, -10),
                        textcoords="offset points", fontsize=11.5, color=INK2)
    ax.text(0.655, 5.02, "Lune domes in ℓ₁ⁿ", fontsize=13.5, ha="right", fontweight="semibold")
    ax.text(0.725, 3.42, "Round caps: a flat Euclidean\ndisc bent up to the hemisphere", fontsize=13.5,
            fontweight="semibold", linespacing=1.35)
    ax.text(0.632, 2.62, "Flat slices of the cross-polytope", fontsize=13.5, fontweight="semibold")
    ax.set_xlim(0.47, 1.012)
    ax.set_ylim(1.6, 6.75)
    ax.set_xticks([.5, .6, .7, .8, .9, 1], ["0.5", "0.6", "0.7", "0.8", "0.9", "1\nno shortcut"])
    ax.set_xlabel("Worst ratio of distance to rim arc", labelpad=-8)
    ax.grid(color=GRID, lw=0.8)
    ax.set_axisbelow(True)
    for s in ("top", "right", "left"):
        ax.spines[s].set_visible(False)
    ax.spines["bottom"].set_color(AXIS)
    fig.text(0.07, 0.823, "Busemann–Hausdorff area", fontsize=12.5, color=INK2)
    footer(fig, "Distances are measured in ℓ₁ⁿ for slices and domes, and along the surface for round caps.\n"
           "The value 3π/2 is this repository’s Lean bound for oriented piecewise linear fillings, "
           "together with BH ≥ HT.", x=0.07, y=0.022)
    save(fig, "06_tradeoff")


if __name__ == "__main__":
    main()
