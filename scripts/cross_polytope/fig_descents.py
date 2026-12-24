#!/usr/bin/env python3
"""Figure 5: 56 descents from discs, handles and crosscaps, all stopped by the floor."""
from __future__ import annotations

import json

import numpy as np

from core import RES
from style import (AQUA, AXIS, BLUE, GRID, INK, INK2, MAGENTA, ORANGE, YELLOW, footer, heading, plt,
                   save)

KIND = [("dome", BLUE, "o", "Disc, from the dome or the cone"), ("cone", BLUE, "o", None),
        ("H", ORANGE, "s", "One or two handles"), ("HH", ORANGE, "s", None),
        ("K", MAGENTA, "D", "One Klein handle"),
        ("C", AQUA, "^", "One crosscap"), ("HC", YELLOW, "v", "Handle and crosscap")]


def main():
    data = json.loads((RES / "minimise.json").read_text())
    ns = sorted({r["n"] for r in data})
    fig, (a, b) = plt.subplots(1, 2, figsize=(15, 8.6))
    fig.subplots_adjust(left=0.065, right=0.975, bottom=0.21, top=0.77, wspace=0.17)
    heading(fig, "56 descents, five topologies: none gets below the floor",
            "Each descent starts from a dome, a cone or a shaken surface with handles or crosscaps, and "
            "lowers its Busemann–Hausdorff area\nwith the rim held fixed. Handles and crosscaps shrink away. The floor is "
            "2π(1 − 1/n), proved for every topology.", top=0.955, gap=0.056)
    for r in data:
        k = [q[0] for q in KIND].index(r["start"])
        _, c, m, _ = KIND[k]
        x = ns.index(r["n"]) + (k - 3) * 0.115
        s, e = r["ht_start"] / r["floor"], r["ht"] / r["floor"]
        a.plot([x, x], [s, e], color=c, lw=2.2, alpha=0.35, zorder=2)
        a.scatter(x, s, s=30, marker=m, fc="white", ec=c, lw=1.5, zorder=3)
        a.scatter(x, e, s=42, marker=m, color=c, zorder=4, ec="white", lw=0.8)
        b.scatter(x, max(e - 1, 1e-7), s=62, marker=m, color=c, zorder=4, ec="white", lw=0.9)
    a.axhline(1, color=INK, lw=1.6, zorder=1)
    a.set_yscale("log")
    a.set_yticks([1, 2, 5, 10, 20], ["1", "2", "5", "10", "20"])
    a.set_ylim(0.8, 32)
    a.text(len(ns) - 0.5, 0.965, "floor", ha="right", va="top", fontsize=12)
    b.set_yscale("log")
    b.set_ylim(3e-8, 2e-2)
    b.set_yticks([1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2],
                 ["≤ 0.00001%", "0.0001%", "0.001%", "0.01%", "0.1%", "1%"])
    for ax, t in ((a, "Area over floor: start (open) and end (filled)"),
                  (b, "End points: how far above the floor")):
        ax.set_title(t, loc="left", fontsize=13.5, fontweight="semibold", pad=12, color=INK)
        ax.minorticks_off()
        ax.set_xticks(range(len(ns)), [f"n = {n}" for n in ns])
        ax.set_xlim(-0.5, len(ns) - 0.5)
        ax.grid(axis="y", color=GRID, lw=0.8)
        ax.set_axisbelow(True)
        for s in ("top", "right", "left"):
            ax.spines[s].set_visible(False)
        ax.spines["bottom"].set_color(AXIS)
        for i in range(1, len(ns)):
            ax.axvline(i - .5, color=GRID, lw=0.8, zorder=0)
    h = [plt.Line2D([], [], color=c, marker=m, ls="", ms=8.5, label=t) for _, c, m, t in KIND if t]
    fig.legend(handles=h, loc="lower left", bbox_to_anchor=(0.045, 0.085), ncol=5, frameon=False,
               fontsize=12.5, handletextpad=0.3, columnspacing=2.2)
    low = min(r["ht"] / r["floor"] - 1 for r in data)
    assert low > -1e-9 and len(data) == 56
    footer(fig, "Holmes–Thompson area of the piecewise linear surfaces, exact for the given vertices. "
           "Up to 868 triangles each. The descents are numerical; the floor does not depend on them.",
           y=0.035)
    print("faces", max(r["faces"] for r in data), "largest excess",
          max(r["ht"] / r["floor"] - 1 for r in data))
    save(fig, "05_descents")


if __name__ == "__main__":
    main()
