#!/usr/bin/env python3
"""Figure 6: descents from surfaces with real handles end just above the disc."""
from __future__ import annotations

import json
import math

import numpy as np

from bounds_table import table
from style import (AQUA, BLUE, GRID, INK, INK2, MAGENTA, ORANGE, RES, footer, heading, plt, save)

COL = {1: BLUE, 2: ORANGE, 3: AQUA}


def main():
    lower = {r["n"]: r["lower"] for r in table()[0]}
    fig = plt.figure(figsize=(16, 8.8))
    heading(fig, "Handles never pay: 1, 2 or 3 of them, or a whole Klein quartic",
            "John area above the certified lower bound, during descent. Each line starts at a surface "
            "with real handles and the rim of n anchor pairs.\nAll of them end above the disc of "
            "similar mesh size, by less than 1%.", top=0.955, gap=0.055)
    worst, best, count = 0, 9, 0
    for m, n in enumerate((3, 4, 6)):
        D = json.loads((RES / f"handles_n{n}.json").read_text())
        ax = fig.add_axes([0.055 + m * 0.318, 0.20, 0.285, 0.56])
        disc = next(r for r in D if r["kind"] == "disc")
        for r in D:
            x, y = np.array(r["log"], float).T
            e = 100 * (y / lower[n] - 1)
            x = np.r_[0.75, x]
            e = np.r_[100 * (r["start"] / lower[n] - 1), e]
            if r["kind"] == "tubes":
                ax.plot(x, e, color=COL[r["genus"]], lw=1.5, alpha=0.75, zorder=2)
            elif r["kind"] == "klein":
                ax.plot(x, e, color=MAGENTA, lw=3, zorder=4)
            else:
                ax.plot(x, e, color=INK, lw=3, zorder=5)
            if r["kind"] != "disc":
                q = r["area"] / disc["area"] - 1
                best, count = min(best, q), count + 1
                worst = max(worst, q)
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlim(0.7, 2.2e4)
        ax.set_ylim(0.13, 260)
        for v, t in ((.3, "0.3%"), (1, "1%"), (3, "3%"), (10, "10%"), (30, "30%"), (100, "100%")):
            ax.axhline(v, color=GRID, lw=0.8, zorder=0)
        ax.set_yticks([.3, 1, 3, 10, 30, 100])
        ax.set_yticklabels(["0.3%", "1%", "3%", "10%", "30%", "100%"])
        ax.set_xticks([1, 10, 100, 1000, 10000])
        ax.set_xticklabels(["1", "10", "100", "1,000", "10,000"])
        ax.minorticks_off()
        for s in ax.spines.values():
            s.set_visible(False)
        ax.set_xlabel("evaluations of the area")
        if m == 0:
            ax.set_ylabel("excess over the certified bound")
        ax.set_title(f"n = {n}", fontsize=15, fontweight="semibold", loc="left", pad=8)
    x = 0.055
    for c, t in ((INK, "disc"), (BLUE, "1 handle"), (ORANGE, "2 handles"), (AQUA, "3 handles"),
                 (MAGENTA, "punctured Klein quartic, genus 3 (n = 3, 4)")):
        fig.lines.append(plt.Line2D([x, x + .02], [.105, .105], color=c, lw=3.5,
                                    transform=fig.transFigure))
        fig.text(x + .025, .105, t, fontsize=12.5, va="center")
        x += 0.05 + 0.0068 * len(t)
    print(f"{count} runs, area relative to the disc: {best:+.4%} to {worst:+.4%}")
    footer(fig, f"{count} runs with handles. Final areas relative to the disc control: {best:+.2%} "
           f"to {worst:+.2%}. The step near 2,500 is a mesh refinement. "
           "Descent finds local minima only; the certified bound limits the rest.",
           x=0.055, y=0.03)
    save(fig, "06_handles")


if __name__ == "__main__":
    main()
