#!/usr/bin/env python3
"""Figure 2: rim distances of the pyramid against the circle, for all pairs."""
from __future__ import annotations

import numpy as np
from matplotlib.colors import LinearSegmentedColormap

from cap import PI, arc, norm, rim
from style import (BLUE, INK, INK2, ORANGE, RAMP, footer, heading, plain, plt, save)

TICKS = [0, PI / 2, PI, 3 * PI / 2, 2 * PI]
NAMES = ["0", "π/2", "π", "3π/2", "2π"]


def main():
    fig = plt.figure(figsize=(15, 8.4))
    heading(fig, "The rim is not a circle of length 2π in the sense of distances",
            "Left: distance kept, for every pair of rim points. Right: distances from one point, "
            "the middle of a side, to all others.", top=0.955)
    n = 1500
    s = (np.arange(n) + 0.5) / n * 2 * PI
    d = np.empty((n, n))
    for i in range(0, n, 100):                       # blocks, to keep memory small
        d[i:i + 100] = norm(rim(s[i:i + 100])[:, None] - rim(s)[None])
    a = arc(s[:, None], s[None])
    ratio = np.where(a > 0, d / np.where(a > 0, a, 1), 1)
    assert ratio.min() > 0.5 - 1e-9 and ratio.max() < 1 + 1e-9
    ax = fig.add_axes([0.075, 0.15, 0.345, 0.345 * 15 / 8.4])
    cmap = LinearSegmentedColormap.from_list("b", RAMP[1:][::-1])
    im = ax.imshow(ratio, origin="lower", extent=[0, 2 * PI] * 2, cmap=cmap, vmin=0.5, vmax=1)
    for k in (PI, -PI):
        x = np.array([max(0, -k), min(2 * PI, 2 * PI - k)])
        ax.plot(x, x + k, color="white", lw=1.4, ls=(0, (5, 4)))
    ax.text(1.05, 1.05 + PI + 0.27, "opposite points", color="white", fontsize=12.5, rotation=45,
            ha="center", va="center", rotation_mode="anchor")
    ax.set_xticks(TICKS, NAMES)
    ax.set_yticks(TICKS, NAMES)
    ax.set_xlabel("position s on the rim", fontsize=12.5)
    ax.set_ylabel("position t on the rim", fontsize=12.5)
    for sp in ax.spines.values():
        sp.set_visible(False)
    cax = fig.add_axes([0.432, 0.15, 0.009, 0.345 * 15 / 8.4])
    cb = fig.colorbar(im, cax=cax)
    cb.outline.set_visible(False)
    cb.set_ticks([0.5, 0.75, 1], labels=["half", "75%", "all"])

    ax = fig.add_axes([0.56, 0.15, 0.39, 0.345 * 15 / 8.4])
    s0 = PI / 4
    x = np.linspace(0, 2 * PI, 2001)
    y1, y2 = arc(x, 0), norm(rim(x + s0) - rim(s0))
    ax.fill_between(x, y2, y1, color=ORANGE, alpha=0.13, lw=0)
    ax.plot(x, y1, color=ORANGE, lw=2.4)
    ax.plot(x, y2, color=BLUE, lw=2.4)
    ax.text(PI, PI + 0.08, "circle of length 2π", ha="center", fontsize=13)
    ax.text(PI, PI / 2 - 0.12, "pyramid,\ndistance in ℓ∞³", ha="center", va="top", fontsize=13)
    ax.annotate("", (PI, PI - 0.04), (PI, PI / 2 + 0.04),
                arrowprops=dict(arrowstyle="<->", color=INK, lw=1.2))
    ax.text(PI + 0.12, 0.64 * PI, "π/2\nmissing", fontsize=13, fontweight="semibold", va="center")
    plain(ax)
    ax.set_xticks(TICKS, NAMES)
    ax.set_yticks([0, PI / 2, PI], ["0", "π/2", "π"])
    ax.set_xlim(0, 2 * PI)
    ax.set_ylim(0, PI + 0.35)
    ax.set_xlabel("distance travelled along the rim", fontsize=12.5)
    fig.text(0.56, 0.15 + 0.345 * 15 / 8.4 + 0.018, "Distance from the starting point",
             fontsize=12.5, color=INK2)
    footer(fig, "All opposite pairs keep exactly half of their distance. Only two points on a "
           "common side keep all of it.", y=0.03)
    save(fig, "02_distances")


if __name__ == "__main__":
    main()
