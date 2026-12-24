#!/usr/bin/env python3
"""Figure 1: flat slices of the cross-polytope, scaled to a rim of length 2 pi."""
from __future__ import annotations

import json
from math import pi

import numpy as np

from core import RES, regular_slice, self_perimeter, unit_ball
from style import (AXIS, BLUE, GRID, INK, INK2, MAGENTA, cyclic, footer, heading, plt, save)


def glass(ax, n):
    """The slice as a window: one pane per face of the cross-polytope, tinted by radius."""
    A = regular_slice(n)
    p = unit_ball(A)
    p = p / np.linalg.norm(p, axis=1).max()
    rings = np.linspace(1, 0, 7)
    for k in range(len(p)):
        a, b = p[k], p[(k + 1) % len(p)]
        c = cyclic((k + .5) / len(p))
        for r in range(6):
            q = np.array([a * rings[r], b * rings[r], b * rings[r + 1], a * rings[r + 1]])
            t = 0.62 * (r / 5) ** 1.3
            ax.fill(*q.T, color=c * (1 - t) + t, lw=0.7, ec="white", joinstyle="round")
    ax.set_xlim(-1.08, 1.08)
    ax.set_ylim(-1.08, 1.08)
    ax.set_aspect("equal")
    ax.axis("off")
    return float(self_perimeter(A))


def main():
    data = {r["n"]: r for r in json.loads((RES / "slices.json").read_text())}
    fig = plt.figure(figsize=(15, 12.6))
    heading(fig, "Flat slices are cheap because they are full of shortcuts",
            "Slices of the cross-polytope by the plane tilted equally to all n axes, scaled to a rim "
            "of length 2π. Each pane lies in one face.\nTheir area is near π, but opposite rim points "
            "are at most 2.09 apart. A filling needs 3.14.", top=0.970, gap=0.037)
    for i, n in enumerate((2, 3, 4, 5, 6, 8, 12, 24)):
        x, y = 0.045 + 0.235 * (i % 4), 0.625 - 0.285 * (i // 4)
        ax = fig.add_axes([x, y, 0.205, 0.244])
        glass(ax, n)
        d = data[n]
        fig.text(x + 0.1025, y - 0.004, f"n = {n}", fontsize=14.5, fontweight="semibold", ha="center",
                 va="top")
        fig.text(x + 0.1025, y - 0.024, f"area {d['bh_area']:.3f}, opposite points "
                 f"{d['antipodal_distance']:.3f}", fontsize=11, color=INK2, ha="center", va="top")
    ax = fig.add_axes([0.085, 0.085, 0.86, 0.165])
    ns = [d for d in data.values() if d["n"] <= 32]
    x = np.arange(len(ns))
    v = [d["antipodal_distance"] for d in ns]
    ax.axhline(pi, color=MAGENTA, lw=2)
    ax.text(len(ns) - 0.55, pi + 0.05, "needed: π", color=INK, ha="right", va="bottom", fontsize=12)
    ax.vlines(x, v, pi, color=MAGENTA, lw=5, alpha=0.20)
    ax.scatter(x, v, s=75, color=BLUE, zorder=3)
    ax.text(x[1], v[1] - 0.17, "best: 2π/3", ha="center", va="top", fontsize=11.5, color=INK)
    ax.text(x[0], v[0] - 0.17, "worst: π/2", ha="center", va="top", fontsize=11.5, color=INK)
    ax.set_xticks(x, [d["n"] for d in ns])
    ax.set_xlabel("n")
    ax.set_ylim(1.15, 3.62)
    ax.set_xlim(-0.5, len(ns) - 0.5)
    ax.set_yticks([1.5, 2, 2.5, 3])
    ax.grid(axis="y", color=GRID, lw=0.8)
    ax.set_axisbelow(True)
    for s in ("top", "right", "left"):
        ax.spines[s].set_visible(False)
    ax.spines["bottom"].set_color(AXIS)
    fig.text(0.05, 0.262, "Distance between opposite rim points", fontsize=12.5, color=INK)
    footer(fig, "Busemann–Hausdorff area, 4π³ / L² for a unit ball with rim length L. Every normed "
           "plane has 6 ≤ L ≤ 8 (Gołąb), so no flat disc does better than n = 3.", y=0.02)
    save(fig, "01_flat_slices")


if __name__ == "__main__":
    main()
