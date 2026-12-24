#!/usr/bin/env python3
"""Figure 3: where n anchors see the hemisphere as cheaper than it is."""
from __future__ import annotations

import json
import math

import numpy as np
from matplotlib.colors import LinearSegmentedColormap

from style import INK, INK2, RES, footer, heading, plt, save

CMAP = LinearSegmentedColormap.from_list(
    "slack", ["#3b0f70", "#7b1fa2", "#d81b7a", "#f4511e", "#ff9f1c", "#ffd23f", "#fff3c4"])


def loss(n, W):
    """1 - J on the hemisphere seen from above, in the equal-area projection."""
    g = (np.arange(W) + 0.5) / W * 2 - 1
    x, y = np.meshgrid(g, -g)
    r = np.hypot(x, y)
    col = 2 * np.arcsin(np.clip(r / math.sqrt(2), 0, 1))
    lat, lon = math.pi / 2 - col, np.arctan2(y, x)
    h = math.pi / n
    u = np.mod(lon, h)
    s = np.sin(np.clip(lat, 0, None))
    a = np.stack([np.sin(u), s * np.cos(u)])
    b = np.stack([np.sin(h - u), s * np.cos(h - u)])
    na, nb_ = np.hypot(*a), np.hypot(*b)
    # gradients of d(., p): (-sin u, -s cos u) and (sin(h-u), -s cos(h-u))
    dot = (-a[0] * b[0] + a[1] * b[1]) / (na * nb_)
    sin = s * math.sin(h) / (na * nb_)
    J = np.where(dot < 0, sin, 1.0)
    out = 1 - J
    out[r > 1] = np.nan
    return out


def main():
    H = {r["n"]: r["hemisphere_john_area"] for r in json.loads((RES / "hemisphere.json")
                                                               .read_text())}
    ns = [3, 6, 12]
    fig = plt.figure(figsize=(15, 8.2))
    heading(fig, "The hemisphere looks cheaper than 2π to every finite set of anchors",
            "The hemisphere from above (equal-area map) with n antipodal anchor pairs. Colour is the "
            "share of area that John’s ellipse misses.\nIt misses area exactly where two "
            "neighbouring anchor directions are more than 90° apart.", top=0.955, gap=0.058)
    for m, n in enumerate(ns):
        ax = fig.add_axes([0.04 + m * 0.298, 0.215, 0.29, 0.29 * 15 / 8.2])
        W = 2400
        im = ax.imshow(loss(n, W), extent=[-1, 1, -1, 1], cmap=CMAP.reversed(), vmin=0, vmax=1,
                       interpolation="lanczos")
        t = np.linspace(0, 2 * math.pi, 600)
        ax.plot(np.cos(t), np.sin(t), color=INK, lw=1.2)
        for i in range(2 * n):
            a = i * math.pi / n
            ax.plot(math.cos(a), math.sin(a), "o", ms=9, mfc="white", mec=INK, mew=1.6, zorder=5,
                    clip_on=False)
        ax.set_xlim(-1.06, 1.06)
        ax.set_ylim(-1.06, 1.06)
        ax.axis("off")
        cx = 0.04 + m * 0.298 + 0.145
        fig.text(cx, 0.165, f"n = {n}", fontsize=16, fontweight="semibold", ha="center")
        fig.text(cx, 0.125, f"John area {H[n]:.4f} = {100 * H[n] / (2 * math.pi):.1f}% of 2π",
                 fontsize=12.5, color=INK2, ha="center")
    cax = fig.add_axes([0.968, 0.30, 0.009, 0.36])
    cb = fig.colorbar(im, cax=cax)
    cb.outline.set_visible(False)
    cb.set_ticks([0, .5, 1])
    cb.set_ticklabels(["0", "50%", "100%"])
    cax.yaxis.set_ticks_position("left")
    footer(fig, "John area of the hemisphere = 2π (1 − π(4 − π)/(8n) + smaller terms), about "
           "2π (1 − 0.337/n). So “John area below 2π” proves nothing at finite n: the hemisphere "
           "passes that test.", x=0.05, y=0.045)
    save(fig, "03_hemisphere_lenses")


if __name__ == "__main__":
    main()
