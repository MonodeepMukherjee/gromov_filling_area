#!/usr/bin/env python3
"""Figure 3: the pyramid is isometric to a flat square; distance circles on both."""
from __future__ import annotations

import numpy as np

from cap import CORNERS, PI, R, lift, norm
from style import AXIS, INK, camera, footer, heading, plt, save
from style import _m

SRC = np.array([0.45, -0.52]) * R                    # any point does; this one is generic


def main():
    fig = plt.figure(figsize=(15, 8.4))
    heading(fig, "Measured in ℓ∞, the pyramid is a flat square",
            "Colour and lines show the distance from the marked point. Dropping the height z "
            "changes no distance, so both pictures are the same metric space.", top=0.955)
    g = np.linspace(-R, R, 801)
    X, Y = np.meshgrid(g, g)
    xy = np.stack([X, Y], -1)
    P = lift(xy)
    d3 = norm(P - lift(SRC))
    d2 = norm(xy - SRC)
    assert np.abs(d3 - d2).max() < 1e-12
    lev = np.arange(1, 9) * PI / 16
    cam = camera(-52, 45)                            # steep enough to see all four faces
    ax = fig.add_axes([0.05, 0.16, 0.48, 0.64])
    u, v = np.meshgrid(np.linspace(0, 1, 401), np.linspace(-1, 1, 401))
    for k in range(4):
        c, s = [(1, 0), (0, 1), (-1, 0), (0, -1)][k]
        assert cam(np.array([c, s, 1.0]))[2] > 0
        Q = lift(R * u[..., None] * np.stack([c - s * v, s + c * v], -1))
        S, D = cam(Q), norm(Q - lift(SRC))
        ax.pcolormesh(S[..., 0], S[..., 1], D, cmap=_m.SEQ, vmin=0, vmax=PI / 2,
                      shading="gouraud", rasterized=True)
        ax.contour(S[..., 0], S[..., 1], D, lev, colors="white", linewidths=1.3)
        e = cam(np.array([CORNERS[k], [0, 0, R]]))
        ax.plot(e[:, 0], e[:, 1], color=INK, lw=0.8, ls=(0, (4, 4)), zorder=5)
    q = cam(CORNERS[[0, 1, 2, 3, 0]])
    ax.plot(q[:, 0], q[:, 1], color=INK, lw=1.4, zorder=5)
    ax.plot(*cam(lift(SRC))[:2], "o", ms=12, mfc="white", mec=INK, mew=2, zorder=6)
    ax.set_aspect("equal")
    ax.margins(0.03)
    ax.axis("off")
    ax2 = fig.add_axes([0.60, 0.17, 0.315, 0.315 * 15 / 8.4])
    im = ax2.imshow(d2, origin="lower", extent=[-R, R, -R, R], cmap=_m.SEQ, vmin=0, vmax=PI / 2)
    ax2.contour(X, Y, d2, lev, colors="white", linewidths=1.3)
    ax2.plot([-R, R], [-R, R], color=INK, lw=0.8, ls=(0, (4, 4)))
    ax2.plot([-R, R], [R, -R], color=INK, lw=0.8, ls=(0, (4, 4)))
    ax2.plot(*SRC, "o", ms=12, mfc="white", mec=INK, mew=2, zorder=6)
    ax2.set_xticks([-R, 0, R], ["−π/4", "0", "π/4"])
    ax2.set_yticks([-R, 0, R], ["−π/4", "0", "π/4"])
    for s in ax2.spines.values():
        s.set_color(AXIS)
    fig.text(0.29, 0.115, "The pyramid", fontsize=15, fontweight="semibold", ha="center")
    fig.text(0.7575, 0.115, "The square below it", fontsize=15, fontweight="semibold", ha="center")
    cax = fig.add_axes([0.935, 0.17, 0.009, 0.315 * 15 / 8.4])
    cb = fig.colorbar(im, cax=cax)
    cb.outline.set_visible(False)
    cb.set_ticks([0, PI / 4, PI / 2], labels=["0", "π/4", "π/2"])
    footer(fig, "On each face z = π/4 − max(|x|, |y|), and this height never changes faster than "
           "the ℓ∞ distance in the plane. Lines are π/16 apart. Dashed: the edges of the pyramid. "
           "Lean: capMap_isometry.", y=0.035)
    save(fig, "03_flat_square")


if __name__ == "__main__":
    main()
