#!/usr/bin/env python3
"""Figure 1: the pyramid and the path over its apex."""
from __future__ import annotations

import numpy as np

from cap import APEX, CORNERS, R, rim
from style import BLUE, INK, INK2, ORANGE, RAMP, camera, footer, heading, plt, save


def main():
    cam = camera(-68, 27)
    fig = plt.figure(figsize=(15, 8.6))
    heading(fig, "The path over the apex is half as long as the path along the rim",
            "The proposed pyramid in ℓ∞³. A filling must keep opposite rim points π apart. "
            "Here every such pair is joined by a path of length π/2.", top=0.955)
    ax = fig.add_axes([0.03, 0.10, 0.60, 0.74])
    shade = [RAMP[2], RAMP[3], RAMP[4], RAMP[1]]
    faces = [np.array([CORNERS[k], CORNERS[(k + 1) % 4], APEX]) for k in range(4)]
    order = np.argsort([cam(f)[:, 2].mean() for f in faces])
    for k in order:
        q = cam(faces[k])
        ax.fill(q[:, 0], q[:, 1], color=shade[k], alpha=0.88, lw=0)
    for k in (2, 3):                                 # the other two edges are silhouettes
        q = cam(np.array([CORNERS[k], APEX]))
        ax.plot(q[:, 0], q[:, 1], color="white", lw=1.8)
    # opposite points: midpoints of the left and right sides
    a, b = np.pi / 2 + np.pi / 4, 3 * np.pi / 2 + np.pi / 4
    q = cam(CORNERS[[0, 1]])                         # the side behind the pyramid
    ax.plot(q[:, 0], q[:, 1], color=INK2, lw=1.2, ls=(0, (4, 4)))
    for u in ((np.pi / 2, a), (b - 2 * np.pi, 0)):
        q = cam(rim(np.linspace(*u, 50)))
        ax.plot(q[:, 0], q[:, 1], color=INK, lw=1.6)
    q = cam(rim(np.linspace(a, b, 201)))
    ax.plot(q[:, 0], q[:, 1], color=ORANGE, lw=5, zorder=4)
    A, B = rim(a), rim(b)
    q = cam(np.array([A, APEX, B]))
    ax.plot(q[:, 0], q[:, 1], color=BLUE, lw=5, zorder=5)
    ax.plot(*cam(np.array([A, B]))[:, :2].T, "o", ms=13, mfc="white", mec=INK, mew=2, zorder=6)
    ax.plot(*cam(APEX)[:2], "o", ms=9, color=INK, zorder=6)
    P = cam(APEX)
    ax.text(P[0], P[1] + 0.07, "apex P = (0, 0, π/4)", ha="center", fontsize=13)
    qa, qb = cam(A), cam(B)
    ax.text(qa[0] - 0.07, qa[1] + 0.02, "A = (−π/4, 0, 0)", ha="right", fontsize=13)
    ax.text(qb[0] + 0.07, qb[1] + 0.02, "B = (π/4, 0, 0)", ha="left", fontsize=13)
    ax.set_aspect("equal")
    ax.set_xlim(-1.45, 1.45)
    ax.set_ylim(-0.80, 0.98)
    ax.axis("off")

    ax = fig.add_axes([0.68, 0.24, 0.27, 0.46])
    vals = [("Needed for a filling", np.pi, "π", INK2), ("Along the rim", np.pi, "π", ORANGE),
            ("Over the apex", np.pi / 2, "π/2", BLUE), ("Straight, in ℓ∞³", np.pi / 2, "π/2", BLUE)]
    for i, (name, v, lab, c) in enumerate(vals):
        ax.barh(-i, v, 0.42, color=c)
        ax.text(0, -i + 0.33, name, fontsize=13, va="bottom")
        ax.text(v + 0.07, -i, lab, fontsize=15, fontweight="semibold", va="center")
    ax.axvline(0, color=INK, lw=0.8)
    ax.set_xlim(0, 3.6)
    ax.set_ylim(-3.5, 0.75)
    ax.axis("off")
    fig.text(0.68, 0.745, "Distance from A to B", fontsize=15, fontweight="semibold")
    footer(fig, "The proposal places the whole rim in the ball of radius π/4 about P. That already "
           "forces every two points to be at most π/2 apart.", y=0.045)
    assert abs(np.abs(A - B).max() - 2 * R) < 1e-12
    save(fig, "01_shortcut")


if __name__ == "__main__":
    main()
