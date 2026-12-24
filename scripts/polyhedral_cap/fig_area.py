#!/usr/bin/env python3
"""Figure 4: the slice of the unit cube, and the area it gives."""
from __future__ import annotations

import math

import numpy as np

from cap import PI, SLICE, euclid_area, face_area
from style import AQUA, AXIS, BLUE, INK, INK2, ORANGE, camera, footer, heading, plt, save


def main():
    slice_area = euclid_area(*SLICE)
    total = 4 * face_area()
    assert abs(slice_area - 4 * math.sqrt(2)) < 1e-12 and abs(total - PI ** 3 / 16) < 1e-12
    fig = plt.figure(figsize=(15, 8.4))
    heading(fig, "The slice of the unit ball is twice as large, so the area is half of the claim",
            "Left: the unit ball of ℓ∞³ and its slice by the plane y + z = 0 of one face. "
            "Right: Busemann–Hausdorff areas.", top=0.955)
    cam = camera(-50, 20)
    ax = fig.add_axes([0.03, 0.11, 0.48, 0.72])
    c = np.array([[x, y, z] for x in (-1, 1) for y in (-1, 1) for z in (-1, 1)], float)
    far = c[np.argmin(cam(c)[:, 2])]
    for i in range(8):
        for j in range(i):
            if np.abs(c[i] - c[j]).sum() == 2:
                q = cam(c[[i, j]])
                hid = (c[i] == far).all() or (c[j] == far).all()
                ax.plot(q[:, 0], q[:, 1], color=AXIS if hid else INK2, lw=1.4,
                        ls=(0, (4, 4)) if hid else "-", zorder=1 if hid else 4)
    q = cam(SLICE)
    ax.fill(q[:, 0], q[:, 1], color=BLUE, alpha=0.30, lw=0, zorder=2)
    half = np.array([[1, .5, -.5], [-1, .5, -.5], [-1, -.5, .5], [1, -.5, .5]])
    assert abs(euclid_area(*half) - 2 * math.sqrt(2)) < 1e-12
    h = cam(half)
    ax.fill(h[:, 0], h[:, 1], color=ORANGE, alpha=0.55, lw=0, zorder=3)
    ax.plot(*np.vstack([q, q[:1]])[:, :2].T, color=BLUE, lw=3, zorder=5)
    ctr = cam(np.zeros(3))
    ax.text(ctr[0], ctr[1], "area used: 2√2", ha="center", va="center", fontsize=13.5,
            fontweight="semibold", zorder=6)
    m = cam((SLICE[1] + SLICE[2]) / 2)
    ax.annotate("true height 2√2,\nnot √2", (m[0], m[1]), (m[0] - 1.35, m[1] - 0.12),
                fontsize=13.5, ha="center", arrowprops=dict(arrowstyle="-", color=INK, lw=1),
                zorder=7)
    m = cam((SLICE[2] + SLICE[3]) / 2)
    ax.text(m[0] + 0.08, m[1] + 0.12, "width 2", fontsize=13.5, ha="center")
    m = cam(np.array([0.35, 0.76, -0.76]))
    ax.annotate("whole slice: 4√2", (m[0], m[1]), (m[0] + 0.12, m[1] - 1.12), fontsize=13.5,
                ha="center", fontweight="semibold",
                arrowprops=dict(arrowstyle="-", color=INK, lw=1), zorder=7)
    ax.set_aspect("equal")
    ax.set_xlim(-2.35, 1.65)
    ax.set_ylim(-1.95, 1.75)
    ax.axis("off")

    ax = fig.add_axes([0.57, 0.40, 0.38, 0.40])
    rows = [("Pyramid, as claimed", PI ** 3 / 8, "π³/8 ≈ 3.876", ORANGE),
            ("Pyramid, computed", total, "π³/16 ≈ 1.938", BLUE),
            ("Hemisphere", 2 * PI, "2π ≈ 6.283", AQUA)]
    for i, (name, v, lab, col) in enumerate(rows):
        ax.barh(-i, v, 0.4, color=col)
        ax.text(0, -i + 0.29, name, fontsize=13, va="bottom")
        ax.text(v + 0.1, -i, lab, fontsize=13.5, fontweight="semibold", va="center")
    ax.axvline(0, color=INK, lw=0.8)
    ax.set_xlim(0, 8.2)
    ax.set_ylim(-2.4, 0.7)
    ax.axis("off")
    x = [0.57, 0.74, 0.86]
    y = 0.335
    for cx, tx in zip(x[1:], ("claimed", "computed")):
        fig.text(cx, y, tx, fontsize=12.5, color=INK2)
    for i, r in enumerate((("Slice of the unit ball", "2√2", "4√2"),
                           ("One face, Euclidean", "√2π²/16", "√2π²/16"),
                           ("One face", "π³/32", "π³/64"), ("Four faces", "π³/8", "π³/16"))):
        yy = y - 0.045 * (i + 1)
        for cx, tx in zip(x, r):
            fig.text(cx, yy, tx, fontsize=13)
        fig.add_artist(plt.Line2D([0.57, 0.95], [yy + 0.032] * 2, color=AXIS, lw=0.7))
    footer(fig, "Area of a face = π / (area of the slice) × its Euclidean area. A smaller area does "
           "not help the proposal, because the rim fails first.\nEvery filling has area at least "
           "π³/8 in this measure (gromov_universal_pi_sq_div_two_bound), so the computed value alone "
           "shows that the pyramid is not one. Lean: busemann_area_cap.", y=0.03)
    save(fig, "04_area")


if __name__ == "__main__":
    main()
