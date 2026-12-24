#!/usr/bin/env python3
"""Figure 2: John's ellipse and the smallest enclosing disc, side by side."""
from __future__ import annotations

import math

import numpy as np

from john_core import densities, john_density, polygon_area
from style import INK, INK2, PAIR, contact_colour, footer, heading, plt, save

T = [math.radians(a) for a in (0, 60, 120)]
CASES = [
    ("Parallelogram", "2 contacts", np.array([[1, 0], [.45, .95]])),
    ("Third pair stays away", "2 contacts, obtuse triangle",
     np.array([[0, 1], [.62, .70], [1, 0]])),
    ("Third pair touches", "3 contacts, unequal weights",
     np.array([[1, .05], [.12, 1.0], [-.95, .55]])),
    ("Regular hexagon", "3 contacts, weights 2/3", np.array([[math.cos(t), math.sin(t)]
                                                             for t in T])),
]


def triangle(x, y, z):
    """Vertices with side lengths x = |PQ|, y = |QR|, z = |RP|, or None."""
    P, Q = np.zeros(2), np.array([x, 0.0])
    u = (z * z + x * x - y * y) / (2 * x)
    h2 = z * z - u * u
    return None if h2 < 0 else np.array([P, Q, [u, math.sqrt(h2)]])


def main():
    fig = plt.figure(figsize=(15, 9.6))
    heading(fig, "John’s ellipse is hidden in one triangle",
            "Top: the unit ball B = {|⟨aᵢ, v⟩| ≤ 1} with its largest inscribed ellipse. Bottom: the "
            "triangle whose sides are the shadow areas |aᵢ ∧ aⱼ|.\nThe area of the ellipse is π / D, "
            "where D is the diameter of the smallest disc around that triangle.", top=0.962, gap=0.05)
    w = 0.215
    for m, (name, sub, A) in enumerate(CASES):
        x0 = 0.045 + m * 0.237
        J, i, j, k, c = john_density(A)
        idx = [i, j] + ([k] if k >= 0 else [])
        full = np.zeros(3)
        full[idx] = c[:len(idx)]
        col = contact_colour(full[None])[0] if len(A) == 3 else PAIR[0]
        G = sum(c[q] * np.outer(A[t], A[t]) for q, t in enumerate(idx))
        L = np.linalg.cholesky(np.linalg.inv(G))
        t = np.linspace(0, 2 * math.pi, 400)
        ell = L @ np.stack([np.cos(t), np.sin(t)])
        ax = fig.add_axes([x0, 0.42, w, w * 15 / 9.6])
        W = polygon_area(A)[2]
        ax.fill(*W.T, color=col, alpha=0.16, lw=0)
        ax.plot(*np.vstack([W, W[:1]]).T, color=col, lw=2.4)
        ax.fill(*ell, color=col, alpha=0.85, lw=0)
        for q, s in enumerate(idx):                           # contacts of norm 1 on both
            u = np.linalg.solve(G, A[s])
            for e in (1, -1):
                ax.plot(*(e * u), "o", ms=9, mfc="white", mec=INK, mew=1.5, zorder=5)
            r = u / np.linalg.norm(u)
            o = u + r * 0.17
            ax.text(*(o - 2 * r * 0.36), f"{c[q]:.2f}", fontsize=11,
                    ha="center", va="center", color="white", fontweight="semibold")
        R = 1.62
        ax.set_xlim(-R, R)
        ax.set_ylim(-R, R)
        ax.axis("off")
        fig.text(x0 + w / 2, 0.807, name, fontsize=14, fontweight="semibold", ha="center")
        fig.text(x0 + w / 2, 0.781, sub, fontsize=11.5, color=INK2, ha="center")
        # triangle
        ax = fig.add_axes([x0, 0.115, w, 0.30])
        x = [abs(A[p][0] * A[q][1] - A[p][1] * A[q][0]) for p, q in
             (((0, 1), (1, 2), (2, 0)) if len(A) == 3 else ((0, 1),))]
        names = ["a₁∧a₂", "a₂∧a₃", "a₃∧a₁"]
        if len(x) == 3:
            V = triangle(*x)
        else:
            V = np.array([[0, 0], [x[0], 0]])
        if len(idx) == 3:
            M = np.array([V[1] - V[0], V[2] - V[0]])
            ctr = V[0] + np.linalg.solve(2 * M, (M ** 2).sum(1))
        else:
            q = int(np.argmax(x))
            ctr = (V[q] + V[(q + 1) % len(V)]) / 2
        V = V - ctr
        ax.add_patch(plt.Circle((0, 0), J / 2, fc=col, alpha=0.16, lw=0))
        ax.add_patch(plt.Circle((0, 0), J / 2, fc="none", ec=col, lw=2.4))
        if len(V) == 3:
            ax.fill(*V.T, color=col, alpha=0.85, lw=0)
            for e in range(3):
                mid = (V[e] + V[(e + 1) % 3]) / 2
                cen = V.mean(0)
                n = mid - cen
                d = V[(e + 1) % 3] - V[e]
                nn = np.array([d[1], -d[0]]) / np.linalg.norm(d)
                nn *= np.sign(nn @ n) or 1
                ax.text(*(mid - nn * 0.075 - 0.10 * (mid - cen)), f"{x[e]:.2f}", fontsize=10.5,
                        color="white", fontweight="semibold", ha="center", va="center")
        else:
            ax.plot(*V.T, color=col, lw=5)
            ax.text(0, 0.08, f"{x[0]:.2f}", fontsize=11, color=INK, ha="center")
        ax.plot(*V.T, "o", ms=7, mfc="white", mec=INK, mew=1.4, zorder=5)
        ax.set_xlim(-.85, .85)
        ax.set_ylim(-.85 * 0.30 * 9.6 / (w * 15), .85 * 0.30 * 9.6 / (w * 15))
        ax.set_ylim(-.76, .76)
        ax.set_aspect("equal")
        ax.axis("off")
        fig.text(x0 + w / 2, 0.088, f"D = {J:.3f}", fontsize=15, fontweight="semibold",
                 ha="center")
    footer(fig, "Numbers inside the ellipses are John’s weights, always of total 2. If the triangle "
           "is not acute, its longest side is the diameter and the third pair has weight 0.\n"
           "Checked against a numerical ellipse solver on 400 random maps with 2 to 8 rows.",
           x=0.05, y=0.022)
    save(fig, "02_ellipse_and_triangle")


if __name__ == "__main__":
    main()
