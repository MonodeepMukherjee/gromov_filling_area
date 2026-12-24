#!/usr/bin/env python3
"""Figure 3: the proof.  Two families of walls cross once, so every shadow is covered."""
from __future__ import annotations

from math import pi

import numpy as np

from core import dome
from fig_domes import grid_mesh, sphere
from style import INK, INK2, camera, cyclic, footer, heading, plt, render, save

N = 6
CAM = camera(-90, 40)


NIGHT = np.array([36, 26, 92]) / 255


def wall_colour(i):
    return np.clip(cyclic((i + .1) / N) * 0.85 + 0.17, 0, 1)


def bands(px, only=None):
    """Hemisphere coloured by the walls of the coordinates: the level curves of D_i."""
    a, b = 420, 1440
    TH, PS = np.meshgrid(np.linspace(1e-4, pi / 2, a), np.linspace(0, 2 * pi, b + 1), indexing="ij")
    F = dome(N, TH, PS) / (pi / N)
    col = np.ones(TH.shape + (3,)) * NIGHT
    for i in range(N) if only is None else only:
        f = F[..., i]
        lev = 5
        d = np.abs(f * lev - np.floor(f * lev) - 0.5)
        g = np.hypot(np.gradient(f, TH[:, 0], axis=0),
                     np.gradient(f, PS[0], axis=1) / np.maximum(np.sin(TH), 1e-3)) * lev
        w = np.clip(1.5 - d / np.maximum(g, 1e-9) / 0.0085, 0, 1)
        col = col * (1 - w[..., None]) + wall_colour(i) * w[..., None]
    V = sphere(TH, PS).reshape(-1, 3)
    box = (-1.03, 1.03, -0.70, 1.03)
    return render(V, grid_mesh(a, b), col.reshape(-1, 3), CAM, box, px, normals=V, gloss=0.12), box


def shadow(ax, i, j):
    """Image of the hemisphere's polar grid under (D_i, D_j), with the rim on top."""
    e = pi / N
    ci, cj = wall_colour(i), wall_colour(j)
    g = np.linspace(0, 1, 120)
    X, Y = np.meshgrid(g, g)
    # the two hues mix over the square
    X, Y = 0.18 + 0.82 * X[..., None], 0.18 + 0.82 * Y[..., None]
    img = NIGHT + X * (ci - NIGHT) * 0.75 + Y * (cj - NIGHT) * 0.75
    img = np.clip(img, 0, 1)
    ax.imshow(img, extent=[0, 1, 0, 1], origin="lower", interpolation="bilinear")
    ps = np.linspace(0, 2 * pi, 721)
    for th in np.linspace(0, pi / 2, 9)[1:-1]:
        F = dome(N, np.full(721, th), ps) / e
        ax.plot(F[:, i], F[:, j], color="white", lw=0.9)
    th = np.linspace(0, pi / 2, 200)
    for q in np.arange(24) * 2 * pi / 24 + pi / 24:
        F = dome(N, th, np.full(200, q)) / e
        ax.plot(F[:, i], F[:, j], color="white", lw=0.6)
    ax.plot([0, 1, 1, 0, 0], [0, 0, 1, 1, 0], color=INK, lw=1.6, clip_on=False, zorder=5,
            solid_joinstyle="miter")
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")


def main():
    fig = plt.figure(figsize=(15, 11.6))
    heading(fig, "Why no genus helps: area is a sum of shadows, and every shadow is full",
            "In ℓ₁ⁿ the Holmes–Thompson area is 4/π times the total area of the shadows on the "
            "coordinate planes. The rim runs once round\neach shadow square, so any surface with this "
            "rim covers it. The dome covers each square exactly once.", top=0.965, gap=0.041)
    img, box = bands(1500)
    ax = fig.add_axes([0.02, 0.435, 0.46, 0.385])
    ax.imshow(img, extent=box, interpolation="lanczos")
    ax.set_aspect("equal")
    ax.axis("off")
    img, _ = bands(1500, (0, 2))
    ax = fig.add_axes([0.215, 0.085, 0.31, 0.30])
    ax.imshow(img, extent=box, interpolation="lanczos")
    ax.axis("off")
    fig.text(0.05, 0.853, "Walls: level curves of the six coordinates of the dome (n = 6)",
             fontsize=13, fontweight="semibold", va="top")
    fig.text(0.05, 0.375, "Two families: every\nwall of one crosses\nevery wall of the\nother once",
             fontsize=13, fontweight="semibold", va="top", linespacing=1.4)
    x0, y0, s, gx = 0.545, 0.735, 0.068, 0.0105
    k = 15 / 11.6
    for i in range(N - 1):
        for j in range(i + 1, N):
            a = fig.add_axes([x0 + (j - 1) * (s + gx), y0 - i * (s + gx) * k, s, s * k])
            shadow(a, i, j)
    for j in range(1, N):
        fig.text(x0 + (j - 1) * (s + gx) + s / 2, y0 + s * k + 0.010, f"{j + 1}", ha="center",
                 fontsize=13, color=INK2)
    for i in range(N - 1):
        fig.text(x0 + i * (s + gx) - 0.012, y0 - i * (s + gx) * k + s * k / 2, f"{i + 1}",
                 ha="center", va="center", fontsize=13, color=INK2)
    fig.text(x0, 0.262, "15 shadows of the dome", fontsize=13, fontweight="semibold", va="top")
    fig.text(x0, 0.235, "Each square has side π/6. Black: the rim.\nWhite: circles of latitude and "
             "meridians.", fontsize=12, color=INK2, va="top", linespacing=1.45)
    fig.text(x0, 0.165, "4/π · 15 · (π/6)²  =  2π (1 − 1/6)  =  5.236", fontsize=17, va="top",
             fontweight="semibold")
    footer(fig, "Covering uses degree mod 2, so it needs no orientation: handles and crosscaps are "
           "allowed. Busemann–Hausdorff area is never smaller than Holmes–Thompson area.", y=0.025)
    save(fig, "03_shadows")


if __name__ == "__main__":
    main()
