#!/usr/bin/env python3
"""Figure 0: the lune domes, tiled by their tangent slices of the cross-polytope."""
from __future__ import annotations

import json
from math import pi

import numpy as np

from core import RES, bh_density, dome_rows, ht_density, unit_ball
from style import (HEAT, INK, INK2, RMAX, camera, cyclic, footer, heading, plt, ratio_colour,
                   render, save)

CAM = camera(-62, 34)


def sphere(th, ps):
    return np.stack([np.sin(th) * np.cos(ps), np.sin(th) * np.sin(ps), np.cos(th)], -1)


def grid_mesh(a, b):
    i = np.arange(a * (b + 1)).reshape(a, b + 1)
    q = np.stack([i[:-1, :-1], i[1:, :-1], i[1:, 1:], i[:-1, 1:]], -1).reshape(-1, 4)
    return np.concatenate([q[:, [0, 1, 2]], q[:, [0, 2, 3]]])


def base(n, box, px):
    a, b = 180, 720
    th = np.linspace(1e-4, pi / 2 - 1e-4, a)
    ps = np.linspace(0, 2 * pi, b + 1) + 1e-5
    TH, PS = np.meshgrid(th, ps, indexing="ij")
    A = dome_rows(n, TH, PS)
    r = bh_density(A) / ht_density(A)
    V = sphere(TH, PS).reshape(-1, 3)
    return render(V, grid_mesh(a, b), ratio_colour(r).reshape(-1, 3), CAM, box, px, normals=V)


def scales(ax, n, size, rows=7):
    """Unit balls of the l1 norm in tangent planes, drawn at size * step, split into the
    triangles that lie in single faces of the cross-polytope.  Very long ones are left out."""
    step = pi / 2 / rows
    for r in range(rows):
        th = 0 if r == 0 else step * r
        c = 1 if r == 0 else int(round(2 * pi * np.sin(th) / step / 1.02))
        for j in range(c):
            ps = 2 * pi * (j + .5 * (r % 2)) / c + 1e-3
            p = sphere(th, ps)
            if p @ CAM[2] < 0.10:
                continue
            A = dome_rows(n, np.array(max(th, 1e-6)), np.array(ps))
            e1 = np.array([np.cos(th) * np.cos(ps), np.cos(th) * np.sin(ps), -np.sin(th)])
            e2 = np.array([-np.sin(ps), np.cos(ps), 0])
            b = unit_ball(A) * size * step
            if np.linalg.norm(b, axis=1).max() > 0.74 * step:
                continue
            q = 1.004 * p + b[:, :1] * e1 + b[:, 1:] * e2
            q = q / np.linalg.norm(q, axis=1, keepdims=True) * 1.004
            s, o = q @ CAM[:2].T, 1.004 * p @ CAM[:2].T
            ax.fill(*s.T, color="white", lw=0, zorder=3)
            m = o + 0.93 * (s - o)
            for k in range(len(m)):
                u = m[[k, (k + 1) % len(m)]]
                if np.linalg.norm(u[0] - u[1]) < 1e-9:
                    continue
                d = np.arctan2(*(b[k] + b[(k + 1) % len(b)])[::-1]) + ps
                ax.fill(*np.vstack([o, u]).T, color=cyclic(d / (2 * pi)), lw=0, zorder=4,
                        antialiased=True)


def main():
    data = {r["n"]: r for r in json.loads((RES / "domes.json").read_text())}
    fig = plt.figure(figsize=(15, 13.2))
    heading(fig, "Bending the cross-polytope slice into a dome gives the hemisphere back",
            "Four domes in ℓ₁ⁿ. Each scale is the tangent plane’s unit ball: a slice of the "
            "cross-polytope, cut where it crosses from face to face.\nMore coordinates make the "
            "scales rounder. The area does not fall towards π. It climbs to 2π = 6.283.",
            top=0.972, gap=0.036)
    box = (-1.06, 1.06, -0.63, 1.0)
    for i, n in enumerate((2, 3, 6, 24)):
        ax = fig.add_axes([0.02 + 0.49 * (i % 2), 0.505 - 0.40 * (i // 2), 0.47, 0.375])
        ax.imshow(base(n, box, 1500), extent=box, interpolation="lanczos", zorder=1)
        scales(ax, n, {2: 0.27, 3: 0.35}.get(n, 0.40))
        ax.set_xlim(box[:2])
        ax.set_ylim(box[2:])
        ax.set_aspect("equal")
        ax.axis("off")
        d = data[n]
        ax.text(-1.05, 0.97, f"n = {n}", fontsize=19, fontweight="semibold", color=INK, va="top")
        ax.text(-1.05, 0.845, f"area {d['bh']:.3f}", fontsize=14, color=INK, va="top")
        ax.text(-1.05, 0.755, f"{d['bh'] / 2 / pi:.1%} of 2π", fontsize=12, color=INK2, va="top")
    cx = fig.add_axes([0.05, 0.072, 0.26, 0.013])
    cx.imshow(np.linspace(0, 1, 400)[None], aspect="auto", cmap=HEAT, extent=[1, RMAX, 0, 1])
    cx.set_yticks([])
    cx.set_xticks([1, pi ** 2 / 9, RMAX], ["1\nellipse", "1.097\nregular hexagon",
                                         "1.234\nparallelogram"])
    for s in cx.spines.values():
        s.set_visible(False)
    fig.text(0.05, 0.091, "Colour of the dome: Busemann–Hausdorff over Holmes–Thompson density",
             fontsize=11, color=INK)
    footer(fig, "Busemann–Hausdorff area, by quadrature. Scales keep one size within a dome;\nvery long "
           "ones near the rim are left out. Their hues mark directions.", x=0.54, y=0.045)
    save(fig, "00_domes")


if __name__ == "__main__":
    main()
