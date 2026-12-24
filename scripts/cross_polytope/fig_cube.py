#!/usr/bin/env python3
"""Figure 4: n = 3, where the surfaces can be seen: four fillings of the cube curve."""
from __future__ import annotations

import json
from math import pi

import numpy as np

from core import RES, bh_density, dome, dome_area, ht_density, rim
from fig_domes import grid_mesh
from style import (HEAT, INK, INK2, RMAX, camera, footer, heading, plt, project, ratio_colour, render,
                   save)

E = pi / 3
CAM = camera(-17, 15)
BOX = (-0.90, 0.90, -0.86, 0.86)
C = np.full(3, E / 2)


def areas(V, T):
    A = np.stack([V[T[:, 1]] - V[T[:, 0]], V[T[:, 2]] - V[T[:, 0]]], -1)
    h = ht_density(A)
    ok = h > 1e-12
    r = np.ones(len(T))
    r[ok] = bh_density(A[ok]) / h[ok]
    return r, (r * h / 2).sum(), (h / 2).sum()


def vertex_mean(V, T, r):
    w = np.linalg.norm(np.cross(V[T[:, 1]] - V[T[:, 0]], V[T[:, 2]] - V[T[:, 0]]), axis=1)
    s, m = np.zeros(len(V)), np.zeros(len(V))
    for k in range(3):
        np.add.at(s, T[:, k], w * r)
        np.add.at(m, T[:, k], w)
    return s / np.maximum(m, 1e-15)


def normals(V, T):
    f = np.cross(V[T[:, 1]] - V[T[:, 0]], V[T[:, 2]] - V[T[:, 0]])
    N = np.zeros_like(V)
    for k in range(3):
        np.add.at(N, T[:, k], f)
    return N


def lattice(V, T, box, px):
    """Lines where a coordinate is a multiple of E/6, one pixel mask for the whole surface."""
    ss = 3
    F, M = render(V - C, T, (V / E) * 6, CAM, box, px, ss=ss, raw=True)
    A = np.zeros(M.shape)
    for k in range(3):
        f = F[..., k]
        d = np.abs(f - np.round(f))
        g = np.hypot(*np.gradient(f))
        inner = (np.round(f) > 0) & (np.round(f) < 6) & (g > 1e-6) & (g < .5)
        A = np.maximum(A, np.where(inner, np.clip(4.2 - d / np.maximum(g, 1e-9), 0, 1), 0))
    A *= M
    H, W = A.shape
    return A.reshape(H // ss, ss, W // ss, ss).mean((1, 3))


def surfaces():
    s = 2 * pi * np.arange(6) / 6
    R = rim(3, s)
    out = []
    # three faces of the cube that meet in the corner (0, E, 0) opposite to (E, 0, E)
    Q = np.array([0.0, E, 0.0])
    V, T = np.vstack([R, Q]), []
    near = [k for k in range(6) if np.abs(R[k] - Q).sum() < 1.5 * E]
    for k in range(6):
        if k not in near:
            a, b = (k - 1) % 6, (k + 1) % 6
            T += [(a, k, b), (a, b, 6)]
    out.append(("Three faces of the cube", V, np.array(T), False))
    V = np.vstack([R, C])
    out.append(("Cone", V, np.array([(k, (k + 1) % 6, 6) for k in range(6)]), False))
    a, b = 160, 720
    TH, PS = np.meshgrid(np.linspace(1e-6, pi / 2, a), np.linspace(0, 2 * pi, b + 1), indexing="ij")
    out.append(("Lune dome", dome(3, TH, PS).reshape(-1, 3), grid_mesh(a, b), True))
    z = np.load(RES / "min_n3.npz")
    out.append(("Least Busemann–Hausdorff area found", z["X"].astype(float), z["T"].astype(int), True))
    return out


def main():
    mini = [r for r in json.loads((RES / "minimise.json").read_text()) if r["n"] == 3]
    exact = {"Lune dome": [float(v) for v in dome_area(3)]}
    fig = plt.figure(figsize=(15, 15.4))
    heading(fig, "Three coordinates: the surfaces, seen in the cube",
            "Four fillings of the same rim, a hexagon of cube edges (black). All of them have the least "
            "possible\nHolmes–Thompson area, 4π/3 = 4.189. "
            "Busemann–Hausdorff area prefers planes tilted equally to all axes.",
            top=0.972, gap=0.031)
    R = rim(3, np.linspace(0, 2 * pi, 7))
    corners = np.array([[i, j, k] for i in (0, E) for j in (0, E) for k in (0, E)])
    for q, (name, V, T, smooth) in enumerate(surfaces()):
        r, bh, ht = areas(V, T)
        bh, ht = exact.get(name, (bh, ht))
        ax = fig.add_axes([0.03 + 0.48 * (q % 2), 0.490 - 0.420 * (q // 2), 0.455, 0.37])
        if smooth:
            col, N = ratio_colour(vertex_mean(V, T, r)), normals(V, T)
        else:
            col, N = np.repeat(ratio_colour(r)[:, None], 3, 1), None
        img = render(V - C, T, col, CAM, BOX, 1300, normals=N, gloss=0.25)
        w = 0.70 * lattice(V, T, BOX, 1300)[..., None]
        img[..., :3] = img[..., :3] * (1 - w) + w
        for a in range(8):
            for b in range(a + 1, 8):
                if np.isclose(np.abs(corners[a] - corners[b]).sum(), E):
                    ax.plot(*project(corners[[a, b]] - C, CAM).T, color="#d3d3d3", lw=1.2, zorder=1)
        ax.imshow(img, extent=BOX, interpolation="lanczos", zorder=2)
        P = R - C
        ax.plot(*project(P, CAM).T, color=INK, lw=3.2, zorder=3, solid_joinstyle="round")
        ax.set_xlim(BOX[:2])
        ax.set_ylim(BOX[2:])
        ax.set_aspect("equal")
        ax.axis("off")
        x = 0.05 + 0.48 * (q % 2)
        y = 0.888 - 0.420 * (q // 2)
        fig.text(x, y, name, fontsize=15, fontweight="semibold", va="top")
        fig.text(x, y - 0.019, f"Busemann–Hausdorff {bh:.3f}, Holmes–Thompson {ht:.3f}", fontsize=12,
                 color=INK2, va="top")
        print(name, round(bh, 5), round(ht, 5))
    assert min(m["bh"] for m in mini) > 4.70
    cx = fig.add_axes([0.05, 0.047, 0.30, 0.010])
    cx.imshow(np.linspace(0, 1, 400)[None], aspect="auto", cmap=HEAT, extent=[1, RMAX, 0, 1])
    cx.set_yticks([])
    cx.set_xticks([1, pi ** 2 / 9, RMAX], ["1\nellipse", "1.097\nregular hexagon",
                                         "1.234\nparallelogram"])
    for s in cx.spines.values():
        s.set_visible(False)
    fig.text(0.05, 0.061, "Busemann–Hausdorff over Holmes–Thompson density of the tangent plane",
             fontsize=11.5)
    footer(fig, "The fourth surface is the result of a numerical descent, not a proven minimum.\nWhite lines: "
           "each coordinate at multiples of π/18.",
           x=0.53, y=0.04)
    save(fig, "04_cube_n3")


if __name__ == "__main__":
    main()
