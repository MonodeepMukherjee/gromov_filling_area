#!/usr/bin/env python3
"""Figure 5: the cheapest surface found in l-infinity^3, and the hemisphere it undercuts."""
from __future__ import annotations

import json
import math

import numba as nb
import numpy as np

from corners import sharp_angle
from john_core import john_density
from minimise import hemisphere_map, rim
from style import (AQUA, BLUE, CORE, INK, INK2, ORANGE, RES, contact_colour, footer, heading, plt,
                   rgb, save)

GOLD = rgb("#ffc21a")                                         # faces at a sharp point
AX = np.array([1.0, -1.0, 1.0]) / math.sqrt(3)               # symmetry axis of the rim


def frame(tilt, spin):
    a = np.array([1.0, 1.0, 0.0]) / math.sqrt(2)
    b = np.cross(AX, a)
    e = math.cos(tilt) * AX + math.sin(tilt) * (math.cos(spin) * a + math.sin(spin) * b)
    up = AX - (AX @ e) * e
    if np.linalg.norm(up) < 1e-6:
        up = a
    up = up / np.linalg.norm(up)
    return np.cross(up, e), up, e


@nb.njit(cache=True)
def raster(X, T, W, half):
    """Depth buffer with barycentric coordinates; X holds screen x, y and depth."""
    Z = np.full((W, W), -1e9)
    F = np.full((W, W), -1, np.int64)
    B = np.zeros((W, W, 3))
    for t in range(len(T)):
        p = np.empty((3, 2))
        for k in range(3):
            p[k, 0] = (X[T[t, k], 0] / half + 1) * W / 2 - .5
            p[k, 1] = (1 - X[T[t, k], 1] / half) * W / 2 - .5
        d = (p[1, 0] - p[0, 0]) * (p[2, 1] - p[0, 1]) - (p[1, 1] - p[0, 1]) * (p[2, 0] - p[0, 0])
        if abs(d) < 1e-9:
            continue
        for i in range(max(0, int(np.ceil(p[:, 1].min() - 1e-6))),
                       min(W - 1, int(np.floor(p[:, 1].max() + 1e-6))) + 1):
            for j in range(max(0, int(np.ceil(p[:, 0].min() - 1e-6))),
                           min(W - 1, int(np.floor(p[:, 0].max() + 1e-6))) + 1):
                b1 = ((j - p[0, 0]) * (p[2, 1] - p[0, 1]) - (i - p[0, 1]) * (p[2, 0] - p[0, 0])) / d
                b2 = ((p[1, 0] - p[0, 0]) * (i - p[0, 1]) - (p[1, 1] - p[0, 1]) * (j - p[0, 0])) / d
                b0 = 1 - b1 - b2
                if b0 < -1e-6 or b1 < -1e-6 or b2 < -1e-6:
                    continue
                z = b0 * X[T[t, 0], 2] + b1 * X[T[t, 1], 2] + b2 * X[T[t, 2], 2]
                if z > Z[i, j]:
                    Z[i, j], F[i, j] = z, t
                    B[i, j, 0], B[i, j, 1], B[i, j, 2] = b0, b1, b2
    return Z, F, B


def face_data(V, T):
    c, n = np.zeros((len(T), 3)), np.zeros((len(T), 3))
    area = np.zeros(len(T))
    for t, (a, b, d) in enumerate(T):
        A = np.stack([V[b] - V[a], V[d] - V[a]], 1)
        J, i, j, k, w = john_density(A)
        area[t] = J / 2
        for q, s in enumerate((i, j, k)):
            if s >= 0:
                c[t, s] = w[q]
        n[t] = np.cross(A[:, 0], A[:, 1])
    n *= np.sign(n @ AX)[:, None]
    return c, n, area


def image(V, T, fr, half, W=4000, down=2):
    R, U, E = fr
    X = np.stack([V @ R, V @ U, V @ E], 1)
    c, n, area = face_data(V, T)
    _, F, B = raster(X, T, W, half)
    vc, vn, va = np.zeros((len(V), 3)), np.zeros((len(V), 3)), np.zeros(len(V))
    for k in range(3):
        np.add.at(vc, T[:, k], c * area[:, None])
        np.add.at(vn, T[:, k], n)
        np.add.at(va, T[:, k], area)
    vc /= np.maximum(va, 1e-12)[:, None]
    vn /= np.maximum(np.linalg.norm(vn, axis=1), 1e-12)[:, None]
    g = np.zeros(len(V))
    w = np.clip((6 - sharp_angle(V, T)) / 3, 0, 1) * area
    for k in range(3):
        np.add.at(g, T[:, k], w)
    g /= np.maximum(va, 1e-12)
    m = F >= 0
    tri = T[F[m]]
    C = (B[m][..., None] * vc[tri]).sum(1)
    N = (B[m][..., None] * vn[tri]).sum(1)
    N /= np.linalg.norm(N, axis=1, keepdims=True)
    N *= np.sign(N @ E)[:, None]
    L = 0.55 * R + 0.65 * U + 0.75 * E
    L /= np.linalg.norm(L)
    H = (L + E) / np.linalg.norm(L + E)
    dif = 0.72 + 0.32 * np.clip(N @ L, 0, 1)
    sp = 0.28 * np.clip(N @ H, 0, 1) ** 50
    t = (B[m] * g[tri]).sum(1)[:, None]
    t = t * t * (3 - 2 * t)
    col = contact_colour(C) * (1 - t) + GOLD * t
    img = np.zeros((W, W, 4))
    img[m, :3] = np.clip(col * dif[:, None] + sp[:, None], 0, 1)
    img[m, 3] = 1
    img = img.reshape(W // down, down, W // down, down, 4).mean((1, 3))
    a = img[..., 3:]
    img[..., :3] = np.where(a > 0, img[..., :3] / np.maximum(a, 1e-9), 1)
    return img, area.sum()


def main():
    d = np.load(RES / "disc_n3.npz")
    V, T = d["V"], d["T"]
    H = {r["n"]: r["hemisphere_john_area"]
         for r in json.loads((RES / "hemisphere.json").read_text())}[3]
    # hemisphere with the same mesh: refine the starting grid in the parameter domain
    from minimise import disc_mesh
    P, Th, _ = disc_mesh(48, 12)
    Vh = hemisphere_map(3, P)
    FW, FH, YR = 15, 8.5, 1.6
    fig = plt.figure(figsize=(FW, FH))
    half = 1.8
    s = np.linspace(0, 2 * math.pi, 721)
    curve = rim(3, s)
    anchors = rim(3, np.arange(6) * math.pi / 3)
    views = [(Vh, Th, frame(1.02, 0.35), "Round hemisphere"),
             (V, T, frame(1.02, 0.35), "Cheapest surface found"),
             (V, T, frame(0.0, 0.0), "The same surface from above")]
    tot = []
    for m, (X, F, fr, name) in enumerate(views):
        w = 0.325
        ax = fig.add_axes([0.008 + m * 0.33, 0.225, w, w * FW / FH * YR / half])
        img, a = image(X, F, fr, half)
        tot.append(a)
        q, u = curve @ fr[0], curve @ fr[1]
        ax.imshow(img, extent=[-half, half, -half, half], interpolation="lanczos", zorder=2)
        z = curve @ fr[2]
        ax.plot(q, u, color=INK, lw=1.8, zorder=3)
        ax.plot(anchors @ fr[0], anchors @ fr[1], "o", ms=8, mfc="white", mec=INK, mew=1.5,
                zorder=4)
        ax.set_xlim(-half, half)
        ax.set_ylim(-YR, YR)
        ax.axis("off")
        cx = 0.008 + m * 0.33 + w / 2
        fig.text(cx, 0.185, name, fontsize=15, fontweight="semibold", ha="center")
    assert abs(tot[1] - tot[2]) < 1e-9
    heading(fig, "The cheapest filling seen by three anchor pairs is not the hemisphere",
            "Surfaces in ℓ∞³ with the same rim, drawn as they sit in space. Colour shows how "
            "John’s ellipse touches the unit ball of each face.", top=0.96, gap=0.058)
    x = 0.05
    for cols, lab in (((BLUE, ORANGE, AQUA), "two contacts"), ((CORE,), "three contacts"),
                      ((GOLD,), "flat face at a sharp point of the solid in figure 1")):
        for k, q in enumerate(cols):
            fig.patches.append(plt.Rectangle((x, 0.832), 0.011, 0.02, color=q, lw=0,
                                             transform=fig.transFigure))
            x += 0.0125
        fig.text(x + 0.003, 0.842, lab, fontsize=12.5, va="center")
        x += 0.012 + 0.0066 * len(lab)
    fig.text(0.008 + 0.1625, 0.150, f"John area {H:.4f}", fontsize=13, color=INK2, ha="center")
    fig.text(0.338 + 0.1625, 0.150, f"John area {tot[1]:.4f}, {100 * (1 - tot[1] / H):.1f}% less",
             fontsize=13, color=INK2, ha="center")
    sh = json.loads((RES / "corners.json").read_text())["share_within_deg"]["3"]
    fig.text(0.668 + 0.1625, 0.150, f"flat corners at the six anchors: {100 * sh:.0f}% of the area",
             fontsize=13, color=INK2, ha="center")
    lo = max(json.loads(p.read_text())["certified"]
             for p in (RES.parent / "directions").glob("torus_n3_*.json"))
    footer(fig, f"Every oriented surface with this rim, of any genus, has John area at least "
           f"{math.floor(lo * 1e4) / 1e4:.4f}, by a computer-certified calibration. "
           f"The surface shown is within {100 * (tot[1] / lo - 1):.2f}% of that.\n"
           "This is not a counterexample: three anchor pairs keep rim distances only up to a "
           "factor of 2/3.", x=0.05, y=0.035)
    save(fig, "05_minimal_surface")


if __name__ == "__main__":
    main()
