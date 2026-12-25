"""3D models of twisted fillings: solve on a mesh, place it in space, colour it, export GLB.

The placement in space shows topology only.  The metric is the flat one described in surface.py;
the colours are the computed multi-valued function and the computed density of df ^ dh.
"""
import os
import sys

import numpy as np

from selmer import Body, best_twist, certificate, valid_filling
from surface import PI, cross2, hole_centres

OUT = "results/tate_shafarevich"


def smooth(t):
    t = np.clip(t, 0, 1)
    return t * t * (3 - 2 * t)


def place(M, q, j):
    """Position in space of the points q of torus square j."""
    c = hole_centres(M.g)[j]
    e1 = np.cross(c, [0.31, 0.95, 0.05]); e1 /= np.linalg.norm(e1)
    e2 = np.cross(c, e1)
    r0 = .24 if M.g == 1 else .15
    R0 = 2.25 * r0
    u, v = 2 * PI * q[:, 0] / M.side, -2 * PI * q[:, 1] / M.side
    C = (np.cos(M.rho) + .22 + R0 + r0) * c
    d = -np.cos(u)[:, None] * c + np.sin(u)[:, None] * e1
    ring = C + (R0 + r0 * np.cos(v))[:, None] * d + (r0 * np.sin(v))[:, None] * e2
    r = np.linalg.norm(q, axis=1)
    R = M.square[j][2]
    n = q / r[:, None]
    t = np.clip((r - R) / (.42 * M.side - R), 0, 1)
    neck = np.sin(M.rho) * (1 - .5 * smooth(t))
    base = (np.cos(M.rho) + .2 * t)[:, None] * c \
        + neck[:, None] * (n[:, :1] * e1 - n[:, 1:] * e2)
    w = smooth(t)[:, None]
    return (1 - w) * base + w * ring


def refine(tri_corners, values, k):
    """Split every triangle into k^2; returns corner arrays."""
    B = []
    for i in range(k):
        for j in range(k - i):
            p = lambda a, b: (1 - (a + b) / k, a / k, b / k)
            B.append([p(i, j), p(i + 1, j), p(i, j + 1)])
            if i + j < k - 1:
                B.append([p(i + 1, j), p(i + 1, j + 1), p(i, j + 1)])
    B = np.array(B)
    f = lambda X: np.einsum("sck,fkd->fscd", B, X).reshape(-1, X.shape[2])
    return f(tri_corners), f(values)


def export(g, rho, k=3):
    M, lam = valid_filling(g, rho=rho, N=96, h=.05, m=22)
    v, a, b, f, h, _, _ = best_twist(Body(M, 0), Body(M, M.N // 4))
    cert = certificate(M, a, b, f, h)
    dens = cross2(M.gradient(f, a), M.gradient(h, b))
    X = np.zeros((0, 3)); V = np.zeros((0, 3)); part = []
    val = np.stack([M.corners(f, a), M.corners(h, b), np.repeat(dens[:, None], 3, 1)], 2)
    for j in range(g + 1):
        on = M.part == j
        if j == 0:
            P, W = refine(M.sphere[M.tri[on]], val[on], k)
            P = P / np.linalg.norm(P, axis=1)[:, None]
        else:
            q, W = refine(M.loc[on], val[on], k)
            P = place(M, q, j - 1)
        X, V = np.vstack([X, P]), np.vstack([V, W])
        part.append(np.full(len(P), j))
    np.savez_compressed(f"{OUT}/model_g{g}.npz", X=X.astype("f4"), V=V.astype("f4"),
                        part=np.concatenate(part).astype("i1"), a=a, b=b, area=M.area,
                        cert=cert, rho=rho, dens=dens.astype("f4"),
                        area_t=M.area_t.astype("f4"))
    print(g, "area", M.area, "certified", cert, "periods", a, b, flush=True)


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    g = int(sys.argv[1])
    export(g, .45 if g == 1 else .3)
