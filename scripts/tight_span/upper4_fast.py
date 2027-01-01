"""Batched fixed-rim reduction of a triangulated filling of the octagon in E(X_8).

Triangle areas are 0.5 * bh(P1 - P0, P2 - P0) with bh the batched density (comass4.bh_f on the
f-coordinates of l-vectors). Gradients by finite differences are computed for every vertex
coordinate at once: each perturbation only changes the triangles at that vertex.
"""
import numpy as np
from comass4 import LINV, bh_f

H = 1e-6


def bh_l(U, V):
    return bh_f(U @ LINV.T, V @ LINV.T)


def tri_areas(P, F):
    a, b, c = P[F[:, 0]], P[F[:, 1]], P[F[:, 2]]
    return 0.5 * bh_l(b - a, c - a)


def total(P, F):
    return tri_areas(P, F).sum()


def gradient(P, F, free):
    """d(total area)/dP[v, k] for v in free, by forward differences, all at once."""
    A0 = tri_areas(P, F)
    T = len(F)
    # incidences: (triangle, corner) for each corner of each triangle
    tri_idx = np.repeat(np.arange(T), 3)
    corner = np.tile(np.arange(3), T)
    vert = F[tri_idx, corner]
    G = np.zeros_like(P)
    for k in range(4):
        Q = np.repeat(P[None], 1, 0)  # placeholder to keep shapes explicit
        # perturb vertex coordinate k for every incidence: build the perturbed triangles
        ab = P[F]                       # (T, 3, 4)
        pert = ab[tri_idx].copy()       # (3T, 3, 4): triangle copies per incidence
        pert[np.arange(3 * T), corner, k] += H
        a, b, c = pert[:, 0], pert[:, 1], pert[:, 2]
        A1 = 0.5 * bh_l(b - a, c - a)
        d = (A1 - A0[tri_idx]) / H
        np.add.at(G[:, k], vert, d)
    G[~np.isin(np.arange(len(P)), free)] = 0
    return G


def reduce_fast(P, F, rim, iters=100, log=False):
    free = np.setdiff1d(np.arange(len(P)), rim)
    A = total(P, F)
    step = 0.05
    for it in range(iters):
        g = gradient(P, F, free)
        while step > 1e-9:
            Q = P.copy()
            Q[free] -= step * g[free] / (np.abs(g[free]).max() + 1e-12)
            Q[free] = np.clip(Q[free], -np.pi / 4, np.pi / 4)
            Aq = total(Q, F)
            if Aq < A:
                P, A = Q, Aq
                step *= 1.5
                break
            step *= 0.5
        if log and it % 20 == 0:
            print("  it", it, "area", A, "step", step, flush=True)
        if step <= 1e-9:
            break
    return P, A
