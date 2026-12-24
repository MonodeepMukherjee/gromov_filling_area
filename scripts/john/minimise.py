#!/usr/bin/env python3
"""Smallest John area of triangulated surfaces in l-infinity^n with the rim curve of n anchors.

A triangle with edge vectors e, f in R^n has John area J(rows (e_i, f_i)) / 2, so the total is an
explicit function of the vertex positions.  Its gradient comes from John's weights:
    dJ = J * sum_i c_i a_i^T G^-1 da_i,   G = sum_i c_i a_i a_i^T.
Every surface returned is an explicit competitor, so its area is an upper bound for
    J_n = inf John area over oriented fillings of the rim curve, of every genus.
"""
from __future__ import annotations

import math
from pathlib import Path

import numba as nb
import numpy as np
from scipy.optimize import minimize

from john_core import john_fast

ROOT = Path(__file__).resolve().parents[2]


@nb.njit(cache=True)
def area_grad(V, T, face):
    """Total John area, gradient and (in `face`) the area of each triangle."""
    n = V.shape[1]
    g = np.zeros_like(V)
    A, w = np.empty((n, 2)), np.empty(3)
    tot = 0.0
    for t in range(T.shape[0]):
        a, b, c = T[t, 0], T[t, 1], T[t, 2]
        for i in range(n):
            A[i, 0] = V[b, i] - V[a, i]
            A[i, 1] = V[c, i] - V[a, i]
        J, i0, i1, i2 = john_fast(A, w)
        face[t] = J / 2
        tot += J / 2
        if J < 1e-14:
            continue
        g00 = g01 = g11 = 0.0
        for m, i in ((0, i0), (1, i1), (2, i2)):
            if i >= 0:
                g00 += w[m] * A[i, 0] ** 2
                g01 += w[m] * A[i, 0] * A[i, 1]
                g11 += w[m] * A[i, 1] ** 2
        det = g00 * g11 - g01 * g01
        if det <= 0:
            continue
        for m, i in ((0, i0), (1, i1), (2, i2)):
            if i >= 0:
                x = 0.5 * J * w[m] * (g11 * A[i, 0] - g01 * A[i, 1]) / det
                y = 0.5 * J * w[m] * (g00 * A[i, 1] - g01 * A[i, 0]) / det
                g[b, i] += x
                g[c, i] += y
                g[a, i] -= x + y
    return tot, g


def circle_distance(a, b):
    return np.abs((a - b + math.pi) % (2 * math.pi) - math.pi)


def rim(n, s):
    """Rim curve: d(s, p_i) - pi/2 for the anchors p_i = i pi/n."""
    return circle_distance(np.asarray(s)[:, None], np.arange(n)[None] * math.pi / n) - math.pi / 2


def hemisphere_map(n, xyz):
    t = np.arange(n) * math.pi / n
    p = np.stack([np.cos(t), np.sin(t), 0 * t], 1)
    return np.arccos(np.clip(xyz @ p.T, -1, 1)) - math.pi / 2


def disc_mesh(rings, per):
    """Hemisphere mesh: ring r has per * r points, the rim has per * rings (a multiple of 2n)."""
    P, start = [(0.0, 0.0, 1.0)], [0]
    for r in range(1, rings + 1):
        start.append(len(P))
        m, col = per * r, r / rings * math.pi / 2
        for j in range(m):
            t = 2 * math.pi * j / m
            P.append((math.sin(col) * math.cos(t), math.sin(col) * math.sin(t), math.cos(col)))
    T = []
    for r in range(1, rings + 1):
        mo, mi = per * r, per * (r - 1)
        i = j = 0
        while i < mo or (mi and j < mi):
            o0, o1 = start[r] + i % mo, start[r] + (i + 1) % mo
            q0 = start[r - 1] + (j % mi if mi else 0)
            q1 = start[r - 1] + ((j + 1) % mi if mi else 0)
            if mi and (i >= mo or (j + 1) / mi < (i + 1) / mo - 1e-12):
                T.append((q0, o0, q1))
                j += 1
            else:
                T.append((q0, o0, o1))
                i += 1
    P = np.array(P)
    P[start[-1]:, 2] = 0.0
    fixed = np.arange(start[-1], len(P))
    return P, np.array(T), fixed


def relax(V, T, fixed, iters=600, rounds=8, noise=0.02, seed=0, log=None):
    """L-BFGS with restarts from slightly perturbed surfaces, which step off the kinks of J."""
    face = np.empty(len(T))
    free = np.ones(len(V), bool)
    free[fixed] = False
    n = V.shape[1]
    rng = np.random.default_rng(seed)
    best = [area_grad(V, T, face)[0], V.copy()]
    edge = np.abs(V[T[:, 0]] - V[T[:, 1]]).max(1).mean()

    def f(x):
        W = V0.copy()
        W[free] = x.reshape(-1, n)
        a, g = area_grad(W, T, face)
        if a < best[0]:
            best[0], best[1] = a, W
        if log is not None:
            log.append(best[0])
        return a, g[free].ravel()
    for r in range(rounds):
        V0 = best[1].copy()
        if r:
            V0[free] += noise * edge * 0.6 ** (r - 1) * rng.normal(size=V0[free].shape)
        minimize(f, V0[free].ravel(), jac=True, method="L-BFGS-B",
                 options={"maxiter": iters, "maxfun": 2 * iters, "maxcor": 30, "ftol": 1e-13,
                          "gtol": 1e-9, "maxls": 40})
    return best[1], best[0]


def refine(V, T, fixed_s, n):
    """Split each triangle in four; new rim points are put exactly on the rim curve."""
    E, new = {}, []
    s = dict(fixed_s)
    nv = len(V)

    def mid(a, b):
        k = (min(a, b), max(a, b))
        if k not in E:
            E[k] = nv + len(new)
            new.append((V[a] + V[b]) / 2)
        return E[k]
    from collections import Counter
    cnt = Counter()
    for t in T:
        for a, b in ((t[0], t[1]), (t[1], t[2]), (t[2], t[0])):
            cnt[min(a, b), max(a, b)] += 1
    out = []
    for a, b, c in T:
        x, y, z = mid(a, b), mid(b, c), mid(c, a)
        out += [(a, x, z), (x, b, y), (z, y, c), (x, y, z)]
    V2 = np.vstack([V, np.array(new)])
    for (a, b), k in E.items():
        if cnt[a, b] == 1:
            d = (s[b] - s[a] + math.pi) % (2 * math.pi) - math.pi
            s[k] = (s[a] + d / 2) % (2 * math.pi)
            V2[k] = rim(n, [s[k]])[0]
    return V2, np.array(out), s


if __name__ == "__main__":
    import sys
    import time
    n = int(sys.argv[1])
    t0 = time.time()
    P, T, fixed = disc_mesh(max(4, 2), 2 * n if n > 3 else 12)
    V = hemisphere_map(n, P)
    s = {int(k): math.atan2(P[k, 1], P[k, 0]) % (2 * math.pi) for k in fixed}
    face = np.empty(len(T))
    # gradient check
    rng = np.random.default_rng(0)
    V1 = V + 0.05 * rng.normal(size=V.shape)
    a, g = area_grad(V1, T, face)
    d = rng.normal(size=V.shape)
    e = 1e-6
    num = (area_grad(V1 + e * d, T, face)[0] - area_grad(V1 - e * d, T, face)[0]) / (2 * e)
    print("gradient", num, (g * d).sum())
    for lev in range(3):
        a0 = area_grad(V, T, np.empty(len(T)))[0]
        V, a = relax(V, T, np.array(sorted(s)))
        print(n, lev, len(T), round(a0, 5), round(a, 5), round(time.time() - t0, 1), flush=True)
        V, T, s = refine(V, T, s, n)
