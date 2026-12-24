#!/usr/bin/env python3
"""Try to push the area below the floor: descents over triangulated surfaces in l1^n.

The rim is the fixed curve rim(n, .).  Interior vertices are free in R^n.  Handles and crosscaps are
real changes of topology: two faces are removed and their boundary triangles are joined by a tube
(two triangles far apart: a handle, orientable or not), or one face is removed and its boundary
hexagon is glued to itself antipodally (a crosscap).

usage: minimise.py [n ...]      descends from the dome, the cone and noisy handle surfaces
"""
from __future__ import annotations

import json
import os
import sys
import time
from math import pi
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ.setdefault(_v, "1")                       # the two workers are the parallelism

import numba as nb  # noqa: E402
import numpy as np  # noqa: E402
from scipy.optimize import minimize  # noqa: E402
from scipy.spatial import Delaunay  # noqa: E402

from core import RES, bh_density, dome, dome_area, floor, ht_density, rim  # noqa: E402


# ---------------------------------------------------------------- meshes
def disc_mesh(n, k, rings):
    """Points (th, ps) on the hemisphere and triangles; the rim has 2 n k vertices."""
    m, pts = 2 * n * k, [(0.0, 0.0)]
    for r in range(1, rings + 1):
        c = m if r == rings else max(6, int(round(m * np.sin(pi / 2 * r / rings) / 2)) * 2)
        for j in range(c):
            pts.append((pi / 2 * r / rings, 2 * pi * (j + (0 if r == rings else .5 * (r % 2))) / c))
    P = np.array(pts)
    tri = Delaunay(np.stack([P[:, 0] * np.cos(P[:, 1]), P[:, 0] * np.sin(P[:, 1])], 1)).simplices
    x, y = P[:, 0] * np.cos(P[:, 1]), P[:, 0] * np.sin(P[:, 1])
    a = ((x[tri[:, 1]] - x[tri[:, 0]]) * (y[tri[:, 2]] - y[tri[:, 0]])
         - (x[tri[:, 2]] - x[tri[:, 0]]) * (y[tri[:, 1]] - y[tri[:, 0]]))
    return P, tri[np.abs(a) > 1e-9], m


def add_tube(T, f, g, twist):
    """Join faces f and g by a tube.  twist reverses one end, so exactly one of the two choices
    keeps the surface orientable."""
    a, b = T[f], T[g] if twist else T[g][::-1]
    new = [t for i in range(3) for t in ((a[i], a[(i + 1) % 3], b[i]),
                                         (a[(i + 1) % 3], b[(i + 1) % 3], b[i]))]
    return np.vstack([np.delete(T, [f, g], 0), new])


def add_crosscap(T, f, N):
    """Replace face f by a Moebius band: three new vertices are edge midpoints glued antipodally."""
    a, b, c = T[f]
    x, y, z = N, N + 1, N + 2             # core circle, run through twice by the rim a b c
    rim6, core = [a, b, c], [x, y, z, x, y, z]
    # rim walked once (a a' b b' c c' collapsed to a a b b c c) against the core walked twice
    r = [rim6[0], rim6[0], rim6[1], rim6[1], rim6[2], rim6[2]]
    new = []
    for i in range(6):
        p, q, s, t = r[i], r[(i + 1) % 6], core[i], core[(i + 1) % 6]
        new.append((p, s, t))
        if p != q:
            new.append((p, q, t))
    return np.vstack([np.delete(T, f, 0), new]), N + 3


def topology(T):
    """(Euler characteristic, number of rim edges, orientable)."""
    E = {}
    for i, t in enumerate(T):
        for u, v in ((t[0], t[1]), (t[1], t[2]), (t[2], t[0])):
            E.setdefault((min(u, v), max(u, v)), []).append((i, u < v))
    assert max(map(len, E.values())) <= 2, "not a surface"
    adj = [[] for _ in T]
    for v in E.values():
        if len(v) == 2:
            (i, s), (j, t) = v
            adj[i].append((j, s == t))
            adj[j].append((i, s == t))
    o, ok, stack = {0: 0}, True, [0]
    while stack:
        i = stack.pop()
        for j, flip in adj[i]:
            if j not in o:
                o[j] = o[i] ^ flip
                stack.append(j)
            elif o[j] != o[i] ^ flip:
                ok = False
    assert len(o) == len(T), "not connected"
    return len(np.unique(T)) - len(E) + len(T), sum(len(v) == 1 for v in E.values()), ok


# ---------------------------------------------------------------- areas
def exact_areas(X, T):
    """(BH, HT) area of the piecewise linear surface; faces of zero area count 0."""
    A = np.stack([X[T[:, 1]] - X[T[:, 0]], X[T[:, 2]] - X[T[:, 0]]], -1)
    ht = ht_density(A) / 2
    ok = ht > 1e-13
    return float((bh_density(A[ok]) / 2).sum()), float(ht.sum())


@nb.njit(cache=True, fastmath=True)
def bh_grad(X, T, cs, sn, d2, G):
    """Smoothed BH area and its gradient; the ball area is a midpoint rule over directions."""
    n, m, tot = X.shape[1], len(cs), 0.0
    G[:] = 0
    S, gu, gv = np.empty((m, n)), np.empty(n), np.empty(n)
    N = np.empty(m)
    for f in range(len(T)):
        a, b, c = T[f]
        for k in range(m):
            q = 0.0
            for i in range(n):
                x = cs[k] * (X[b, i] - X[a, i]) + sn[k] * (X[c, i] - X[a, i])
                r = np.sqrt(x * x + d2)
                S[k, i] = x / r
                q += r
            N[k] = q
        lam = 0.0                                    # ball area = int_0^pi dt / N^2
        for k in range(m):
            lam += 1 / (N[k] * N[k])
        lam *= np.pi / m
        A = np.pi / (2 * lam)
        tot += A
        gu[:] = 0
        gv[:] = 0
        for k in range(m):
            w = A / lam * (np.pi / m) * 2 / N[k] ** 3
            for i in range(n):
                gu[i] += w * cs[k] * S[k, i]
                gv[i] += w * sn[k] * S[k, i]
        for i in range(n):
            G[b, i] += gu[i]
            G[c, i] += gv[i]
            G[a, i] -= gu[i] + gv[i]
    return tot


def descend(X, T, m, steps=(600, 600, 1200), angles=72):
    """Minimise BH area over the vertices that are not among the last m (the rim)."""
    n, h = X.shape[1], pi / X.shape[1]
    free = np.ones(len(X), bool)
    free[m] = False
    t = (np.arange(angles) + .5) * pi / angles
    cs, sn, G, X = np.cos(t), np.sin(t), np.empty_like(X), X.copy()
    for d, it in zip((2e-2, 4e-3, 8e-4), steps):
        def f(z):
            X[free] = z.reshape(-1, n)
            v = bh_grad(X, T, cs, sn, (d * h) ** 2, G)
            return v, G[free].ravel().copy()
        r = minimize(f, X[free].ravel(), jac=True, method="L-BFGS-B",
                     options=dict(maxiter=it, maxfun=2 * it, maxcor=20, ftol=1e-13, gtol=1e-9))
        X[free] = r.x.reshape(-1, n)
    return X


def start(n, k, rings, kind="dome"):
    P, T, m = disc_mesh(n, k, rings)
    X = dome(n, P[:, 0], P[:, 1])
    if kind == "cone":
        s = np.sin(P[:, 0])[:, None]
        X = (1 - s) * pi / (2 * n) + s * rim(n, P[:, 1])
    rid = np.arange(len(P) - m, len(P))
    X[rid] = rim(n, 2 * pi * np.arange(m) / m)
    return X, T, rid


def with_topology(X, T, rid, kind, rng, noise):
    """Attach tubes or crosscaps to interior faces and shake the interior."""
    inner = lambda T: np.flatnonzero(~np.isin(T, rid).any(1))   # noqa: E731
    for c in kind:
        if c in "HK":                                    # the two ways to glue a tube
            for _ in range(200):
                f, g = rng.choice(inner(T), 2, replace=False)
                if not set(T[f]) & set(T[g]):
                    U = add_tube(T, f, g, False)
                    try:
                        o = topology(U)[2]
                    except AssertionError:
                        continue
                    was = topology(T)[2]
                    if was and o != (c == "H"):
                        U = add_tube(T, f, g, True)
                    try:
                        topology(U)
                    except AssertionError:
                        continue
                    T = U
                    break
        else:
            f = rng.choice(inner(T))
            mid = (X[T[f]] + X[np.roll(T[f], -1)]) / 2
            T, _ = add_crosscap(T, f, len(X))
            X = np.vstack([X, mid])
    move = np.setdiff1d(np.arange(len(X)), rid)
    X[move] += rng.normal(size=(len(move), X.shape[1])) * noise * pi / X.shape[1]
    return X, T


def run(n):
    rng, out = np.random.default_rng(n), []
    k, rings = max(2, 48 // (2 * n)), 14
    db = float(dome_area(n)[0])
    for kind in ("dome", "cone", "H", "K", "C", "HH", "HC"):
        t0 = time.time()
        X, T, rid = start(n, k, rings, kind if kind == "cone" else "dome")
        if kind not in ("dome", "cone"):
            X, T = with_topology(X, T, rid, kind, rng, 0.15)
        chi, edges, ori = topology(T)
        assert edges == len(rid)
        b0, h0 = exact_areas(X, T)
        Y = descend(X, T, rid)
        b1, h1 = exact_areas(Y, T)
        out.append(dict(n=n, start=kind, chi=chi, orientable=ori, faces=len(T), bh_start=b0,
                        ht_start=h0, bh=b1, ht=h1, floor=floor(n), dome_bh=db))
        assert min(h0, h1) >= floor(n) - 1e-9, "floor violated"
        if kind == "dome":
            np.savez_compressed(RES / f"min_n{n}.npz", X=Y.astype(np.float32), T=T.astype(np.int16))
        print(f"n={n:2d} {kind:5s} chi={chi:3d} {'or' if ori else 'non'} "
              f"BH {b0:.4f} -> {b1:.5f}  HT {h0:.4f} -> {h1:.5f}  floor {floor(n):.5f} "
              f"dome {db:.5f}  {time.time() - t0:.0f}s", flush=True)
    return out


def main():
    ns = [int(a) for a in sys.argv[1:]] or [2, 3, 4, 5, 6, 8, 10, 12]
    bh_grad(np.zeros((3, 2)), np.array([[0, 1, 2]]), np.ones(1), np.ones(1), 1., np.zeros((3, 2)))
    with Pool(2) as pool:
        out = sum(pool.map(run, sorted(ns, reverse=True), chunksize=1), [])
    path = RES / "minimise.json"
    old = json.loads(path.read_text()) if path.exists() else []
    out += [r for r in old if r["n"] not in ns]
    path.write_text(json.dumps(sorted(out, key=lambda r: r["n"]), indent=1) + "\n")


if __name__ == "__main__":
    main()
