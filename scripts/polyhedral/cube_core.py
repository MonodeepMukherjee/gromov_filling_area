#!/usr/bin/env python3
"""Shared code for the cube certificates (see visualizations/polyhedral/README.md).

Anchors p_i = i pi/n with antipodes p_i'.  On an oriented filling M put
    u_i = (n/pi) (d(., p_i) - d(., p_i')) / 2,        w_i = u_i - u_{i+1}   (u_n = -u_0).
M is mapped into the cube |w_i| <= 1 and the rim to its Petrie polygon.  Cut the range
[-n/2, n/2] of the u_i into cells.  The walls u_i = const cut the cube into polytopes, one for
each admissible word c = (c_0, ..., c_{n-1}) of cells.  Weights W_k(a, b) with one number per
pair of cells give a closed form  omega = sum_{i<j} W_{j-i}(c_i, c_j) du_i ^ du_j,  and
    Area(M) >= (pi/n)^2 sum_k (n-k) sum_{a,b} |R_k n (a x b)| W_k(a, b),
    R_k = {|s - t| <= k, |s + t| <= n - k},
as soon as every word satisfies   sum_{i<j} W_{j-i}(c_i, c_j) sin(t_j - t_i) <= 1   for all t.

Grids are given by half-integer cell walls, stored doubled as integers.  With one cell around
each value -n/2, -n/2 + 1, ..., n/2 the words are the faces of even dimension of the cube.
"""
from __future__ import annotations

import math

import numba as nb
import numpy as np


# ---------------------------------------------------------------- grids
def full_grid(n: int) -> np.ndarray:
    """Doubled walls with one cell around each lattice value -n/2 + a (half cells at the ends)."""
    return np.array([-n] + [-n + 2 * a + 1 for a in range(n)] + [n])


def merged_grid(n: int, blocks) -> np.ndarray:
    """Doubled walls after merging lattice values.  `blocks` lists the block sizes from the rim
    value a = 0 inwards; the central block takes what is left, and the rest is the mirror image."""
    walls, a = [-n], 0
    for b in blocks:
        a += b
        walls.append(-n + 2 * a - 1)
    assert 2 * a < n + 1, "blocks overlap"
    return np.array(walls + [-x for x in walls[::-1]])


def cell_weight(n: int, k: int, g: np.ndarray, a: int, b: int) -> int:
    """16 * area of R_k n (cell a x cell b), exactly."""
    tot = 0
    for x in range(g[a], g[a + 1]):
        for y in range(g[b], g[b + 1]):  # quarter-unit square [x/2, (x+1)/2] x [y/2, (y+1)/2]
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):  # its four triangles
                s, t = 6 * x + 3 + 2 * dx, 6 * y + 3 + 2 * dy  # centroid * 12
                tot += abs(s - t) < 12 * k and abs(s + t) < 12 * (n - k)
    return tot  # each triangle has area 1/16


def variables(n: int, g: np.ndarray):
    """Orbits of weights under the symmetries of the rim: (index table, objective vector).
    The objective is exact in units of 1/16 and returned as an integer vector."""
    B = len(g) - 1
    A = {}
    for k in range(1, n):
        for a in range(B):
            for b in range(B):
                s = cell_weight(n, k, g, a, b)
                if s:
                    A[k, a, b] = s
    par = {x: x for x in A}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    for k, a, b in A:
        for t in ((k, b, a), (k, B - 1 - a, B - 1 - b), (n - k, b, B - 1 - a)):
            par[find((k, a, b))] = find(t)
    reps = sorted({find(x) for x in A})
    idx = {r: m for m, r in enumerate(reps)}
    var = np.full((n, B, B), -1, np.int32)
    obj = np.zeros(len(reps), np.int64)
    for x, s in A.items():
        var[x] = idx[find(x)]
        obj[var[x]] += (n - x[0]) * s
    return var, obj


# ---------------------------------------------------------------- words
@nb.njit(cache=True)
def _orbit(c, n, B):
    """4n / |stabiliser| if (c, B-1-c) is the largest among its rotations and reversals, else 0."""
    fix = 0
    for refl in range(2):
        for r in range(2 * n):
            cmp = 0
            for i in range(n):
                q = (r - i) % (2 * n) if refl else (r + i) % (2 * n)
                x = c[q] if q < n else B - 1 - c[q - n]
                if x != c[i]:
                    cmp = 1 if x > c[i] else -1
                    break
            if cmp > 0:
                return 0
            fix += cmp == 0
    return 4 * n // fix


@nb.njit(cache=True)
def _words(n, lo, hi, first, cap):
    """Canonical admissible words with first letter `first`; lo, hi are doubled walls."""
    B = len(lo)
    out = np.empty((cap, n), np.int8)
    size = np.empty(cap, np.int32)
    m = 0
    c = np.empty(n, np.int64)
    c[0] = first
    bottom = B - 1 - first
    if first < bottom or not (2 * lo[first] < 2 * n and -2 * hi[first] < 2 * n):
        return out[:0], size[:0], 0
    d = 1
    c[1] = bottom - 1
    while d >= 1:
        c[d] += 1
        if c[d] > first:
            d -= 1
            continue
        a, ok = c[d], True
        for i in range(d):
            b, k = c[i], 2 * (d - i)
            if not (lo[a] - hi[b] < k and lo[b] - hi[a] < k
                    and lo[a] + lo[b] < 2 * n - k and -hi[a] - hi[b] < 2 * n - k):
                ok = False
                break
        if not ok:
            continue
        # no factor, mirrored or not, may beat the prefix of the same length
        for r in range(1, d + 1):
            s, t = 0, 0
            for i in range(d - r + 1):
                if s == 0 and c[r + i] != c[i]:
                    s = 1 if c[r + i] > c[i] else -1
                if t == 0 and B - 1 - c[r + i] != c[i]:
                    t = 1 if B - 1 - c[r + i] > c[i] else -1
                if s and t:
                    break
            if s > 0 or t > 0:
                ok = False
                break
        if not ok:
            continue
        if d < n - 1:
            d += 1
            c[d] = bottom - 1
            continue
        o = _orbit(c, n, B)
        if o:
            if m == cap:
                return out[:0], size[:0], -1
            for i in range(n):
                out[m, i] = c[i]
            size[m] = o
            m += 1
    return out[:m], size[:m], 1


def words(n: int, g: np.ndarray):
    """Representatives of the admissible words modulo the 4n symmetries, and the orbit sizes."""
    lo, hi = g[:-1].astype(np.int64), g[1:].astype(np.int64)
    parts, sizes = [], []
    for first in range(len(lo)):
        cap = 1 << 12
        while True:
            w, s, code = _words(n, lo, hi, first, cap)
            if code >= 0:
                break
            cap *= 8
        parts.append(w)
        sizes.append(s)
    return np.concatenate(parts), np.concatenate(sizes)


# ---------------------------------------------------------------- the semidefinite oracle
LANES = 16


@nb.njit(cache=True, parallel=True, fastmath=True)
def ascend(lev, sel, var, x, Y, sweeps, tol):
    """Block coordinate ascent for the semidefinite bound of each word in `sel`.

    Maximises sum_{i<j} W_ij Im<y_i, y_j> over unit vectors y_i in C^r.  Y has shape
    (words, n, r, 2) and is updated in place.  Returns the values reached.
    """
    n, r = lev.shape[1], Y.shape[2]
    m = len(sel)
    val = np.empty(m)
    for q in nb.prange((m + LANES - 1) // LANES):
        lo = q * LANES
        w = min(LANES, m - lo)
        A = np.zeros((n, n, LANES))
        R = np.zeros((n, r, LANES))
        I = np.zeros((n, r, LANES))
        for l in range(LANES):
            p = lo + min(l, w - 1)
            f = sel[p]
            for i in range(n):
                for j in range(i + 1, n):
                    c = x[var[j - i, lev[f, i], lev[f, j]]]
                    A[i, j, l] = c
                    A[j, i, l] = -c
                for e in range(r):
                    R[i, e, l] = Y[p, i, e, 0]
                    I[i, e, l] = Y[p, i, e, 1]
        hr, hi = np.empty((r, LANES)), np.empty((r, LANES))
        nrm, old, tot = np.empty(LANES), np.zeros(LANES), np.zeros(LANES)
        for it in range(sweeps):
            for l in range(LANES):
                tot[l] = 0.0
            for i in range(n):
                for e in range(r):
                    for l in range(LANES):
                        hr[e, l] = 0.0
                        hi[e, l] = 0.0
                    for j in range(n):
                        for l in range(LANES):
                            hr[e, l] += A[i, j, l] * I[j, e, l]
                        for l in range(LANES):
                            hi[e, l] -= A[i, j, l] * R[j, e, l]
                for l in range(LANES):
                    nrm[l] = 1e-300
                for e in range(r):
                    for l in range(LANES):
                        nrm[l] += hr[e, l] * hr[e, l] + hi[e, l] * hi[e, l]
                for l in range(LANES):
                    nrm[l] = math.sqrt(nrm[l])
                    tot[l] += nrm[l]
                for e in range(r):
                    for l in range(LANES):
                        s = 1.0 / nrm[l]
                        R[i, e, l] = hr[e, l] * s
                        I[i, e, l] = hi[e, l] * s
            if it % 8 == 7:
                g = 0.0
                for l in range(LANES):
                    g = max(g, tot[l] - old[l])
                    old[l] = tot[l]
                if g < tol:
                    break
        for l in range(w):
            for i in range(n):
                for e in range(r):
                    Y[lo + l, i, e, 0] = R[i, e, l]
                    Y[lo + l, i, e, 1] = I[i, e, l]
            v = 0.0
            for i in range(n):
                for j in range(i + 1, n):
                    s = 0.0
                    for e in range(r):
                        s += R[i, e, l] * I[j, e, l] - I[i, e, l] * R[j, e, l]
                    v += A[i, j, l] * s
            val[lo + l] = v
    return val


def round_start(m: int, n: int, r: int, noise: float, seed: int):
    """The directions of the round pole (t_i = i pi/n) plus noise, as unit vectors in C^r."""
    rng = np.random.default_rng(seed)
    Y = rng.normal(size=(m, n, r, 2)) * noise
    t = math.pi * np.arange(n) / n
    Y[:, :, 0, 0] += np.cos(t)
    Y[:, :, 0, 1] += np.sin(t)
    return Y / np.sqrt((Y ** 2).sum((2, 3), keepdims=True))
