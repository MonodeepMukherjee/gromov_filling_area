#!/usr/bin/env python3
"""Finite LP for Züst's l_inf^n calibration lower bounds (arXiv:2610.29593, Sect. 5).

Fill(S_n) >= (pi/n)^2 * A_n, where A_n = max sum_{k<n} (n-k) * int_{R_k} f_k subject to
sum_{i<j} f_{j-i}(x_i, x_j) <= 1 on E_n = {x : |x_i - x_{i+1}| <= 1, x_{n+1} = -x_1},
R_k = {|s-t| <= k, |s+t| <= n-k}, f_k piecewise constant on a symmetric grid of [-n/2, n/2].

Box filter is a SAFE SUPERSET of the boxes meeting E_n (difference-constraint relaxation on
the antiperiodic 2n-cycle), so every optimum is a valid lower bound (just maybe not tight).
Run under the watchdog, e.g.
    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/zust_linf_lp.py 4 --grid 4
"""
from __future__ import annotations

import argparse
import itertools
import math
import sys
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def clip(poly, a, b, c):
    """Clip polygon by half-plane a*x + b*y <= c (Sutherland-Hodgman)."""
    out = []
    m = len(poly)
    for i in range(m):
        p, q = poly[i], poly[(i + 1) % m]
        fp, fq = a * p[0] + b * p[1] - c, a * q[0] + b * q[1] - c
        if fp <= 0:
            out.append(p)
        if (fp < 0 < fq) or (fq < 0 < fp):
            t = fp / (fp - fq)
            out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    return out


def area(poly):
    s = 0.0
    for i in range(len(poly)):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % len(poly)]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


def cell_area(n, k, lo1, hi1, lo2, hi2):
    poly = [(lo1, lo2), (hi1, lo2), (hi1, hi2), (lo1, hi2)]
    for a, b, c in [(1, -1, k), (-1, 1, k), (1, 1, n - k), (-1, -1, n - k)]:
        poly = clip(poly, a, b, c)
        if len(poly) < 3:
            return 0.0
    return area(poly)


def make_grid(n, kind, mesh):
    if kind == "explicit4":
        return [-2, -1.2, -0.8, 0.8, 1.2, 2]
    N = int(round(n / mesh))
    return [-n / 2 + mesh * m for m in range(N + 1)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("--mesh", type=float, default=0.5)
    ap.add_argument("--grid", choices=["uniform", "explicit4"], default="uniform")
    ap.add_argument("--max-rows", type=int, default=400000)
    a = ap.parse_args()
    n = a.n
    t = make_grid(n, a.grid, a.mesh)
    N = len(t) - 1
    cells = [(t[i], t[i + 1]) for i in range(N)]
    bar = lambda i: N - 1 - i  # reflection of a cell index (0-based)
    # variables f[k,a,b] with positive area
    A = {}
    for k in range(1, n):
        for i in range(N):
            for j in range(N):
                v = cell_area(n, k, *cells[i], *cells[j])
                if v > 1e-12:
                    A[(k, i, j)] = v
    # orbits under symmetries
    parent = {v: v for v in A}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        if x in A and y in A:
            parent[find(x)] = find(y)

    for (k, i, j) in list(A):
        union((k, i, j), (k, j, i))
        union((k, i, j), (k, bar(i), bar(j)))
        union((k, i, j), (n - k, j, bar(i)))
    reps = sorted({find(v) for v in A})
    idx = {r: m for m, r in enumerate(reps)}
    var = {v: idx[find(v)] for v in A}
    c = np.zeros(len(reps))
    for v, ar in A.items():
        c[var[v]] -= (n - v[0]) * ar  # maximise -> minimise negative
    print(f"n={n} cells={N} vars={len(A)} orbits={len(reps)}", flush=True)

    # boxes (cell tuples) passing the safe relaxed filter, via DFS
    L = [c_[0] for c_ in cells]
    H = [c_[1] for c_ in cells]

    def cyc(i, j):
        d = abs(i - j) % (2 * n)
        return min(d, 2 * n - d)

    rows = set()
    count = 0

    def lo_hi(pos, cell):  # bounds of node pos in 0..2n-1
        if pos < n:
            return L[cell], H[cell]
        return -H[cell], -L[cell]

    def dfs(assign, bounds):
        nonlocal count
        i = len(assign)
        if i == n:
            count += 1
            key = {}
            ok = True
            for p in range(n):
                for q in range(p + 1, n):
                    v = (q - p, assign[p], assign[q])
                    if v not in A:
                        ok = False
                        break
                    key[var[v]] = key.get(var[v], 0) + 1
                if not ok:
                    break
            if ok:
                rows.add(tuple(sorted(key.items())))
                if len(rows) > a.max_rows:
                    raise MemoryError("too many distinct rows; coarsen --mesh")
            return
        for cell in range(N):
            lo, hi = lo_hi(i, cell)
            lo2, hi2 = lo_hi(i + n, cell)
            nb = bounds + [(i, lo, hi), (i + n, lo2, hi2)]
            ok = True
            for (p, l1, h1) in nb[-2:]:
                for (q, l2, h2) in nb:
                    if p == q:
                        continue
                    d = cyc(p, q)
                    if l2 - h1 >= d - 1e-12 or l1 - h2 >= d - 1e-12:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                dfs(assign + [cell], nb)

    t0 = time.time()
    dfs([], [])
    print(f"boxes={count} distinct rows={len(rows)} ({time.time()-t0:.1f}s)", flush=True)
    r_i, c_i, vals = [], [], []
    for r, row in enumerate(rows):
        for col, v in row:
            r_i.append(r)
            c_i.append(col)
            vals.append(v)
    M = coo_matrix((vals, (r_i, c_i)), shape=(len(rows), len(reps))).tocsr()
    res = linprog(c, A_ub=M, b_ub=np.ones(len(rows)), bounds=(0, None), method="highs")
    An = -res.fun
    bound = (math.pi / n) ** 2 * An
    print(f"status={res.status} A_n={An:.6f} bound=(pi/n)^2*A_n={bound:.6f}"
          f" (2pi={2*math.pi:.6f})")


if __name__ == "__main__":
    sys.exit(main())
