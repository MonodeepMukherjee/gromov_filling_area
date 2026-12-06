#!/usr/bin/env python3
"""Saddle-point (primal-dual) solver for Zust's l_inf^n calibration LP.

LP (zust_linf_lp.py):  A_n = max w.f  s.t.  M f <= 1,  f >= 0,  Fill(S_n) >= (pi/n)^2 A_n.
Saddle form:  max_{f>=0} min_{y>=0}  L(f, y) = w.f + y.(1 - M f).
Solved by restarted PDHG (Chambolle-Pock, diagonally preconditioned) with only sparse
mat-vecs, so memory is O(nnz) and no factorization is needed.  Every iterate yields
CERTIFIED brackets, independent of convergence:
  lower:  f / max(1, max(M f))  is feasible, so  w.f' <= A_n     (valid calibration)
  upper:  y * max(1, max_j w_j/(M^T y)_j)  is dual feasible, so  1.y' >= A_n
The bracket [lo, hi] on (pi/n)^2 A_n is logged per checkpoint.  A lower bound above
11 pi^2/20 = 5.4280 (Zust n=4) would be a new calibration bound.

Run under the watchdog, one numerics job at a time:
  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
      scripts/saddle_point_calibration.py 4 --mesh 0.5 --iters 20000
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix

sys.path.insert(0, str(Path(__file__).resolve().parent))
from zust_linf_lp import cell_area, make_grid  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
ZUST_N4 = 11 * math.pi**2 / 20


def build_lp(n: int, grid: str, mesh: float, max_rows: int):
    """Return (M csr, w) for the orbit-reduced LP; same construction as zust_linf_lp."""
    t = make_grid(n, grid, mesh)
    N = len(t) - 1
    cells = [(t[i], t[i + 1]) for i in range(N)]
    A = {}
    for k in range(1, n):
        for i in range(N):
            for j in range(N):
                v = cell_area(n, k, *cells[i], *cells[j])
                if v > 1e-12:
                    A[(k, i, j)] = v
    parent = {v: v for v in A}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        if x in A and y in A:
            parent[find(x)] = find(y)

    bar = lambda i: N - 1 - i  # noqa: E731
    for (k, i, j) in list(A):
        union((k, i, j), (k, j, i))
        union((k, i, j), (k, bar(i), bar(j)))
        union((k, i, j), (n - k, j, bar(i)))
    reps = sorted({find(v) for v in A})
    idx = {r: m for m, r in enumerate(reps)}
    var = {v: idx[find(v)] for v in A}
    w = np.zeros(len(reps))
    for v, ar in A.items():
        w[var[v]] += (n - v[0]) * ar
    L = [c[0] for c in cells]
    H = [c[1] for c in cells]

    def cyc(i, j):
        d = abs(i - j) % (2 * n)
        return min(d, 2 * n - d)

    def lo_hi(pos, cell):
        return (L[cell], H[cell]) if pos < n else (-H[cell], -L[cell])

    rows: set = set()

    def dfs(assign, bounds):
        i = len(assign)
        if i == n:
            key: dict = {}
            for p in range(n):
                for q in range(p + 1, n):
                    v = (q - p, assign[p], assign[q])
                    if v not in A:
                        return
                    key[var[v]] = key.get(var[v], 0) + 1
            rows.add(tuple(sorted(key.items())))
            if len(rows) > max_rows:
                raise MemoryError("too many distinct rows; coarsen --mesh")
            return
        for cell in range(N):
            lo, hi = lo_hi(i, cell)
            lo2, hi2 = lo_hi(i + n, cell)
            nb = bounds + [(i, lo, hi), (i + n, lo2, hi2)]
            ok = True
            for (p, l1, h1) in nb[-2:]:
                for (q, l2, h2) in nb:
                    if p != q:
                        d = cyc(p, q)
                        if l2 - h1 >= d - 1e-12 or l1 - h2 >= d - 1e-12:
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                dfs(assign + [cell], nb)

    dfs([], [])
    r_i, c_i, vals = [], [], []
    for r, row in enumerate(rows):
        for col, v in row:
            r_i.append(r)
            c_i.append(col)
            vals.append(v)
    M = coo_matrix((vals, (r_i, c_i)), shape=(len(rows), len(reps))).tocsr()
    return M, w


def brackets(M, MT, w, f, y):
    """Certified (lower, upper) bounds on A_n from arbitrary iterates."""
    mf = M @ f
    s = max(1.0, float(mf.max()))
    lo = float(w @ f) / s
    g = MT @ y
    with np.errstate(divide="ignore", invalid="ignore"):
        ratio = np.where(w > 0, w / g, 0.0)
    r = float(np.nanmax(ratio)) if np.all(np.isfinite(ratio)) else math.inf
    hi = float(y.sum()) * max(1.0, r)
    return lo, hi


def pdhg(M, w, iters, check, log, tol):
    """Restarted PDHG on max w.f - ... ; returns best (lo, hi, f, y)."""
    MT = M.T.tocsr()
    absM = abs(M)
    # Pock-Chambolle diagonal preconditioning (alpha = 1)
    tau = 1.0 / np.maximum(np.asarray(absM.sum(axis=0)).ravel(), 1e-12)
    sig = 1.0 / np.maximum(np.asarray(absM.sum(axis=1)).ravel(), 1e-12)
    f = np.zeros(M.shape[1])
    y = np.ones(M.shape[0]) * 0.0
    fa, ya, cnt = f.copy(), y.copy(), 0
    best = (-math.inf, math.inf)
    last_gap = math.inf
    for it in range(1, iters + 1):
        fn = np.maximum(0.0, f + tau * (w - MT @ y))
        fb = 2 * fn - f
        y = np.maximum(0.0, y + sig * (M @ fb - 1.0))
        f = fn
        fa += f
        ya += y
        cnt += 1
        if it % check == 0:
            fm, ym = fa / (cnt + 1), ya / (cnt + 1)
            lo, hi = brackets(M, MT, w, fm, ym)
            lo2, hi2 = brackets(M, MT, w, f, y)
            lo, hi = max(lo, lo2), min(hi, hi2)
            best = (max(best[0], lo), min(best[1], hi))
            gap = best[1] - best[0]
            log(it, best[0], best[1])
            if gap < tol * max(1.0, abs(best[0])):
                break
            if gap < 0.5 * last_gap:  # restart to the averaged point
                f, y = fm.copy(), ym.copy()
                fa, ya, cnt = f.copy(), y.copy(), 0
                last_gap = gap
    return best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("--mesh", type=float, default=0.5)
    ap.add_argument("--grid", choices=["uniform", "explicit4"], default="uniform")
    ap.add_argument("--max-rows", type=int, default=400000)
    ap.add_argument("--iters", type=int, default=20000)
    ap.add_argument("--check", type=int, default=500)
    ap.add_argument("--tol", type=float, default=1e-5)
    ap.add_argument("--out", default=str(ROOT / "benchmarks/saddle_point.jsonl"))
    a = ap.parse_args()
    t0 = time.time()
    M, w = build_lp(a.n, a.grid, a.mesh, a.max_rows)
    print(f"n={a.n} rows={M.shape[0]} orbits={M.shape[1]} nnz={M.nnz} "
          f"build={time.time()-t0:.1f}s", flush=True)
    sc = (math.pi / a.n) ** 2

    def log(it, lo, hi):
        print(f"it={it} bound in [{sc*lo:.6f}, {sc*hi:.6f}] gap={sc*(hi-lo):.2e}", flush=True)

    lo, hi = pdhg(M, w, a.iters, a.check, log, a.tol)
    rec = {"n": a.n, "mesh": a.mesh, "grid": a.grid, "rows": M.shape[0],
           "orbits": M.shape[1], "lower": sc * lo, "upper": sc * hi,
           "zust_n4": ZUST_N4, "beats_zust_n4": bool(sc * lo > ZUST_N4 + 1e-9),
           "seconds": time.time() - t0}
    with open(a.out, "a") as fh:
        fh.write(json.dumps(rec) + "\n")
    print(json.dumps(rec))


if __name__ == "__main__":
    sys.exit(main())
