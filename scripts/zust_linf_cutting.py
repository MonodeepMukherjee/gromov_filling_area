#!/usr/bin/env python3
"""Cutting-plane version of zust_linf_lp.py (no full box enumeration).

Same LP (Zust, arXiv:2610.29593 Sect. 5): maximise sum (n-k) int f_k s.t. every admissible
box (cell tuple passing the safe relaxed filter) has sum_{i<j} f_{j-i}(cell_i, cell_j) <= 1.
Rows are generated lazily: solve a restricted LP, find the most violated box by
branch-and-bound DFS, add it, repeat.  The restricted optimum is an UPPER bound on the full
LP; the value is a valid calibration lower bound only once no violated box remains
(final line prints 'CERTIFIED').  Run under scripts/memguard.py.
"""
import argparse, math, sys, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from zust_linf_lp import cell_area, make_grid


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("--mesh", type=float, default=0.25)
    ap.add_argument("--tol", type=float, default=1e-6)
    ap.add_argument("--batch", type=int, default=40)
    ap.add_argument("--max-iter", type=int, default=2000)
    a = ap.parse_args()
    n = a.n
    t = make_grid(n, "uniform", a.mesh)
    N = len(t) - 1
    cells = [(t[i], t[i + 1]) for i in range(N)]
    bar = lambda i: N - 1 - i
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
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    def union(x, y):
        if x in A and y in A:
            parent[find(x)] = find(y)
    for (k, i, j) in list(A):
        union((k, i, j), (k, j, i)); union((k, i, j), (k, bar(i), bar(j)))
        union((k, i, j), (n - k, j, bar(i)))
    reps = sorted({find(v) for v in A}); idx = {r: m for m, r in enumerate(reps)}
    var = {v: idx[find(v)] for v in A}
    c = np.zeros(len(reps))
    for v, ar in A.items():
        c[var[v]] -= (n - v[0]) * ar
    print(f"n={n} cells={N} vars={len(A)} orbits={len(reps)}", flush=True)
    L = [x[0] for x in cells]; H = [x[1] for x in cells]
    cyc = lambda i, j: min(abs(i - j) % (2 * n), 2 * n - abs(i - j) % (2 * n))
    lo_hi = lambda pos, cell: (L[cell], H[cell]) if pos < n else (-H[cell], -L[cell])

    def separate(f, want):
        """Return up to `want` boxes with sum f > 1+tol (best first), via B&B."""
        fk = np.zeros(len(reps))
        fmax = [0.0] * (n + 1)  # best single-pair value at gap k
        for v, m in var.items():
            fmax[v[0]] = max(fmax[v[0]], f[m])
        found = []
        best = [1 + a.tol]
        def rem_bound(i):  # optimistic value of pairs involving nodes >= i
            return sum(fmax[q - p] for p in range(n) for q in range(p + 1, n) if q >= i)
        rb = [rem_bound(i) for i in range(n + 1)]
        def dfs(assign, bounds, val):
            i = len(assign)
            if i == n:
                if val <= 1 + a.tol:
                    return
                found.append((val, tuple(assign)))
                if len(found) > 20 * want:
                    found.sort(reverse=True); del found[want:]
                    best[0] = max(best[0], found[-1][0]) if len(found) >= want else best[0]
                return
            if val + rb[i] <= best[0]:
                return
            for cell in range(N):
                lo, hi = lo_hi(i, cell); lo2, hi2 = lo_hi(i + n, cell)
                nb = bounds + [(i, lo, hi), (i + n, lo2, hi2)]
                ok = True
                for (p, l1, h1) in nb[-2:]:
                    for (q, l2, h2) in nb:
                        if p != q:
                            d = cyc(p, q)
                            if l2 - h1 >= d - 1e-12 or l1 - h2 >= d - 1e-12:
                                ok = False; break
                    if not ok: break
                if not ok: continue
                add = 0.0
                for p in range(i):
                    v = (i - p, assign[p], cell)
                    if v not in A: ok = False; break
                    add += f[var[v]]
                if ok:
                    dfs(assign + [cell], nb, val + add)
        dfs([], [], 0.0)
        found.sort(reverse=True)
        return found[:want]

    def row_of(box):
        key = {}
        for p in range(n):
            for q in range(p + 1, n):
                m = var[(q - p, box[p], box[q])]; key[m] = key.get(m, 0) + 1
        return tuple(sorted(key.items()))

    rows = {}
    # seed: a few boxes from f = uniform small positive vector
    f = np.ones(len(reps))
    t0 = time.time(); An = None
    for it in range(a.max_iter):
        viol = separate(f, a.batch)
        if not viol:
            print(f"CERTIFIED A_n={An:.6f} bound={(math.pi/n)**2*An:.6f} rows={len(rows)} "
                  f"({time.time()-t0:.0f}s)", flush=True)
            return
        for _, box in viol:
            rows[row_of(box)] = 1
        keys = list(rows)
        r_i, c_i, vals = [], [], []
        for r, row in enumerate(keys):
            for col, v in row:
                r_i.append(r); c_i.append(col); vals.append(v)
        M = coo_matrix((vals, (r_i, c_i)), shape=(len(keys), len(reps))).tocsr()
        res = linprog(c, A_ub=M, b_ub=np.ones(len(keys)), bounds=(0, 1), method="highs")
        f = res.x; An = -res.fun
        print(f"it={it} rows={len(keys)} maxviol={viol[0][0]:.4f} "
              f"upper A_n={An:.6f} bound<={(math.pi/n)**2*An:.6f} ({time.time()-t0:.0f}s)",
              flush=True)
    print("NOT CERTIFIED (max-iter)")

if __name__ == "__main__":
    main()
