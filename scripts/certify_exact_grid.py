#!/usr/bin/env python3
"""Exact rational certificates for the Zust l_inf^n LP on a NON-UNIFORM symmetric grid.

Extends `scripts/certify_exact.py` (which needs a uniform mesh) to an arbitrary symmetric
breakpoint list t_0 = -n/2 < t_1 < ... < t_N = n/2, e.g. Zust's explicit n = 4 grid
{-2, -6/5, -4/5, 4/5, 6/5, 2} whose LP value is 44/5, i.e. Fill >= (pi/4)^2 * 44/5 = 11 pi^2/20.

Filter (`--filter weak`, default here): a box is pruned when some difference constraint
|x_p - x_q| <= d fails with gap >= d.  This is sound for OPEN cells (for x in the open cells,
x_q - x_p > l_q - h_p >= d), and the LP constraint only has to hold almost everywhere, so the
weak filter gives a valid finite LP (`CertifiedBoxWalk`/`CertifiedZustFast*` prove this
open-cell soundness in Lean for uniform grids).  `--filter strict` keeps touching boxes too.

    python3 scripts/memguard.py --max-gb 1 -- .venv/bin/python3 scripts/certify_exact_grid.py \
        --n 4 --grid=-2,-6/5,-4/5,4/5,6/5,2 --name ZustN4Explicit
"""
from __future__ import annotations

import argparse
import math
import os
import sys
import textwrap
import time
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from certify_exact import (  # noqa: E402
    cell_area, emit_lean, exact_dual, lcm_den, rationalise_dual, rationalise_primal, row_val)


def build_lp_grid(n, t, strict=False, max_rows=400000):
    N = len(t) - 1
    assert t[0] == Fr(-n, 2) and t[-1] == Fr(n, 2)
    assert all(t[i] + t[N - i] == 0 for i in range(N + 1)), "grid must be symmetric"
    assert all(t[i] < t[i + 1] for i in range(N))
    cells = [(t[i], t[i + 1]) for i in range(N)]
    bar = lambda i: N - 1 - i
    A = {}
    for k in range(1, n):
        for i in range(N):
            for j in range(N):
                v = cell_area(n, k, *cells[i], *cells[j])
                if v > 0:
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

    for (k, i, j) in list(A):
        union((k, i, j), (k, j, i))
        union((k, i, j), (k, bar(i), bar(j)))
        union((k, i, j), (n - k, j, bar(i)))
    reps = sorted({find(v) for v in A})
    idx = {r: m for m, r in enumerate(reps)}
    var = {v: idx[find(v)] for v in A}
    w = [Fr(0)] * len(reps)
    for v, ar in A.items():
        w[var[v]] += (n - v[0]) * ar

    s = 2 * lcm_den(t)
    L = [int(c[0] * s) for c in cells]
    H = [int(c[1] * s) for c in cells]

    def cyc(i, j):
        d = abs(i - j) % (2 * n)
        return min(d, 2 * n - d) * s

    def lo_hi(pos, cell):
        return (L[cell], H[cell]) if pos < n else (-H[cell], -L[cell])

    def bad(gap, d):
        return gap > d if strict else gap >= d

    rows = set()
    count = [0]

    def dfs(assign, bounds):
        i = len(assign)
        if i == n:
            count[0] += 1
            key = {}
            for p in range(n):
                for q in range(p + 1, n):
                    v = (q - p, assign[p], assign[q])
                    if v not in A:
                        return
                    key[var[v]] = key.get(var[v], 0) + 1
            rows.add(tuple(sorted(key.items())))
            if len(rows) > max_rows:
                raise MemoryError("too many distinct rows")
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
                        if bad(l2 - h1, d) or bad(l1 - h2, d):
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                dfs(assign + [cell], nb)

    dfs([], [])
    return dict(n=n, N=N, w=w, rows=sorted(rows), boxes=count[0], nvars=len(A))


def solve(lp):
    rows, w = lp["rows"], lp["w"]
    r_i, c_i, vals = [], [], []
    for r, row in enumerate(rows):
        for j, c in row:
            r_i.append(r)
            c_i.append(j)
            vals.append(c)
    M = coo_matrix((vals, (r_i, c_i)), shape=(len(rows), len(w))).tocsr()
    c = -np.array([float(v) for v in w])
    res = linprog(c, A_ub=M, b_ub=np.ones(len(rows)), bounds=(0, None), method="highs")
    assert res.status == 0, res.message
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--grid", required=True, help="comma-separated breakpoints (Fractions)")
    ap.add_argument("--filter", choices=["strict", "weak"], default="weak")
    ap.add_argument("--name", default=None, help="emit GromovFillingArea/Certified<name>.lean")
    ap.add_argument("--max-rows", type=int, default=400000)
    a = ap.parse_args()
    t = [Fr(v) for v in a.grid.split(",")]
    t0 = time.time()
    lp = build_lp_grid(a.n, t, strict=a.filter == "strict", max_rows=a.max_rows)
    rows, w = lp["rows"], lp["w"]
    print(f"n={a.n} grid={a.grid} cells={lp['N']} vars={lp['nvars']} orbits={len(w)} "
          f"boxes={lp['boxes']} rows={len(rows)} ({time.time()-t0:.1f}s)", flush=True)
    res = solve(lp)
    print(f"HiGHS A_n={-res.fun:.9f} bound={(math.pi / a.n) ** 2 * -res.fun:.6f}", flush=True)
    if a.name is None:
        return
    V, x = rationalise_primal(lp, res.x)
    yf = -res.ineqlin.marginals
    U, y = rationalise_dual(lp, yf)
    if U != V:
        ex = exact_dual(lp, x, yf)
        if ex is not None and ex[0] < U:
            U, y = ex
            print("dual: exact complementary-slackness solve", flush=True)
    assert all(v >= 0 for v in x) and all(row_val(r, x) <= 1 for r in rows)
    assert all(v >= 0 for v in y)
    colsum = [Fr(0)] * len(w)
    for r, row in enumerate(rows):
        for j, cc in row:
            colsum[j] += y[r] * cc
    assert all(colsum[j] >= w[j] for j in range(len(w)))
    print(f"exact: {V} <= A_n <= {U}  (gap {float(U - V):.3g})", flush=True)
    gtxt = "\n".join(textwrap.wrap(", ".join(str(v) for v in t), 90))
    path, mod, lo, D, Dy, ns = emit_lean(lp, "GRIDMARK", V, x, U, y, a.name, a.filter)
    with open(path) as fh:
        text = fh.read()
    text = text.replace("uniform mesh `GRIDMARK`", "explicit grid")
    text = text.replace(
        "piecewise-constant `f_k` on the\nuniform grid of `[-n/2, n/2]` with mesh `GRIDMARK`",
        f"piecewise-constant `f_k` on the\ngrid `{gtxt}`\nof `[-n/2, n/2]`")
    assert "GRIDMARK" not in text, "header patch failed"
    text = text.replace("generated by `scripts/certify_exact.py`",
                        "generated by `scripts/certify_exact_grid.py`")
    c = V / a.n ** 2
    c_s = f"{c.numerator}" if c.denominator == 1 else f"{c.numerator} / {c.denominator}"
    V_s = f"{V.numerator}" if V.denominator == 1 else f"{V.numerator} / {V.denominator}"
    extra = (f"/-- Closed form of the certified calibration value. -/\n"
             f"theorem fill_value_eq : (Real.pi / {a.n}) ^ 2 * ({V_s}) = "
             f"({c_s}) * Real.pi ^ 2 := by\n  ring\n\n")
    text = text.replace(f"end Certified{a.name}\n", extra + f"end Certified{a.name}\n")
    long = [ln for ln in text.splitlines() if len(ln) >= 100]
    assert not long, f"line too long: {long[0]!r}"
    with open(path, "w") as fh:
        fh.write(text)
    print(f"bound: (pi/{a.n})^2 * {V} = {float((Fr(math.pi) / a.n) ** 2 * V):.6f} > {lo}")
    print(f"wrote {path} (module {mod}; D={D}, Dy={Dy}, dual support {ns})")


if __name__ == "__main__":
    sys.exit(main())
