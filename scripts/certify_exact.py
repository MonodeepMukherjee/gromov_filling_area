#!/usr/bin/env python3
"""Proof-carrying numerics: exact rational certificates for the Zust l_inf^n LP.

Pipeline (one instance of `scripts/zust_linf_lp.py`, Zust arXiv:2610.29593 Sect. 5):
  1. rebuild the LP in exact `Fraction` arithmetic: cell areas of cell x cell inside
     R_k = {|s-t| <= k, |s+t| <= n-k}, symmetry orbits, objective weights
     w_o = sum (n-k) * area, and every distinct row of the box enumeration;
  2. solve with HiGHS (floats);
  3. rationalise the primal x (limit_denominator), clip to >= 0, rescale by the exact max
     row sum so that every row is <= 1 exactly  ->  A_n >= V (the Fill lower bound side);
  4. rationalise the dual y >= 0, repair every column deficit exactly  ->  A_n <= U;
  5. re-verify both certificates in exact arithmetic and emit
     GromovFillingArea/Certified<Name>.lean, whose checks run by `decide +kernel` on
     natural-number data against the generic lemmas of `GromovFillingArea.CertifiedLP`.

Filter: the default `--filter strict` keeps a box unless a difference constraint is violated
*strictly* (a superset of the float script's `>= d - 1e-12` rule, hence more rows, hence
a more conservative primal bound).  Run under the watchdog, e.g.
    python3 scripts/memguard.py --max-gb 1 -- .venv/bin/python3 scripts/certify_exact.py \
        --n 6 --mesh 1/2 --name ZustN6M05
"""
from __future__ import annotations

import argparse
import math
import os
import pickle
import sys
import time
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


# ---------------------------------------------------------------- exact geometry
def clip(poly, a, b, c):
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
    s = Fr(0)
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
            return Fr(0)
    return area(poly)


# ---------------------------------------------------------------- LP construction
def build_lp(n, mesh, strict=True, max_rows=400000):
    N = int(Fr(n) / mesh)
    assert N * mesh == n, "mesh must divide n"
    t = [Fr(-n, 2) + mesh * m for m in range(N + 1)]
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

    # integer-scaled copy of the grid (exact: every grid point times s is an integer)
    s = 2 * mesh.denominator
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


# ---------------------------------------------------------------- certificates
def row_val(row, x):
    return sum(c * x[j] for j, c in row)


def rationalise_primal(lp, xf, dens=(1, 2, 4, 8, 12, 24, 48, 120, 720, 5040, 10 ** 6)):
    """Best exactly-feasible rational primal among a ladder of denominators."""
    best = None
    for D in dens:
        x = [max(Fr(0), Fr(v).limit_denominator(D)) for v in xf]
        s = max(row_val(r, x) for r in lp["rows"])
        if s > 1:
            x = [v / s for v in x]
        V = sum(wi * xi for wi, xi in zip(lp["w"], x))
        if best is None or V > best[0]:
            best = (V, x)
    return best


def rationalise_dual(lp, yf, dens=(1, 2, 4, 8, 12, 24, 48, 120, 720, 5040, 10 ** 6)):
    """Best exactly-repaired dual (y >= 0, M^T y >= w) among a ladder of denominators."""
    rows, w = lp["rows"], lp["w"]
    p = len(w)
    cols = [[] for _ in range(p)]
    for r, row in enumerate(rows):
        for j, c in row:
            cols[j].append((r, c))
    wden = lcm_den(w)
    best = None
    # common denominator K: round y to multiples of 1/K, repair deficits upward in 1/K steps
    for K in sorted({k * m for k in dens if k <= 5040 for m in (1, wden, 16, 9, 25, 49)}):
        y = [Fr(max(0, round(v * K)), K) for v in yf]
        col = [sum(y[r] * c for r, c in cols[j]) for j in range(p)]
        for j in range(p):
            if col[j] < w[j]:
                r, c = max(cols[j], key=lambda rc: (rc[1], -len(rows[rc[0]])))
                delta = Fr(math.ceil((w[j] - col[j]) / c * K), K)
                y[r] += delta
                for jj, cc in rows[r]:
                    col[jj] += delta * cc
        assert all(col[j] >= w[j] for j in range(p))
        U = sum(y)
        if best is None or (U, K) < (best[0], best[2]):
            best = (U, y, K)
    return best[0], best[1]


def exact_dual(lp, x, yf, tol=1e-9):
    """Complementary slackness: solve M[S,J]^T y = w_J exactly (S = float dual support,
    J = columns with x_j > 0); free variables are fixed to rounded float values.
    Returns (U, y) or None if the solution is not dual feasible."""
    rows, w = lp["rows"], lp["w"]
    p = len(w)
    S = [r for r in range(len(rows)) if yf[r] > tol]
    colf = [0.0] * p
    for r in S:
        for j, c in rows[r]:
            colf[j] += yf[r] * c
    # dual-tight columns (superset of the primal support; includes degenerate ones)
    J = [j for j in range(p) if x[j] > 0 or abs(colf[j] - float(w[j])) < 1e-7]
    pos = {r: k for k, r in enumerate(S)}
    m = len(S)
    A = [[Fr(0)] * m + [w[j]] for j in J]
    jrow = {j: i for i, j in enumerate(J)}
    for r in S:
        for j, c in rows[r]:
            if j in jrow:
                A[jrow[j]][pos[r]] += c
    # Gauss-Jordan elimination
    piv_cols, rk = [], 0
    for col in range(m):
        piv = next((i for i in range(rk, len(A)) if A[i][col] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = 1 / A[rk][col]
        A[rk] = [v * inv for v in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][col] != 0:
                f = A[i][col]
                A[i] = [a - f * b for a, b in zip(A[i], A[rk])]
        piv_cols.append(col)
        rk += 1
        if rk == len(A):
            break
    if any(A[i][m] != 0 for i in range(rk, len(A))):
        return None  # inconsistent
    free = [c for c in range(m) if c not in piv_cols]
    ys = [Fr(0)] * m
    for c in free:
        ys[c] = max(Fr(0), Fr(yf[S[c]]).limit_denominator(1000))
    for i, c in enumerate(piv_cols):
        ys[c] = A[i][m] - sum(A[i][f] * ys[f] for f in free)
    if any(v < 0 for v in ys):
        return None
    y = [Fr(0)] * len(rows)
    for k, r in enumerate(S):
        y[r] = ys[k]
    col = [Fr(0)] * p
    for r in S:
        for j, c in rows[r]:
            col[j] += y[r] * c
    if any(col[j] < w[j] for j in range(p)):
        return None
    return sum(y), y


def lcm_den(xs):
    D = 1
    for v in xs:
        D = D * v.denominator // math.gcd(D, v.denominator)
    return D


# ---------------------------------------------------------------- Lean emission
def wrap(items, indent="  ", width=98):
    lines, cur = [], indent
    for it in items:
        piece = it + ", "
        if len(cur) + len(piece) > width:
            lines.append(cur.rstrip())
            cur = indent
        cur += piece
    lines.append(cur.rstrip().rstrip(","))
    return "\n".join(lines)


def emit_lean(lp, mesh, V, x, U, y, name, filt):
    n = lp["n"]
    D = lcm_den(x)
    g = [int(v * D) for v in x]
    Dw = lcm_den(lp["w"])
    W = [int(v * Dw) for v in lp["w"]]
    support = [r for r in range(len(y)) if y[r] != 0]
    Dy = lcm_den([y[r] for r in support])
    rows_s = [lp["rows"][r] for r in support]
    Y = [int(y[r] * Dy) for r in support]
    p = len(W)
    gnum = sum(wi * gi for wi, gi in zip(W, g))
    assert Fr(gnum, D * Dw) == V and Fr(sum(Y), Dy) == U

    def decode_row(x):  # mirror of `CertifiedLP.decodeChunk 16 x []`
        out = []
        for _ in range(16):
            if x == 0:
                break
            d = x % 2 ** 24
            out.append((d >> 8, d % 256))
            x >>= 24
        return out

    def pack_rows(rs):
        toks = []
        for row in rs:
            assert all(j < 2 ** 16 and 0 < c < 256 for j, c in row)
            chunks = []
            for s in range(0, len(row), 13):
                val = 0
                for i, (j, c) in enumerate(row[s:s + 13]):
                    val |= (j * 256 + c) << (24 * i)
                chunks.append(val)
            assert [e for ch in chunks for e in decode_row(ch)] == list(row)
            t = [hex(ch) for ch in chunks]
            t[0] = "[" + t[0]
            t[-1] = t[-1] + "]"
            toks += t
        return toks

    gw = max(1, max(g).bit_length())
    gk = max(1, 312 // gw)
    g_chunks = []
    for s in range(0, p, gk):
        val = 0
        for i, v in enumerate(g[s:s + gk]):
            val |= v << (gw * i)
        g_chunks.append(hex(val))
    mod = f"GromovFillingArea.Certified{name}"
    V_s = f"{V.numerator}" if V.denominator == 1 else f"{V.numerator} / {V.denominator}"
    U_s = f"{U.numerator}" if U.denominator == 1 else f"{U.numerator} / {U.denominator}"
    exact = V == U
    dec = (Fr(math.pi) / n) ** 2 * V  # used only to pick a safe decimal below the bound
    lo = Fr(math.floor(float(dec) * 1000 - 1), 1000)
    out = []
    A = out.append
    A("/-\nCopyright (c) 2026 Monodeep. All rights reserved.\n"
      "Released under Apache 2.0 license as described in the file LICENSE.\n"
      "Authors: Monodeep\n-/")
    A("module\n\npublic import GromovFillingArea.CertifiedLP\n"
      "public import Mathlib.Analysis.Real.Pi.Bounds\n")
    A(f"""/-!
# Certified Züst `ℓ∞^{n}` LP, uniform mesh `{mesh}` (generated by `scripts/certify_exact.py`)

Finite LP of Züst (arXiv:2610.29593, Sect. 5) for `n = {n}`: piecewise-constant `f_k` on the
uniform grid of `[-n/2, n/2]` with mesh `{mesh}` ({lp['N']} cells, {lp['nvars']} nonzero cells,
{p} symmetry orbits), objective `∑ (n-k) ∫_(R_k) f_k = (∑ W_o f_o) / {Dw}`, one constraint
`∑_(i<j) f_(j-i)(cell_i, cell_j) ≤ 1` for each of the {len(lp['rows'])} distinct rows of the
{lp['boxes']} admissible boxes ({filt} difference-constraint filter).

* `primal_feasible`, `primal_value`: an explicit rational `f ≥ 0` (denominator {D}) satisfies
  every row and has objective `{V_s}`, so `A_{n} ≥ {V_s}`.
* `dual_bound`: a nonnegative dual on {len(support)} rows (denominator {Dy}) shows every feasible
  `f` has objective `≤ {U_s}`.
* `lpValue_isGreatest`{'' if exact else ' (only if primal = dual)'}: the LP value is exactly
  `{V_s}`.
* `fill_bound`: `{lo} < (π/{n})² · {V_s}`, the resulting calibration lower bound.

All checks are kernel `decide` on natural numbers.  Python (exact `Fraction`s) produced the
rows, cell areas and orbit weights; their derivation from the continuous problem and Züst's
reduction `Fill ≥ (π/n)² A_n` are not formalized here.
-/
""")
    A("@[expose] public section\n")
    A(f"namespace Certified{name}\n\nopen CertifiedLP\n")
    A(f"/-- Number of symmetry-orbit variables. -/\ndef p : ℕ := {p}\n")
    A(f"/-! All {len(lp['rows'])} distinct box rows, each packed as hex chunks of base-`2^24`\n"
      "digits `orbit * 256 + multiplicity` (decoded by `decodeRow`). -/\n")
    sset = set(support)
    rest = [lp["rows"][r] for r in range(len(lp["rows"])) if r not in sset]
    A("/-- Dual support rows (listed first among the rows). -/\n"
      "def dualPacked : List (List ℕ) := [")
    A(wrap(pack_rows(rows_s), width=99))
    A("]\n")
    blocks = [rest[s:s + 400] for s in range(0, len(rest), 400)] or [[]]
    for b, blk in enumerate(blocks):  # small literals: big ones hit maxRecDepth
        A(f"/-- Remaining rows, block {b}. -/\ndef rowsPacked{b} : List (List ℕ) := [")
        A(wrap(pack_rows(blk), width=99))
        A("]\n")
    A("/-- Remaining packed rows. -/\ndef restPacked : List (List ℕ) :=")
    A("  rowsPacked0" + "".join(f"\n    ++ rowsPacked{b}" for b in range(1, len(blocks)))
      + "\n")
    A("/-- All packed rows: dual support first. -/\n"
      "def rowsPacked : List (List ℕ) := dualPacked ++ restPacked\n")
    A("/-- Constraint rows `(orbit, multiplicity)`. -/")
    A("def rows : List Row := rowsPacked.map decodeRow\n")
    A(f"/-- Objective `(orbit, W_o)`; the true weight is `W_o / {Dw}`. -/")
    A("def obj : Row := [")
    A(wrap([f"({j}, {W[j]})" for j in range(p)]))
    A("]\n")
    A(f"/-- Objective denominator. -/\ndef Dw : ℕ := {Dw}\n")
    A(f"/-- Primal numerators packed {gk} per chunk in {gw}-bit digits. -/\n"
      "def gChunks : List ℕ := [")
    A(wrap(g_chunks, width=99))
    A("]\n")
    A(f"/-- Primal numerators: `f_o = g o / {D}`. -/\n"
      f"def g (o : ℕ) : ℕ :=\n  unpack {gw} {2 ** gw} (nth gChunks (Nat.div o {gk})) (Nat.mod o {gk})\n")
    A(f"/-- Primal denominator. -/\ndef D : ℕ := {D}\n")
    A("/-- Dual support rows. -/\n"
      "def dualRows : List Row := dualPacked.map decodeRow\n")
    A(f"/-- Dual numerators on `dualRows`: `y = Y / {Dy}`. -/\ndef Y : List ℕ := [")
    A(wrap([str(v) for v in Y]))
    A("]\n")
    A(f"/-- Dual denominator. -/\ndef Dy : ℕ := {Dy}\n")
    comb = [(j, yv * c) for row, yv in zip(rows_s, Y) for j, c in row]
    cblocks = [comb[s:s + 300] for s in range(0, len(comb), 300)] or [[]]
    for b, blk in enumerate(cblocks):
        A(f"/-- Dual combination, block {b}. -/\ndef comb{b} : Row := [")
        A(wrap([f"({j}, {v})" for j, v in blk]))
        A("]\n")
    A("/-- The dual combination `∑ y_r · r` (unaggregated). -/\ndef comb : Row :=")
    A("  comb0" + "".join(f"\n    ++ comb{b}" for b in range(1, len(cblocks))) + "\n")
    A(f"""/-- The primal certificate satisfies every row. -/
theorem primal_check : rows.all (fun r => Nat.ble (natEval r g) D) = true := by decide +kernel

/-- The dual support rows are rows of the LP (they are listed first). -/
theorem dualRows_sub : ∀ r ∈ dualRows, r ∈ rows := by
  intro r hr
  unfold rows rowsPacked
  rw [List.map_append]
  exact List.mem_append_left _ hr

theorem comb_eq : combineR dualRows Y = comb := by decide +kernel

theorem obj_cols : obj.all (fun x => Nat.blt x.1 p) = true := by decide +kernel

theorem comb_cols : comb.all (fun x => Nat.blt x.1 p) = true := by decide +kernel

theorem col_check : (List.range p).all (fun j =>
    Nat.ble (Nat.mul (coef obj j) Dy) (Nat.mul (coef comb j) Dw)) = true := by
  decide +kernel

theorem obj_num : natEval obj g = {gnum} := by decide +kernel

theorem dual_num : ysum dualRows Y = {sum(Y)} := by decide +kernel

/-- The explicit primal point. -/
noncomputable def fStar : ℕ → ℝ := natVec g D

theorem primal_feasible : Feasible rows fStar :=
  feasible_natVec (by decide) primal_check

theorem primal_value : eval obj fStar / Dw = ({V_s} : ℝ) := by
  rw [fStar, eval_natVec, obj_num]
  norm_num [Dw, D]

/-- Weak duality: every feasible point has objective at most `{U_s}`. -/
theorem dual_bound (f : ℕ → ℝ) (hf : Feasible rows f) :
    eval obj f / Dw ≤ ({U_s} : ℝ) := by
  have h := CertifiedLP.dual_bound' (rows := rows) (obj := obj) (sub := dualRows) (y := Y)
    (p := p) (Dy := Dy) (Dw := Dw) (by decide) (by decide) dualRows_sub comb_eq obj_cols
    comb_cols col_check f hf
  rw [dual_num] at h
  refine h.trans_eq ?_
  norm_num [Dy]
""")
    if exact:
        A(f"""/-- The LP value is exactly `{V_s}`. -/
theorem lpValue_isGreatest :
    IsGreatest {{v : ℝ | ∃ f, Feasible rows f ∧ v = eval obj f / Dw}} ({V_s} : ℝ) :=
  ⟨⟨fStar, primal_feasible, primal_value.symm⟩, by
    rintro v ⟨f, hf, rfl⟩
    exact dual_bound f hf⟩
""")
    A(f"""/-- The calibration lower bound carried by the certified primal value. -/
theorem fill_bound : ({lo.numerator} / {lo.denominator} : ℝ) < (Real.pi / {n}) ^ 2 * ({V_s}) := by
  have h := Real.pi_gt_d6
  nlinarith [h]

end Certified{name}
""")
    path = os.path.join(ROOT, "GromovFillingArea", f"Certified{name}.lean")
    text = "\n".join(out)
    long = [ln for ln in text.splitlines() if len(ln) >= 100]
    assert not long, f"line too long: {long[0]!r}"
    with open(path, "w") as fh:
        fh.write(text)
    return path, mod, lo, D, Dy, len(support)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--mesh", type=Fr, default=Fr(1, 2))
    ap.add_argument("--filter", choices=["strict", "weak"], default="strict")
    ap.add_argument("--name", required=True)
    ap.add_argument("--max-rows", type=int, default=400000)
    a = ap.parse_args()
    t0 = time.time()
    cache = os.path.join(ROOT, "build", "certify_cache",
                         f"zust_n{a.n}_m{a.mesh.numerator}_{a.mesh.denominator}_{a.filter}.pkl")
    if os.path.exists(cache):
        with open(cache, "rb") as fh:
            lp = pickle.load(fh)
    else:
        lp = build_lp(a.n, a.mesh, strict=a.filter == "strict", max_rows=a.max_rows)
        os.makedirs(os.path.dirname(cache), exist_ok=True)
        with open(cache, "wb") as fh:
            pickle.dump(lp, fh)
    rows, w = lp["rows"], lp["w"]
    print(f"n={a.n} mesh={a.mesh} cells={lp['N']} vars={lp['nvars']} orbits={len(w)} "
          f"boxes={lp['boxes']} rows={len(rows)} ({time.time()-t0:.1f}s)", flush=True)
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
    print(f"HiGHS A_n={-res.fun:.9f}", flush=True)
    V, x = rationalise_primal(lp, res.x)
    yf = -res.ineqlin.marginals
    U, y = rationalise_dual(lp, yf)
    if U != V:
        ex = exact_dual(lp, x, yf)
        if ex is not None and ex[0] < U:
            U, y = ex
            print("dual: exact complementary-slackness solve", flush=True)
    # independent exact re-verification
    assert all(v >= 0 for v in x) and all(row_val(r, x) <= 1 for r in rows)
    assert all(v >= 0 for v in y)
    colsum = [Fr(0)] * len(w)
    for r, row in enumerate(rows):
        for j, cc in row:
            colsum[j] += y[r] * cc
    assert all(colsum[j] >= w[j] for j in range(len(w)))
    print(f"exact: {V} <= A_n <= {U}  (gap {float(U - V):.3g})", flush=True)
    path, mod, lo, D, Dy, ns = emit_lean(lp, a.mesh, V, x, U, y, a.name, a.filter)
    print(f"bound: (pi/{a.n})^2 * {V} = {float((Fr(math.pi) / a.n) ** 2 * V):.6f} > {lo}")
    print(f"wrote {path} (module {mod}; D={D}, Dy={Dy}, dual support {ns})")


if __name__ == "__main__":
    sys.exit(main())
