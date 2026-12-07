#!/usr/bin/env python3
"""Kernel-enumerated primal certificate for the Zust l_inf^n LP (no trusted row list).

`scripts/certify_exact.py` checks the primal against a Python-generated list of LP rows, so
completeness of the box enumeration and safety of the box filter stay outside the kernel.
This script instead emits `GromovFillingArea/CertifiedZustBoxes<Name>.lean`, in which

  * the step function F_k(cell_a, cell_b) = G[k][a][b] / D (per cell, not per orbit) is data;
  * the kernel runs a pruned depth-first enumeration over ALL cell tuples (a_0..a_{n-1}),
    pruning by the pairwise difference tests `cc`/`cn` of `GromovFillingArea.CertifiedBoxLP`,
    and checks sum_{i<j} G[j-i][a_i][a_j] <= D at every surviving leaf;
  * a real-analysis proof (generic lemmas in `CertifiedBoxLP`) shows every x in E_n whose
    coordinates lie in cells a_i passes all tests, so the constraint holds on all of E_n;
  * the objective sum_k (n-k) sum_{a,b} area(k,a,b) G[k][a][b] / D is evaluated by the kernel.

Remaining trusted input: the cell-area table (exact `Fraction` polygon clipping).
Usage (under the watchdog):
    python3 scripts/memguard.py --max-gb 1 -- .venv/bin/python3 scripts/certify_zust_boxes.py \
        --n 6 --mesh 1/2 --name N6M05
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

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certify_exact import ROOT, build_lp, cell_area, lcm_den, rationalise_primal, wrap  # noqa


def orbit_map(n, N, mesh):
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
    return A, {v: idx[find(v)] for v in A}


def tests(n, u):
    """Stage tests: for each new position i, list of (j, c, lo, hi)."""
    K = u * n
    st = []
    for i in range(n):
        lst = []
        for j in range(i):
            c = u * (i - j)
            c2 = u * (n - i + j)
            lst.append((j, c, K - c2, K + c2))
        st.append(lst)
    return st


def cc(c, a, b):  # open cells: mirror of CertifiedBoxLP.ccw
    return b <= a + c and a <= b + c


def cn(lo, hi, a, b):  # mirror of CertifiedBoxLP.cnw
    return lo <= a + b + 1 and a + b + 1 <= hi


def open_rows(n, N, u, A, var, max_rows=400000):
    """Distinct LP rows over the open-cell boxes (same pruning as the kernel enumeration)."""
    from array import array
    st = tests(n, u)
    pairs = [(i, j) for j in range(n) for i in range(j)]
    rows = set()
    count = [0]

    def rec(asg):
        i = len(asg)
        if i == n:
            count[0] += 1
            key = {}
            for p, q in pairs:
                o = var[(q - p, asg[p], asg[q])]
                key[o] = key.get(o, 0) + 1
            rows.add(array("H", [v for kv in sorted(key.items()) for v in kv]).tobytes())
            if len(rows) > max_rows:
                raise MemoryError("too many distinct rows")
            return
        for a in range(N):
            if all(cc(c, a, asg[j]) and cn(lo, hi, a, asg[j]) for j, c, lo, hi in st[i]):
                rec(asg + [a])

    rec([])
    out = []
    for b in sorted(rows):
        v = array("H")
        v.frombytes(b)
        out.append(tuple((v[s], v[s + 1]) for s in range(0, len(v), 2)))
    return out, count[0]


def simulate(n, N, st, G, D):
    """Python mirror of the kernel enumeration; returns (leaves, internal, worst)."""
    stats = [0, 0, 0]
    pairs = [(i, j) for j in range(n) for i in range(j)]

    def rec(asg):
        i = len(asg)
        if i == n:
            stats[0] += 1
            s = sum(G[j - i_][asg[i_]][asg[j]] for i_, j in pairs)
            stats[2] = max(stats[2], s)
            return
        for a in range(N):
            stats[1] += 1
            if all(cc(c, a, asg[j]) and cn(lo, hi, a, asg[j]) for j, c, lo, hi in st[i]):
                rec(asg + [a])

    rec([])
    return stats


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--mesh", type=Fr, default=Fr(1, 2))
    ap.add_argument("--name", required=True)
    ap.add_argument("--rows", choices=["strict", "open"], default="strict",
                    help="LP rows for the HiGHS solve if no cache exists (open = kernel boxes)")
    a_ = ap.parse_args()
    n, mesh = a_.n, a_.mesh
    assert mesh.numerator == 1 and (mesh.denominator * n) % 2 == 0
    u = mesh.denominator
    N = n * u
    C = u * n // 2
    t0 = time.time()
    cache = os.path.join(ROOT, "build", "certify_cache",
                         f"zust_n{n}_m{mesh.numerator}_{mesh.denominator}_strict.pkl")
    A, var = orbit_map(n, N, mesh)
    ocache = os.path.join(ROOT, "build", "certify_cache",
                          f"zust_n{n}_m{mesh.numerator}_{mesh.denominator}_open.pkl")
    if os.path.exists(cache):
        with open(cache, "rb") as fh:
            lp = pickle.load(fh)
    elif os.path.exists(ocache) or a_.rows == "open":
        if os.path.exists(ocache):
            with open(ocache, "rb") as fh:
                lp = pickle.load(fh)
        else:
            w = [Fr(0)] * (max(var.values()) + 1)
            for v, ar in A.items():
                w[var[v]] += (n - v[0]) * ar
            rws, boxes = open_rows(n, N, u, A, var)
            lp = dict(n=n, N=N, w=w, rows=rws, boxes=boxes, nvars=len(A))
            os.makedirs(os.path.dirname(ocache), exist_ok=True)
            with open(ocache, "wb") as fh:
                pickle.dump(lp, fh)
        print(f"open rows: boxes={lp['boxes']} rows={len(lp['rows'])} "
              f"({time.time()-t0:.1f}s)", flush=True)
    else:
        lp = build_lp(n, mesh)
    rows, w = lp["rows"], lp["w"]
    r_i, c_i, vals = [], [], []
    for r, row in enumerate(rows):
        for j, c in row:
            r_i.append(r)
            c_i.append(j)
            vals.append(c)
    M = coo_matrix((vals, (r_i, c_i)), shape=(len(rows), len(w))).tocsr()
    res = linprog(-np.array([float(v) for v in w]), A_ub=M, b_ub=np.ones(len(rows)),
                  bounds=(0, None), method="highs")
    assert res.status == 0
    V, x = rationalise_primal(lp, res.x)
    D = lcm_den(x)
    G =[[[0] * N for _ in range(N)] for _ in range(n)]
    Ar = [[[Fr(0)] * N for _ in range(N)] for _ in range(n)]
    for (k, i, j), ar in A.items():
        G[k][i][j] = int(x[var[(k, i, j)]] * D)
        Ar[k][i][j] = ar
    Da = lcm_den([v for v in A.values()])
    AN = [[[int(Ar[k][i][j] * Da) for j in range(N)] for i in range(N)] for k in range(n)]
    objN = sum((n - k) * AN[k][i][j] * G[k][i][j]
               for k in range(1, n) for i in range(N) for j in range(N))
    assert Fr(objN, D * Da) == V, (Fr(objN, D * Da), V)
    st = tests(n, u)
    leaves, internal, worst = simulate(n, N, st, G, D)
    print(f"n={n} mesh={mesh} V={V} D={D} Da={Da} leaves={leaves} internal={internal} "
          f"worst={worst}/{D} ({time.time()-t0:.1f}s)", flush=True)
    assert worst <= D, "primal violates a kernel-enumerated box (zero-area pair?)"
    emit(a_.name, n, mesh, u, N, C, D, Da, G, AN, V, objN, st, leaves)


def emit(name, n, mesh, u, N, C, D, Da, G, AN, V, objN, st, leaves):
    K = 2 * C
    Vs = f"{V.numerator}" if V.denominator == 1 else f"{V.numerator} / {V.denominator}"
    dec = (Fr(math.pi) / n) ** 2 * V
    lo = Fr(math.floor(float(dec) * 1000 - 1), 1000)
    av = [f"a{i}" for i in range(n)]
    out = []
    P = out.append
    P("/-\nCopyright (c) 2026 Monodeep. All rights reserved.\n"
      "Released under Apache 2.0 license as described in the file LICENSE.\n"
      "Authors: Monodeep\n-/")
    P("module\n\npublic import GromovFillingArea.CertifiedBoxLP\n"
      "public import GromovFillingArea.CertifiedLP\n"
      "public import Mathlib.Analysis.Real.Pi.Bounds\n")
    P(f"""/-!
# Züst `ℓ∞^{n}` LP, mesh `{mesh}`: primal certificate with kernel-enumerated boxes

Generated by `scripts/certify_zust_boxes.py`.  Open cells of `[-{n}/2, {n}/2]`:
`cell a = (a/{u} - {C}/{u}, (a+1)/{u} - {C}/{u})`, `a < {N}` (grid points have measure zero).
The step function `F_k(cell a, cell b) = G k a b / {D}` (`1 ≤ k < {n}`) is explicit data.

* `chk_true` (kernel `decide`): a pruned depth-first enumeration over **all** `{N}^{n}` cell
  tuples; at each of the {leaves} surviving leaves `∑_(i<j) G (j-i) a_i a_j ≤ {D}`.
* `box_feasible`: for every `x` with `|x_i - x_(i+1)| ≤ 1`, `|x_{n-1} + x_0| ≤ 1` (the set
  `E_{n}`) with every `x_i` in the open cell `a_i`, `∑_(i<j) F_(j-i)(a_i, a_j) ≤ 1`.  The
  pruning tests are proved sound over `ℝ` (`CertifiedBoxLP.ccw_chain`, `cnw_chain`); no Python
  row list, enumeration or filter is trusted.
* `obj_value`: `∑_k ({n}-k) ∑_(a,b) area_k(a,b) · G k a b / {D} = {Vs}`, with the cell areas
  `area_k(a,b) = |cell a × cell b ∩ R_k|` (`R_k = {{|s-t| ≤ k, |s+t| ≤ {n}-k}}`) given as data
  `AN k a b / {Da}`; this area table is the only remaining Python (exact `Fraction`) input.
* `fill_bound`: `{lo} < (π/{n})² · {Vs}`.

Züst's reduction `Fill ≥ (π/n)² · (objective of any feasible f)` is not formalized here.
-/
""")
    P("@[expose] public section\n")
    P(f"namespace CertifiedZustBoxes{name}\n\nopen CertifiedBoxLP CertifiedLP\n")
    P("/-- Row `i` of a list of rows (`[]` out of range), by structural recursion. -/\n"
      "def nthL : List (List ℕ) → ℕ → List ℕ\n  | [], _ => []\n  | x :: _, 0 => x\n"
      "  | _ :: l, i + 1 => nthL l i\n")
    P("/-- Dot product of two natural lists, raw `Nat` arithmetic. -/\n"
      "def dot : List ℕ → List ℕ → ℕ\n  | x :: xs, y :: ys => Nat.add (Nat.mul x y) (dot xs ys)\n"
      "  | _, _ => 0\n")
    P("/-- Entrywise dot product of two matrices. -/\n"
      "def dot2 : List (List ℕ) → List (List ℕ) → ℕ\n"
      "  | x :: xs, y :: ys => Nat.add (dot x y) (dot2 xs ys)\n  | _, _ => 0\n")
    for k in range(1, n):
        P(f"/-- Primal numerators `G {k} a b` (step `F_{k} = G {k} / {D}`). -/")
        P(f"def G{k} : List (List ℕ) := [")
        P(",\n".join("  [" + ", ".join(str(v) for v in G[k][i]) + "]" for i in range(N)))
        P("]\n")
        P(f"/-- Cell areas `area_{k}(a, b) = AN{k} a b / {Da}` (Python-exact data). -/")
        P(f"def AN{k} : List (List ℕ) := [")
        P(",\n".join("  [" + ", ".join(str(v) for v in AN[k][i]) + "]" for i in range(N)))
        P("]\n")
    P("/-- Primal matrix of `F_k` (numerators). -/\ndef Gm : ℕ → List (List ℕ)")
    for k in range(1, n):
        P(f"  | {k} => G{k}")
    P("  | _ => []\n")
    P(f"/-- Primal numerator `G k a b`; the step function is `G k a b / {D}`. -/\n"
      "def G (k a b : ℕ) : ℕ := nth (nthL (Gm k) a) b\n")
    P(f"/-- Primal denominator. -/\ndef D : ℕ := {D}\n")
    P(f"/-- Area denominator. -/\ndef Da : ℕ := {Da}\n")
    terms = [f"G {j - i} a{i} a{j}" for j in range(n) for i in range(j)]
    expr = terms[-1]
    for tm in reversed(terms[:-1]):
        expr = f"Nat.add ({tm}) ({expr})" if False else f"Nat.add ({tm})\n    ({expr})"
    # keep lines short: build a right-nested chain one term per line
    body = "".join(f"Nat.add ({tm}) <|\n    " for tm in terms[:-1]) + f"{terms[-1]}"
    P(f"/-- The constraint row `∑_(i<j) G (j-i) a_i a_j` of a cell tuple. -/\n"
      f"def rowN ({' '.join(av)} : ℕ) : ℕ :=\n    {body}\n")
    for i in range(1, n):
        conds = []
        for j, c, lo_, hi_ in st[i]:
            conds += [f"ccw {c} a{i} a{j}", f"cnw {lo_} {hi_} a{i} a{j}"]
        P(f"/-- Stage-{i} pruning tests (position {i} against earlier positions). -/")
        P(f"def st{i} ({' '.join(av[:i + 1])} : ℕ) : Bool :=\n  " +
          " &&\n  ".join(conds) + "\n")
    leaf = f"Nat.ble (rowN {' '.join(av)}) {D}"
    for i in range(n - 1, 0, -1):
        inner = leaf if i == n - 1 else f"L{i + 1} {' '.join(av[:i + 1])}"
        P(f"/-- Enumeration level {i}. -/\ndef L{i} ({' '.join(av[:i])} : ℕ) : Bool :=\n"
          f"  allBelow {N} fun a{i} => !st{i} {' '.join(av[:i + 1])} || {inner}\n")
    P(f"/-- The whole enumeration. -/\ndef chk : Bool := allBelow {N} fun a0 => L1 a0\n")
    P("theorem chk_true : chk = true := by decide +kernel\n")
    hyps = "\n    ".join(f"(h{i} : a{i} < {N})" for i in range(n))
    shyps = "\n    ".join(f"(s{i} : st{i} {' '.join(av[:i + 1])} = true)"
                          for i in range(1, n))
    P(f"theorem chk_sound ({' '.join(av)} : ℕ)\n    {hyps}\n    {shyps} :\n"
      f"    rowN {' '.join(av)} ≤ {D} := by")
    P("  have e1 : L1 a0 = true := allBelow_spec chk_true a0 h0")
    for i in range(1, n - 1):
        P(f"  have e{i + 1} : L{i + 1} {' '.join(av[:i + 1])} = true :=\n"
          f"    allBelow_step (s := st{i} {' '.join(av[:i])}) "
          f"(q := L{i + 1} {' '.join(av[:i])}) e{i} h{i} s{i}")
    P(f"  exact Nat.le_of_ble_eq_true (allBelow_step (s := st{n - 1} {' '.join(av[:n - 1])})\n"
      f"    (q := fun a{n - 1} => Nat.ble (rowN {' '.join(av)}) {D}) e{n - 1} h{n - 1} "
      f"s{n - 1})\n")
    NN = n - 1
    P(f"""/-- **Primal feasibility on `E_{n}`**: for `x ∈ E_{n}` with `x_i` in the open cell `a_i`,
the step functions satisfy Züst's constraint `∑_(i<j) F_(j-i)(x_i, x_j) ≤ 1`. -/
theorem box_feasible (x : ℕ → ℝ) (hc : ∀ m, m < {NN} → |x m - x (m + 1)| ≤ 1)
    (hw : |x {NN} + x 0| ≤ 1) (a : ℕ → ℕ) (ha : ∀ i, i ≤ {NN} → a i < {N})
    (hx : ∀ i, i ≤ {NN} → (a i : ℝ) / {u} - ({C} : ℕ) / {u} < x i ∧
      x i < ((a i : ℝ) + 1) / {u} - ({C} : ℕ) / {u}) :
    (rowN {' '.join(f'(a {i})' for i in range(n))} : ℝ) / {D} ≤ 1 := by
  have hc' := scale_chain (N := {NN}) {u} {C} hc
  have hw' := scale_wrap (N := {NN}) {u} {C} hw
  have hX : ∀ i, i ≤ {NN} → (a i : ℝ) < (({u} : ℕ) : ℝ) * x i + (({C} : ℕ) : ℝ) ∧
      (({u} : ℕ) : ℝ) * x i + (({C} : ℕ) : ℝ) < a i + 1 :=
    fun i hi => scaled_cell_open (u := {u}) (by norm_num) (hx i hi)""")
    for i in range(1, n):
        for j, c, lo_, hi_ in st[i]:
            P(f"  have p{i}{j} : ccw {c} (a {i}) (a {j}) = true :=\n"
              f"    ccw_chain hc' hX (i := {i}) (j := {j}) (by norm_num) (by norm_num) "
              f"(by norm_num)")
            P(f"  have q{i}{j} : cnw {lo_} {hi_} (a {i}) (a {j}) = true :=\n"
              f"    cnw_chain (K := 2 * {C}) (c := {u * (n - i + j)}) hc' hw' hX (i := {i})"
              f" (j := {j})\n      (by norm_num) "
              f"(by norm_num)\n      (by norm_num) (by norm_num) (by norm_num)")
        nm = [f"p{i}{j}, q{i}{j}" for j, *_ in st[i]]
        names = ",\n      ".join(", ".join(nm[s:s + 4]) for s in range(0, len(nm), 4))
        P(f"  have s{i} : st{i} {' '.join(f'(a {m})' for m in range(i + 1))} = true := by\n"
          f"    simp only [st{i}, {names}, Bool.and_self]")
    args = " ".join(f"(a {i})" for i in range(n))
    hs = "\n    ".join(f"(ha {i} (by norm_num))" for i in range(n))
    ss = " ".join(f"s{i}" for i in range(1, n))
    P(f"  have h := chk_sound {args}\n    {hs}\n    {ss}")
    P(f"  rw [div_le_one (by norm_num)]\n  exact_mod_cast h\n")
    P("/-- Weighted objective numerator `∑_k (n-k) ∑_(a,b) AN k a b · G k a b`. -/")
    P("def objN : ℕ :=\n  " + " +\n  ".join(f"{n - k} * dot2 AN{k} G{k}" for k in range(1, n))
      + "\n")
    P(f"theorem objN_eq : objN = {objN} := by decide +kernel\n")
    P(f"""/-- The step function's objective `∑_k ({n}-k) ∫_(R_k) F_k` equals `{Vs}`. -/
theorem obj_value : (objN : ℝ) / (D * Da) = ({Vs} : ℝ) := by
  rw [objN_eq]
  norm_num [D, Da]

/-- The calibration lower bound carried by the certified primal value. -/
theorem fill_bound : ({lo.numerator} / {lo.denominator} : ℝ) < (Real.pi / {n}) ^ 2 * ({Vs}) := by
  have h := Real.pi_gt_d6
  nlinarith [h]

end CertifiedZustBoxes{name}
""")
    text = "\n".join(out)
    long = [ln for ln in text.splitlines() if len(ln) >= 100]
    assert not long, f"line too long: {long[0]!r}"
    path = os.path.join(ROOT, "GromovFillingArea", f"CertifiedZustBoxes{name}.lean")
    with open(path, "w") as fh:
        fh.write(text)
    print(f"wrote {path}")


if __name__ == "__main__":
    sys.exit(main())
