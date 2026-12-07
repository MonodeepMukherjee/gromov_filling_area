"""Exact comass certificate for the gamma_3 / L^inf_3 dual field (benchmarks/linf3_certificate.json).

``scripts/extract_linf3_certificate.py`` measured comass(F) <= 0.99999894 for the tet-vertex
values of F = curl A only in floating point. This script certifies ``comass <= K`` exactly and
emits ``GromovFillingArea/CertifiedLinf3Comass.lean`` (generic machinery:
``GromovFillingArea/CertifiedLinf3BB.lean``), whose statement is about Lebesgue measure of
unit-cube sections (``CubeSection.cubeStrip``):

    for every tet-vertex value F of curl A, every plane x_k = a x_i + b x_j + c with
    |a|, |b| <= 1 ((k, i, j) a cyclic relabelling of the axes) and every c,
        |F_k - a F_i - b F_j| * vol{(x_i, x_j) in [0,1]^2 : 0 <= a x_i + b x_j + c <= 1} <= K.

The left side is (F . n) * (Euclidean area of the section) for the unit normal n, i.e. the
comass for mu_H^2 in L^inf_3 (mu_H^2 = Euclidean area / a(n), a(n) = central section area).

Reduction (all proved in Lean): reflections make a, b >= 0 and
|F_k - a F_i - b F_j| <= R + P a + Q b, (R, P, Q) = (|F_k|, |F_i|, |F_j|). On a dyadic box
[i0, i1] x [j0, j1] / G (G = 2^16) the product (R + P a + Q b) * area is at most
(R G + P i1 + Q j1) / G times 1 if i0 + j0 <= G, else times (4 i0 j0 - s^2) / (4 i0 j0),
s = i0 + j0 - G (corner triangles + monotonicity of the area in a and b). A quadtree branch
and bound of depth 16, ``Linf3BB.bb``, is evaluated by ``decide +kernel``; soundness is a
theorem, so no box list is stored.

Pólya certificates for the equivalent cubic form fail at every degree up to 40: in the
hexagon direction the cubic vanishes at a simplex vertex with vanishing first-order edge
terms, so only the 1e-3 slack is left and the Pólya degree blows up.

Integers: A = pi * num / 2^30 and F = N (g x A) / pi * pi, so 2^30 F is an integer vector.

Usage:  python3 scripts/certify_linf3_comass.py [--K 1009/1000] [--survey K1,K2,..] [--emit]
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
from fractions import Fraction as Fr
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PERMS = list(itertools.permutations(range(3)))
EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
DEPTH = 16  # must match Linf3BB.roleOK
G = 2 ** DEPTH  # must match Linf3BB.gridG


def kuhn_vertices(perm):
    v = [[0, 0, 0]]
    for k in range(3):
        w = list(v[-1])
        w[perm[k]] = 1
        v.append(w)
    return v


def p2_nodes(perm):
    v = kuhn_vertices(perm)
    return ([[2 * x for x in v[a]] for a in range(4)]
            + [[v[a][k] + v[b][k] for k in range(3)] for a, b in EDGES])


def tet_vertex_F_int(num, N):
    """2^30 * (curl A) at every tet vertex, as exact integers (port of the extract script)."""
    out = []
    m = 2 * N + 1
    for perm in PERMS:
        nodes = p2_nodes(perm)
        gl = [[0] * 3 for _ in range(4)]
        gl[0][perm[0]] = -1
        gl[1][perm[0]], gl[1][perm[1]] = 1, -1
        gl[2][perm[1]], gl[2][perm[2]] = 1, -1
        gl[3][perm[2]] = 1
        for cell in itertools.product(range(N), repeat=3):
            idxs = []
            for nd in nodes:
                ii = [2 * cell[k] + nd[k] for k in range(3)]
                idxs.append((ii[0] * m + ii[1]) * m + ii[2])
            for c in range(4):
                F = [0, 0, 0]
                for j in range(10):
                    if j < 4:
                        g = [(4 * (j == c) - 1) * gl[j][k] for k in range(3)]
                    else:
                        aa, bb = EDGES[j - 4]
                        g = [4 * ((bb == c) * gl[aa][k] + (aa == c) * gl[bb][k])
                             for k in range(3)]
                    A = [num[3 * idxs[j] + k] for k in range(3)]
                    F[0] += g[1] * A[2] - g[2] * A[1]
                    F[1] += g[2] * A[0] - g[0] * A[2]
                    F[2] += g[0] * A[1] - g[1] * A[0]
                out.append(tuple(N * f for f in F))
    return out


def roles(t):
    """(R, P, Q) for the planes x3 = a x1 + b x2 + c, x1 = a x2 + b x3 + c, x2 = a x3 + b x1 + c."""
    x, y, z = t
    return [(z, x, y), (x, y, z), (y, z, x)]


# ---------------------------------------------------------------------------
# Branch and bound: exact mirror of Linf3BB.boxOK / Linf3BB.bb
# ---------------------------------------------------------------------------

def box_ok(K, P, Q, R, i0, i1, j0, j1):
    L = R * G + P * i1 + Q * j1
    if i0 + j0 <= G:
        return L <= K * G
    s = i0 + j0 - G
    return L * max(4 * i0 * j0 - s * s, 0) <= 4 * K * G * i0 * j0


def bb(K, P, Q, R, fuel, i0, i1, j0, j1, cnt):
    cnt[0] += 1
    if box_ok(K, P, Q, R, i0, i1, j0, j1):
        return True
    if fuel == 0:
        return False
    im, jm = (i0 + i1) // 2, (j0 + j1) // 2
    return (bb(K, P, Q, R, fuel - 1, i0, im, j0, jm, cnt)
            and bb(K, P, Q, R, fuel - 1, im, i1, j0, jm, cnt)
            and bb(K, P, Q, R, fuel - 1, i0, im, jm, j1, cnt)
            and bb(K, P, Q, R, fuel - 1, im, i1, jm, j1, cnt))


def run_bb(Kint, triples):
    cnt, bad = [0], []
    for t in triples:
        for R, P, Q in roles(t):
            if not bb(Kint, P, Q, R, DEPTH, 0, G, 0, G, cnt):
                bad.append((t, (R, P, Q)))
    return cnt[0], bad


# ---------------------------------------------------------------------------
# Lean emission
# ---------------------------------------------------------------------------

def emit_lean(path, name, Kint, log2D, triples, block, info):
    ns = name
    D = 2 ** log2D
    kq = Fr(Kint, D)
    L = []
    w = L.append
    w("/-")
    w("Copyright (c) 2026 Monodeep. All rights reserved.")
    w("Released under Apache 2.0 license as described in the file LICENSE.")
    w("Authors: Monodeep")
    w("-/")
    w("module")
    w("")
    w("public import GromovFillingArea.CertifiedLinf3BB")
    w("public import GromovFillingArea.ThreeAnchorDualBound")
    w("")
    w("/-!")
    w("# Exact comass certificate for the `γ₃ ⊂ L^∞_3` dual field")
    w("")
    w("Generated by `scripts/certify_linf3_comass.py` from `benchmarks/linf3_certificate.json`.")
    w("`ThreeAnchorDualBound` used a *floating-point* comass `≤ 0.99999894` for the tet-vertex")
    w("values of `F = curl A`. Here a comass bound is proved exactly, about Lebesgue measure of")
    w("unit-cube sections (`CubeSection.cubeStrip`):")
    w("")
    w(f"* `comass_le`: for each of the {len(triples)} distinct vectors")
    w("  `2³⁰ · (|F₁|, |F₂|, |F₃|)` over all tet vertices, every real `F` with those absolute")
    w("  values, every `|a|, |b| ≤ 1` and every `c`, in each cyclic axis role")
    w("  `x_k = a x_i + b x_j + c`: `|F_k - a F_i - b F_j| · λ(cubeStrip a b c) ≤ K` with")
    w(f"  `K = {kq.numerator}/{kq.denominator}` (≈ {float(kq):.6f}). Every plane section of the")
    w("  unit cube is such a graph, and the left side is `(F·n)` times its Euclidean area, so")
    w("  this is `comass(F) ≤ K` for `μH[2]` on `L^∞_3`.")
    w("* `bound_gt`: `3π²/5 < certFlux · π² / K`, so with `K` in place of the float comass the")
    w("  calibration bound of `ThreeAnchorDualBound` still exceeds `3π²/5 > 16π²/27`.")
    w("")
    w(f"Kernel work: {info['tests']} box tests (`Linf3BB.bb`, depth 16) in")
    w(f"{info['nblocks']} `decide +kernel` blocks.")
    w("")
    w("**Trusted (not in Lean):** that the listed triples are the absolute tet-vertex values of")
    w("`curl A` (recomputed exactly from the JSON by the script); that comass is convex, so")
    w("tet vertices suffice for the piecewise-linear `F`; and the analytic calibration step of")
    w("`ThreeAnchorDualBound` (Stokes, area formula, clamp).")
    w("-/")
    w("")
    w("open MeasureTheory Set CubeSection Linf3BB")
    w("")
    w("@[expose] public section")
    w("")
    w(f"namespace {ns}")
    w("")
    w(f"/-- `2^{log2D} · K`. -/")
    w(f"def Kint : Nat := {Kint}")
    w("")
    w("/-- The three cyclic axis roles of one absolute-value triple. -/")
    w("def triOK (t : Nat × Nat × Nat) : Bool :=")
    w("  roleOK Kint t.1 t.2.1 t.2.2 && (roleOK Kint t.2.1 t.2.2 t.1 &&")
    w("    roleOK Kint t.2.2 t.1 t.2.1)")
    w("")
    blocks = [triples[i:i + block] for i in range(0, len(triples), block)]
    for bi, blk in enumerate(blocks):
        w(f"/-- Distinct `2^{log2D} · (|F₁|, |F₂|, |F₃|)` at tet vertices, block {bi}. -/")
        w(f"def absF{bi} : List (Nat × Nat × Nat) := [")
        items = [f"({x}, {y}, {z})" for x, y, z in blk]
        line = "  "
        for i, it in enumerate(items):
            piece = it + (", " if i < len(items) - 1 else "]")
            if len(line) + len(piece) > 97:
                w(line.rstrip())
                line = "  "
            line += piece
        w(line)
        w("")
        w(f"theorem absF{bi}_ok : absF{bi}.all triOK = true := by decide +kernel")
        w("")
    w("/-- All distinct absolute tet-vertex values. -/")
    chunks = [f"absF{i}" for i in range(len(blocks))]
    line = "def absF : List (Nat × Nat × Nat) :="
    first = True
    for c in chunks:
        piece = (" " if first else " ++ ") + c
        if len(line) + len(piece) > 97:
            w(line)
            line = "   "
            piece = " " + c if first else " ++ " + c
        line += piece
        first = False
    w(line)
    w("")
    w("theorem absF_all : absF.all triOK = true := by")
    oks = [f"absF{bi}_ok" for bi in range(len(blocks))]
    line = "  simp only [absF, List.all_append, Bool.and_true"
    for o in oks:
        if len(line) + len(o) + 2 > 96:
            w(line + ",")
            line = "    " + o
        else:
            line += ", " + o
    w(line + "]")
    w("")
    w("theorem absF_ok : ∀ t ∈ absF, triOK t = true := List.all_eq_true.1 absF_all")
    w("")
    w(f"/-- The certified comass constant `K = Kint / 2^{log2D}`. -/")
    w(f"noncomputable def K : ℝ := (Kint : ℝ) / 2 ^ {log2D}")
    w("")
    w(f"theorem K_eq : K = {kq.numerator} / {kq.denominator} := by")
    w("  unfold K Kint")
    w("  norm_num")
    w("")
    w("/-- **Exact comass bound.** For every tet-vertex value `F` of `curl A` (given by its")
    w("absolute values) and every unit-cube section that is a graph `x_k = a x_i + b x_j + c`")
    w("with `|a|, |b| ≤ 1`, in each of the three cyclic axis roles, flux density times the")
    w("projected area is at most `K`. -/")
    w("theorem comass_le {F₁ F₂ F₃ : ℝ} (t : Nat × Nat × Nat) (ht : t ∈ absF)")
    w(f"    (h₁ : |F₁| * 2 ^ {log2D} = t.1) (h₂ : |F₂| * 2 ^ {log2D} = t.2.1)")
    w(f"    (h₃ : |F₃| * 2 ^ {log2D} = t.2.2) {{a b : ℝ}} (c : ℝ) (ha : |a| ≤ 1)"
      " (hb : |b| ≤ 1) :")
    w("    |F₃ - a * F₁ - b * F₂| * (volume (cubeStrip a b c)).toReal ≤ K ∧")
    w("    |F₁ - a * F₂ - b * F₃| * (volume (cubeStrip a b c)).toReal ≤ K ∧")
    w("    |F₂ - a * F₃ - b * F₁| * (volume (cubeStrip a b c)).toReal ≤ K := by")
    w("  have hok := absF_ok t ht")
    w("  simp only [triOK, Bool.and_eq_true] at hok")
    w("  obtain ⟨o1, o2, o3⟩ := hok")
    w(f"  have hD : (0 : ℝ) < 2 ^ {log2D} := by positivity")
    w("  have key : ∀ {Fk Fi Fj : ℝ} {R P Q : Nat}, roleOK Kint P Q R = true →")
    w(f"      |Fk| * 2 ^ {log2D} = R → |Fi| * 2 ^ {log2D} = P → |Fj| * 2 ^ {log2D} = Q →")
    w("      |Fk - a * Fi - b * Fj| * (volume (cubeStrip a b c)).toReal ≤ K := by")
    w("    intro Fk Fi Fj R P Q hp hR hP hQ")
    w(f"    have hs := flux_le hp c (Fk := Fk * 2 ^ {log2D}) (Fi := Fi * 2 ^ {log2D})")
    w(f"      (Fj := Fj * 2 ^ {log2D}) (by rw [abs_mul, abs_of_pos hD, hR])")
    w("      (by rw [abs_mul, abs_of_pos hD, hP]) (by rw [abs_mul, abs_of_pos hD, hQ]) ha hb")
    w(f"    have e : Fk * 2 ^ {log2D} - a * (Fi * 2 ^ {log2D}) - b * (Fj * 2 ^ {log2D}) =")
    w(f"        (Fk - a * Fi - b * Fj) * 2 ^ {log2D} := by ring")
    w("    rw [e, abs_mul, abs_of_pos hD] at hs")
    w("    unfold K")
    w("    rw [le_div_iff₀ hD]")
    w("    linarith")
    w("  exact ⟨key o1 h₃ h₁ h₂, key o2 h₁ h₂ h₃, key o3 h₂ h₃ h₁⟩")
    w("")
    w("/-- The exact-comass calibration constant still beats `3π²/5` (hence `16π²/27`). -/")
    w("theorem bound_gt :")
    w("    3 * Real.pi ^ 2 / 5 < (ThreeAnchorDual.certFlux : ℝ) * Real.pi ^ 2 / K := by")
    w("  rw [K_eq, ThreeAnchorDual.certFlux]")
    w("  have h : 0 < Real.pi ^ 2 := by positivity")
    w("  push_cast")
    w("  rw [lt_div_iff₀ (by norm_num)]")
    w("  nlinarith")
    w("")
    w(f"end {ns}")
    text = "\n".join(L) + "\n"
    for i, ln in enumerate(text.splitlines()):
        assert len(ln) < 100, (i + 1, len(ln), ln)
    path.write_text(text)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--K", default="1009/1000")
    ap.add_argument("--survey", default="", help="comma-separated K values: count box tests")
    ap.add_argument("--emit", action="store_true")
    ap.add_argument("--name", default="CertifiedLinf3Comass")
    ap.add_argument("--block", type=int, default=60, help="triples per decide block")
    args = ap.parse_args()

    cert = json.loads((ROOT / "benchmarks/linf3_certificate.json").read_text())
    N, denom = cert["N"], cert["denominator"]
    log2D = denom.bit_length() - 1
    assert 2 ** log2D == denom
    Fs = tet_vertex_F_int(cert["A_over_pi_numerators"], N)
    signed = set(Fs)
    triples = sorted({tuple(abs(x) for x in F) for F in Fs})
    print(f"{len(Fs)} tet vertices, {len(signed)} distinct signed (JSON says "
          f"{cert['n_distinct_vertex_values']}), {len(triples)} distinct |F| triples")
    assert len(signed) == cert["n_distinct_vertex_values"]
    flux = Fr(*cert["flux_over_pi_sq"])

    for ks in [k for k in args.survey.split(",") if k]:
        Kint = math.ceil(Fr(ks) * denom)
        tests, bad = run_bb(Kint, triples)
        print(f"K ~ {Kint / denom:.6f}: failures {len(bad)}, box tests {tests}, "
              f"bound {float(flux / Fr(Kint, denom)) * math.pi ** 2:.5f}")
    if not args.emit:
        return

    Kint = math.ceil(Fr(args.K) * denom)
    kq = Fr(Kint, denom)
    assert Fr(3, 5) < flux / kq, "K too large for the 3 pi^2 / 5 target"
    tests, bad = run_bb(Kint, triples)
    assert not bad, bad[:3]
    nblocks = -(-len(triples) // args.block)
    print(f"K = {Kint}/2^{log2D} ~ {float(kq):.7f}: all {3 * len(triples)} roles pass, "
          f"{tests} box tests, bound {float(flux / kq) * math.pi ** 2:.6f}")
    path = ROOT / "GromovFillingArea" / f"{args.name}.lean"
    emit_lean(path, args.name, Kint, log2D, triples, args.block,
              {"tests": tests, "nblocks": nblocks})
    print(f"wrote {path}")


if __name__ == "__main__":
    main()
