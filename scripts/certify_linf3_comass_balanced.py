"""Cost-balanced variant of ``scripts/certify_linf3_comass.py`` for small K - comass margins.

The original emitter cuts the sorted triple list into equal-count ``decide +kernel`` blocks.
At K = 1.001 the box-test count is ~7x that of K = 1.009 and very unevenly spread over the
triples, and a single heavy block kept the kernel busy (and its caches large) for a long time;
that build was stopped after ~45 min. Here each triple's box-test count is measured in Python
(exact mirror of ``Linf3BB.bb``) and triples are packed greedily into blocks whose total cost
is at most ``--budget`` tests, so every ``decide`` stays small. The generated module has the
same statements as ``CertifiedLinf3Comass`` (``comass_le``, ``bound_gt``) under its own name.

Usage:
  python3 scripts/certify_linf3_comass_balanced.py --K 1001/1000 [--budget 150000]
      [--name CertifiedLinf3ComassK1001] [--emit]
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from fractions import Fraction as Fr
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify_linf3_comass as base  # noqa: E402

ROOT = base.ROOT


def triple_cost(Kint, t):
    cnt = [0]
    ok = all(base.bb(Kint, P, Q, R, base.DEPTH, 0, base.G, 0, base.G, cnt)
             for R, P, Q in base.roles(t))
    return ok, cnt[0]


def pack(triples, costs, budget):
    """Greedy consecutive packing in list order; a block closes before exceeding ``budget``."""
    blocks, cur, tot = [], [], 0
    for t in triples:
        c = costs[t]
        if cur and tot + c > budget:
            blocks.append(cur)
            cur, tot = [], 0
        cur.append(t)
        tot += c
    if cur:
        blocks.append(cur)
    return blocks


def emit(path, name, Kint, log2D, blocks, info):
    """Re-use ``base.emit_lean`` text, but with the given (variable-size) blocks."""
    flat = [t for b in blocks for t in b]
    # base.emit_lean slices by a fixed block size; emit with block = len(flat) (one block),
    # then splice in our blocks.
    base.emit_lean(path, name, Kint, log2D, flat, len(flat) + 1, info)
    text = path.read_text()
    start = text.index("/-- Distinct `2^")
    end = text.index("/-- All distinct absolute tet-vertex values. -/")
    head, tail = text[:start], text[end:]
    L = []
    w = L.append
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
    # absF / absF_all with all block names
    w("/-- All distinct absolute tet-vertex values. -/")
    # prefix chain: one shallow lemma per block (a flat `simp` over all blocks
    # exceeds maxRecDepth at K=1001)
    T = "List (Nat × Nat × Nat)"
    nb = len(blocks)
    w(f"def absFPre0 : {T} := absF0")
    w("")
    w("theorem absFPre0_ok : absFPre0.all triOK = true := absF0_ok")
    w("")
    for k in range(1, nb):
        w(f"def absFPre{k} : {T} := absFPre{k-1} ++ absF{k}")
        w("")
        w(f"theorem absFPre{k}_ok : absFPre{k}.all triOK = true := by")
        w(f"  rw [absFPre{k}, List.all_append, absFPre{k-1}_ok, absF{k}_ok]; rfl")
        w("")
    w(f"def absF : {T} := absFPre{nb - 1}")
    w("")
    w(f"theorem absF_all : absF.all triOK = true := absFPre{nb - 1}_ok")
    w("")
    # drop the original absF / absF_all definitions from tail (up to `absF_ok`)
    k = tail.index("theorem absF_ok")
    text = head + "\n".join(L) + "\n" + tail[k:]
    # explicit numeric value of the calibration bound
    text = text.replace("public import GromovFillingArea.ThreeAnchorDualBound\n",
                        "public import GromovFillingArea.ThreeAnchorDualBound\n"
                        "public import Mathlib.Analysis.Real.Pi.Bounds\n", 1)
    lo = info["bound_lo"]
    extra = [
        f"/-- Explicit value: `{lo.numerator}/{lo.denominator} < certFlux · π² / K`. -/",
        "theorem bound_num :",
        f"    ({lo.numerator} / {lo.denominator} : ℝ) <"
        " (ThreeAnchorDual.certFlux : ℝ) * Real.pi ^ 2 / K := by",
        "  rw [K_eq, ThreeAnchorDual.certFlux]",
        "  have hp := Real.pi_gt_d6",
        "  have h2 : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith",
        "  push_cast",
        "  rw [lt_div_iff₀ (by norm_num)]",
        "  nlinarith",
        "",
    ]
    endk = text.rindex(f"end {name}")
    text = text[:endk] + "\n".join(extra) + "\n" + text[endk:]
    for i, ln in enumerate(text.splitlines()):
        assert len(ln) < 100, (i + 1, len(ln), ln)
    path.write_text(text)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--K", default="1001/1000")
    ap.add_argument("--budget", type=int, default=150000, help="max box tests per block")
    ap.add_argument("--name", default="CertifiedLinf3ComassK1001")
    ap.add_argument("--emit", action="store_true")
    args = ap.parse_args()

    cert = json.loads((ROOT / "benchmarks/linf3_certificate.json").read_text())
    N, denom = cert["N"], cert["denominator"]
    log2D = denom.bit_length() - 1
    Fs = base.tet_vertex_F_int(cert["A_over_pi_numerators"], N)
    assert len(set(Fs)) == cert["n_distinct_vertex_values"]
    triples = sorted({tuple(abs(x) for x in F) for F in Fs})
    flux = Fr(*cert["flux_over_pi_sq"])
    Kint = math.ceil(Fr(args.K) * denom)
    kq = Fr(Kint, denom)
    assert Fr(3, 5) < flux / kq

    costs, bad = {}, []
    for t in triples:
        ok, c = triple_cost(Kint, t)
        costs[t] = c
        if not ok:
            bad.append(t)
    tot = sum(costs.values())
    top = sorted(costs.values(), reverse=True)[:10]
    print(f"K = {Kint}/2^{log2D} ~ {float(kq):.7f}: {len(triples)} triples, "
          f"failures {len(bad)}, box tests {tot}, top costs {top}, "
          f"bound {float(flux / kq) * math.pi ** 2:.6f}")
    if bad or not args.emit:
        return
    blocks = pack(triples, costs, args.budget)
    print(f"{len(blocks)} blocks, max block cost "
          f"{max(sum(costs[t] for t in b) for b in blocks)}")
    path = ROOT / "GromovFillingArea" / f"{args.name}.lean"
    # largest 3-decimal lower bound provable with pi > 3.141592
    lo = Fr(math.floor(flux / kq * Fr(3141592, 10 ** 6) ** 2 * 1000), 1000)
    print(f"explicit bound {lo} = {float(lo)}")
    emit(path, args.name, Kint, log2D, blocks,
         {"tests": tot, "nblocks": len(blocks), "bound_lo": lo})
    print(f"wrote {path}")


if __name__ == "__main__":
    main()
