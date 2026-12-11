"""Generate GromovFillingArea/StripAreaInequality.lean (per-sign-class polynomial lemmas)."""
import itertools
from pathlib import Path

O1 = [(-5, 3, 3), (3, -5, 3), (3, 3, -5)]
O2 = [tuple(p) for p in itertools.permutations((-4, -3, -1))]
SIG = {1: "p", -1: "m"}


def ell(c, a, b, cc):
    parts = []
    for k, v in zip(c, (a, b, cc)):
        parts.append(f"({k}) * ({v})")
    return " + ".join(parts)


def hn_def():
    t1 = " + ".join(f"|{ell(c, 'x', 'y', 'z')}|" for c in O1)
    t2 = " + ".join(f"|{ell(c, 'x', 'y', 'z')}|" for c in O2)
    return t1, t2


def leaf_lemma(kind, sg):
    name = f"{kind}_{''.join(SIG[s] for s in sg)}"
    if kind == "corner":
        s = ["(t1 + t2 + 2 * t3)", "(t1 + t2 + t3)", "(t2 + t3)"]
        concl = ("hN a b c * (4 * (t1 + t2 + t3) * (t2 + t3) - t2 ^ 2) ≤\n"
                 "      4 * (t1 + t2 + 2 * t3) * (t1 + t2 + t3) * (t2 + t3)")
    else:
        s = ["(t1 + t2 + 2 * t3)", "(t2 + t3)", "(t3)"]
        concl = "hN a b c ≤ t1 + t2 + 2 * t3"
    sub = [f"{'' if x == 1 else '-'}{si}" for x, si in zip(sg, s)]
    ells = [ell(c, *sub) for c in O1 + O2]
    # abs arguments after subst: a b c replaced by sub exprs
    L = [f"({sub[0]})", f"({sub[1]})", f"({sub[2]})"]
    args = [ell(c, *L) for c in O1 + O2]
    rc = " <;> (try (exfalso; linarith)) <;>\n  ".join(
        f"rcases abs_cases ({e}) with ⟨e{i}, p{i}⟩ | ⟨e{i}, p{i}⟩"
        for i, e in enumerate(args))
    rws = ", ".join(f"e{i}" for i in range(9))
    if kind == "corner":
        hints = []
        ts = ["h1", "h2", "h3"]
        for i, j, k in itertools.combinations_with_replacement(range(3), 3):
            hints.append(f"mul_nonneg (mul_nonneg {ts[i]} {ts[j]}) {ts[k]}")
        h = ", ".join(hints)
        closer = f"(rw [{rws}]; linarith [{h}])"
    else:
        closer = f"(rw [{rws}]; linarith)"
    return f"""set_option maxHeartbeats 1600000 in\n-- a pruned case split on the signs of nine linear forms\ntheorem {name} (t1 t2 t3 a b c : ℝ) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3)
    (ha : a = {sub[0]}) (hb : b = {sub[1]}) (hc : c = {sub[2]}) :
    {concl} := by
  rw [ha, hb, hc]
  unfold hN
  {rc} <;>
  first
    | (exfalso; linarith)
    | {closer}
"""


GLUE = """
theorem flat_core (a b c : ℝ) (_hab : |b| ≤ |a|) (hbc : |c| ≤ |b|) (hf : |b| + |c| ≤ |a|) :
    hN a b c ≤ |a| := by
  have h1 : 0 ≤ |a| - |b| - |c| := by linarith
  have h2 : 0 ≤ |b| - |c| := by linarith
  have h3 : 0 ≤ |c| := abs_nonneg c
  rcases abs_choice a with ha | ha <;> rcases abs_choice b with hb | hb <;>
    rcases abs_choice c with hc | hc <;>
  first
FLATALTS

theorem corner_core (a b c : ℝ) (hab : |b| ≤ |a|) (hbc : |c| ≤ |b|) (hc' : |a| < |b| + |c|) :
    hN a b c * (4 * |b| * |c| - (|b| + |c| - |a|) ^ 2) ≤ 4 * |a| * |b| * |c| := by
  have h1 : 0 ≤ |b| - |c| := by linarith
  have h2 : 0 ≤ |b| + |c| - |a| := by linarith
  have h3 : 0 ≤ |a| - |b| := by linarith
  rcases abs_choice a with ha | ha <;> rcases abs_choice b with hb | hb <;>
    rcases abs_choice c with hc | hc <;>
  first
CORNERALTS

/-- The inequality for a triple sorted by absolute value. -/
theorem core (a b c : ℝ) (hab : |b| ≤ |a|) (hbc : |c| ≤ |b|) :
    hN a b c * stripArea |a| |b| |c| ≤ 1 := by
  rcases (abs_nonneg a).eq_or_lt with h0 | hpos
  · have hb : b = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ hab) (abs_nonneg b))
    have hc : c = 0 := abs_eq_zero.1 (le_antisymm (hbc.trans (h0 ▸ hab)) (abs_nonneg c))
    have ha : a = 0 := abs_eq_zero.1 h0.symm
    subst ha hb hc
    simp [hN]
  · rcases le_or_gt (|b| + |c|) |a| with hf | hcn
    · have e : stripArea |a| |b| |c| = 1 / |a| := by
        unfold stripArea
        rw [max_eq_right (by linarith)]
        simp
      rw [e, mul_one_div, div_le_one hpos]
      exact flat_core a b c hab hbc hf
    · have hb0 : 0 < |b| := by linarith
      have hc0 : 0 < |c| := by linarith
      have e : stripArea |a| |b| |c| =
          (4 * |b| * |c| - (|b| + |c| - |a|) ^ 2) / (4 * |a| * |b| * |c|) := by
        unfold stripArea
        rw [max_eq_left (by linarith)]
        field_simp
      rw [e, ← mul_div_assoc, div_le_one (by positivity)]
      exact corner_core a b c hab hbc hcn

/-- Largest, middle and smallest of `|x|, |y|, |z|`. -/
def smax (x y z : ℝ) : ℝ := max |x| (max |y| |z|)

def smin (x y z : ℝ) : ℝ := min |x| (min |y| |z|)

def smid (x y z : ℝ) : ℝ := |x| + |y| + |z| - smax x y z - smin x y z

PERMLEMMAS

theorem key (x y z a b c : ℝ) (hp : hN x y z = hN a b c) (h1 : smax x y z = |a|)
    (h2 : smid x y z = |b|) (h3 : smin x y z = |c|) (hab : |b| ≤ |a|) (hbc : |c| ≤ |b|) :
    hN x y z * stripArea (smax x y z) (smid x y z) (smin x y z) ≤ 1 := by
  rw [hp, h1, h2, h3]
  exact core a b c hab hbc

/-- **The per-plane inequality.** `h(N) · area(N) ≤ 1` for every minor vector `N`. -/
theorem hN_mul_stripArea_le (x y z : ℝ) :
    hN x y z * stripArea (smax x y z) (smid x y z) (smin x y z) ≤ 1 := by
  have e_xzy := hN_p23 x y z
  have e_zxy := (hN_p23 x y z).trans (hN_p12 x z y)
  have e_yxz := hN_p12 x y z
  have e_yzx := (hN_p12 x y z).trans (hN_p23 y x z)
  have e_zyx := ((hN_p23 x y z).trans (hN_p12 x z y)).trans (hN_p23 z x y)
  rcases le_total |y| |x| with h1 | h1 <;> rcases le_total |z| |y| with h2 | h2 <;>
    rcases le_total |z| |x| with h3 | h3
CASES
"""

def wrap(text, width=88):
    out = []
    for line in text.split("\n"):
        if len(line) <= width:
            out.append(line)
            continue
        indent = len(line) - len(line.lstrip())
        cur = line[:indent]
        first = True
        for w in line.lstrip().split(" "):
            add = (w if cur.strip() == "" else " " + w)
            if len(cur) + len(add) > width and cur.strip():
                out.append(cur)
                cur = " " * (indent + 4) + w
            else:
                cur += add
        out.append(cur)
    return "\n".join(out)


def main():
    import sys
    only = sys.argv[1:] 
    t1, t2 = hn_def()
    out = ["""/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Field.Basic

/-!
# The per-plane strip-area inequality for the two-orbit projection dual

GENERATED by `scripts/gen_strip_inequality_lean.py`; do not edit by hand.

For a plane with minor vector `N = (x, y, z)` let `s₁ ≥ s₂ ≥ s₃` be the sorted `|N_i|`. The area
of `{u : |(A u)_k| ≤ 1/2}` is `stripArea s₁ s₂ s₃`. With the two `S₃`-orbits of the integer
directions `(-5, 3, 3)` and `(-4, -3, -1)` and weights `1/82`, `2/75`,

`hN x y z * stripArea s₁ s₂ s₃ ≤ 1`   (`hN_mul_stripArea_le`).

Proof: sort by absolute value (`core`), split on the corner cut `s₁ < s₂ + s₃`, parametrize the
sorted cone by `t ≥ 0` (a simplicial cone in both regimes), and split on the signs of `x, y, z`
and of the nine linear forms; every feasible leaf is a polynomial in `t` with nonnegative
coefficients.
-/

@[expose] public section

noncomputable section

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace StripArea

/-- `h(N) = Σ_c w_c |c · N|` over the two orbits. -/
def hN (x y z : ℝ) : ℝ :=
  (1 / 82) * (""" + t1 + """) +
  (2 / 75) * (""" + t2 + """)

/-- Area of the central strip intersection, `1/s₁ - (s₂ + s₃ - s₁)₊² / (4 s₁ s₂ s₃)`. -/
def stripArea (s1 s2 s3 : ℝ) : ℝ :=
  1 / s1 - (max (s2 + s3 - s1) 0) ^ 2 / (4 * s1 * s2 * s3)
"""]
    for kind in ("flat", "corner"):
        for sg in itertools.product([1, -1], repeat=3):
            if only and f"{kind}_{''.join(SIG[s] for s in sg)}" not in only:
                continue
            out.append(leaf_lemma(kind, sg))
    flat_alts, corner_alts = [], []
    for sg in itertools.product([1, -1], repeat=3):
        nm = "".join(SIG[x] for x in sg)
        flat_alts.append("    | (have := flat_%s (|a| - |b| - |c|) (|b| - |c|) |c| a b c h1 h2 h3\n"
                         "        (by linarith) (by linarith) (by linarith); linarith)" % nm)
        corner_alts.append("    | (have := corner_%s (|b| - |c|) (|b| + |c| - |a|) (|a| - |b|) a b c\n"
                           "        h1 h2 h3 (by linarith) (by linarith) (by linarith); nlinarith [this])" % nm)
    cases = []
    sm = "(by unfold smax; simp only [max_def]; split_ifs <;> linarith)"
    sn = "(by unfold smin; simp only [min_def]; split_ifs <;> linarith)"
    sd = ("(by unfold smid smax smin; simp only [max_def, min_def]; "
          "split_ifs <;> linarith)")
    table = [("xyz", "rfl"), ("xyz", "rfl"), ("xzy", "e_xzy"), ("zxy", "e_zxy"),
             ("yxz", "e_yxz"), ("yzx", "e_yzx"), ("zyx", "e_zyx"), ("zyx", "e_zyx")]
    hyp = [("h1", "h2"), ("h1", "h2"), ("h1", "h2"), ("h1", "h2"), ("h1", "h2"),
           ("h1", "h2"), ("h1", "h2"), ("h1", "h2")]
    # case order of rcases: (h1,h2,h3) = LLL, LLR, LRL, LRR, RLL, RLR, RRL, RRR
    pairs = {
        "xyz": ("h1", "h2"), "xzy": ("h3", "h2"), "zxy": ("h3", "h1"),
        "yxz": ("h1", "h3"), "yzx": ("h2", "h3"), "zyx": ("h2", "h1"),
    }
    for perm, e in table:
        a, b, c = perm
        hab, hbc = {"xyz": ("h1", "h2"), "xzy": ("h3", "h2"), "zxy": ("h3", "h1"),
                    "yxz": ("h1", "h3"), "yzx": ("h2", "h3"), "zyx": ("h2", "h1")}[perm]
        cases.append(f"  · exact key x y z {a} {b} {c} {e} {sm} {sd} {sn} {hab} {hbc}")
    def perm_lemma(name, args):
        # hN x y z = hN P Q R  with (P,Q,R) = args (variable names)
        idx = {"x": 0, "y": 1, "z": 2}
        lines = [f"theorem {name} (x y z : ℝ) : hN x y z = hN {' '.join(args)} := by",
                 "  unfold hN"]
        names = []
        for k, c in enumerate(O1 + O2):
            # term for c in the permuted hN: c1*P + c2*Q + c3*R ; rewrite as c' . (x,y,z)
            cp = [0, 0, 0]
            for ci, a in zip(c, args):
                cp[idx[a]] = ci
            assert tuple(cp) in set(O1 + O2), (c, cp)
            lhs = " + ".join(f"({ci}) * ({a})" for ci, a in zip(c, args))
            rhs = " + ".join(f"({ci}) * ({v})" for ci, v in zip(cp, "xyz"))
            lines.append(f"  have e{k} :\n      |{lhs}| = |{rhs}| :=\n      congrArg abs (by ring)")
            names.append(f"e{k}")
        lines.append(f"  linarith [{', '.join(names)}]")
        return "\n".join(lines)

    perm_text = perm_lemma("hN_p12", "yxz") + "\n\n" + perm_lemma("hN_p23", "xzy")
    glue = GLUE.replace("PERMLEMMAS", perm_text).replace("FLATALTS", "\n".join(flat_alts)).replace(
        "CORNERALTS", "\n".join(corner_alts)).replace("CASES", "\n".join(cases))
    if not only:
        out.append(glue)
    Path("GromovFillingArea/StripAreaInequality.lean").write_text(
        wrap("\n".join(out) + "\nend StripArea\n"))


main()
