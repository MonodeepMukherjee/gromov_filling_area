/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S9
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.IntervalCases

/-! Main theorems of `CertifiedZustSplitN10M05`
(see `CertifiedZustSplitN10M05Data` for the description). -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

/-- Half of the enumeration: first coordinate `a0 < 10`. -/
def chkH : Bool := allBelow 10 fun a0 => L1 a0

theorem chkH_true : chkH = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]

theorem chk_sound (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ)
    (h0 : a0 < 10)
    (h1 : a1 < 20)
    (h2 : a2 < 20)
    (h3 : a3 < 20)
    (h4 : a4 < 20)
    (h5 : a5 < 20)
    (h6 : a6 < 20)
    (h7 : a7 < 20)
    (h8 : a8 < 20)
    (h9 : a9 < 20)
    (s1 : st1 a0 a1 = true)
    (s2 : st2 a0 a1 a2 = true)
    (s3 : st3 a0 a1 a2 a3 = true)
    (s4 : st4 a0 a1 a2 a3 a4 = true)
    (s5 : st5 a0 a1 a2 a3 a4 a5 = true)
    (s6 : st6 a0 a1 a2 a3 a4 a5 a6 = true)
    (s7 : st7 a0 a1 a2 a3 a4 a5 a6 a7 = true)
    (s8 : st8 a0 a1 a2 a3 a4 a5 a6 a7 a8 = true)
    (s9 : st9 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = true) :
    rowN a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ≤ 1000000 := by
  have e1 : L1 a0 = true := allBelow_spec chkH_true a0 h0
  have e2 : L2 a0 a1 = true :=
    allBelow_step (s := st1 a0) (q := L2 a0) e1 h1 s1
  have e3 : L3 a0 a1 a2 = true :=
    allBelow_step (s := st2 a0 a1) (q := L3 a0 a1) e2 h2 s2
  have e4 : L4 a0 a1 a2 a3 = true :=
    allBelow_step (s := st3 a0 a1 a2) (q := L4 a0 a1 a2) e3 h3 s3
  have e5 : L5 a0 a1 a2 a3 a4 = true :=
    allBelow_step (s := st4 a0 a1 a2 a3) (q := L5 a0 a1 a2 a3) e4 h4 s4
  have e6 : L6 a0 a1 a2 a3 a4 a5 = true :=
    allBelow_step (s := st5 a0 a1 a2 a3 a4) (q := L6 a0 a1 a2 a3 a4) e5 h5 s5
  have e7 : L7 a0 a1 a2 a3 a4 a5 a6 = true :=
    allBelow_step (s := st6 a0 a1 a2 a3 a4 a5) (q := L7 a0 a1 a2 a3 a4 a5) e6 h6 s6
  have e8 : L8 a0 a1 a2 a3 a4 a5 a6 a7 = true :=
    allBelow_step (s := st7 a0 a1 a2 a3 a4 a5 a6) (q := L8 a0 a1 a2 a3 a4 a5 a6) e7 h7 s7
  have e9 : L9 a0 a1 a2 a3 a4 a5 a6 a7 a8 = true :=
    allBelow_step (s := st8 a0 a1 a2 a3 a4 a5 a6 a7) (q := L9 a0 a1 a2 a3 a4 a5 a6 a7) e8 h8 s8
  have w : (!st9 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ||
      Nat.ble (preS a0 a1 a2 a3 a4 a5 a6 a7 a8
        (sumNth (rowsL a0 a1 a2 a3 a4 a5 a6 a7 a8) a9)) 1000000) = true :=
    walkAll_spec0 e9 h9
  rw [s9, Bool.not_true, Bool.false_or] at w
  have e : rowN a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =
      preS a0 a1 a2 a3 a4 a5 a6 a7 a8 (sumNth (rowsL a0 a1 a2 a3 a4 a5 a6 a7 a8) a9) := rfl
  rw [e]
  exact Nat.le_of_ble_eq_true w

/-- **Primal feasibility on `E_10`**: for `x ∈ E_10` with `x_i` in the open cell `a_i`,
the step functions satisfy Züst's constraint `∑_(i<j) F_(j-i)(x_i, x_j) ≤ 1`. -/
theorem box_feasible_lo (x : ℕ → ℝ) (hc : ∀ m, m < 9 → |x m - x (m + 1)| ≤ 1)
    (hw : |x 9 + x 0| ≤ 1) (a : ℕ → ℕ) (ha : ∀ i, i ≤ 9 → a i < 20)
    (h0 : a 0 < 10)
    (hx : ∀ i, i ≤ 9 → (a i : ℝ) / 2 - (10 : ℕ) / 2 < x i ∧
      x i < ((a i : ℝ) + 1) / 2 - (10 : ℕ) / 2) :
    (rowN (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) : ℝ) / 1000000 ≤ 1 := by
  have hc' := scale_chain (N := 9) 2 10 hc
  have hw' := scale_wrap (N := 9) 2 10 hw
  have hX : ∀ i, i ≤ 9 → (a i : ℝ) < ((2 : ℕ) : ℝ) * x i + ((10 : ℕ) : ℝ) ∧
      ((2 : ℕ) : ℝ) * x i + ((10 : ℕ) : ℝ) < a i + 1 :=
    fun i hi => scaled_cell_open (u := 2) (by norm_num) (hx i hi)
  have p10 : ccw 2 (a 1) (a 0) = true :=
    ccw_chain hc' hX (i := 1) (j := 0) (by norm_num) (by norm_num) (by norm_num)
  have q10 : cnw 2 38 (a 1) (a 0) = true :=
    cnw_chain (K := 2 * 10) (c := 18) hc' hw' hX (i := 1) (j := 0)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have s1 : st1 (a 0) (a 1) = true := by
    simp only [st1, p10, q10, Bool.and_self]
  have p20 : ccw 4 (a 2) (a 0) = true :=
    ccw_chain hc' hX (i := 2) (j := 0) (by norm_num) (by norm_num) (by norm_num)
  have q20 : cnw 4 36 (a 2) (a 0) = true :=
    cnw_chain (K := 2 * 10) (c := 16) hc' hw' hX (i := 2) (j := 0)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have p21 : ccw 2 (a 2) (a 1) = true :=
    ccw_chain hc' hX (i := 2) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  have q21 : cnw 2 38 (a 2) (a 1) = true :=
    cnw_chain (K := 2 * 10) (c := 18) hc' hw' hX (i := 2) (j := 1)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have s2 : st2 (a 0) (a 1) (a 2) = true := by
    simp only [st2, p20, q20, p21, q21, Bool.and_self]
  have p30 : ccw 6 (a 3) (a 0) = true :=
    ccw_chain hc' hX (i := 3) (j := 0) (by norm_num) (by norm_num) (by norm_num)
  have q30 : cnw 6 34 (a 3) (a 0) = true :=
    cnw_chain (K := 2 * 10) (c := 14) hc' hw' hX (i := 3) (j := 0)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have p32 : ccw 2 (a 3) (a 2) = true :=
    ccw_chain hc' hX (i := 3) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  have q32 : cnw 2 38 (a 3) (a 2) = true :=
    cnw_chain (K := 2 * 10) (c := 18) hc' hw' hX (i := 3) (j := 2)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have s3 : st3 (a 0) (a 1) (a 2) (a 3) = true := by
    simp only [st3, p30, q30, p32, q32, Bool.and_self]
  have p40 : ccw 8 (a 4) (a 0) = true :=
    ccw_chain hc' hX (i := 4) (j := 0) (by norm_num) (by norm_num) (by norm_num)
  have q40 : cnw 8 32 (a 4) (a 0) = true :=
    cnw_chain (K := 2 * 10) (c := 12) hc' hw' hX (i := 4) (j := 0)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have p43 : ccw 2 (a 4) (a 3) = true :=
    ccw_chain hc' hX (i := 4) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  have q43 : cnw 2 38 (a 4) (a 3) = true :=
    cnw_chain (K := 2 * 10) (c := 18) hc' hw' hX (i := 4) (j := 3)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have s4 : st4 (a 0) (a 1) (a 2) (a 3) (a 4) = true := by
    simp only [st4, p40, q40, p43, q43, Bool.and_self]
  have p50 : ccw 10 (a 5) (a 0) = true :=
    ccw_chain hc' hX (i := 5) (j := 0) (by norm_num) (by norm_num) (by norm_num)
  have q50 : cnw 10 30 (a 5) (a 0) = true :=
    cnw_chain (K := 2 * 10) (c := 10) hc' hw' hX (i := 5) (j := 0)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have p54 : ccw 2 (a 5) (a 4) = true :=
    ccw_chain hc' hX (i := 5) (j := 4) (by norm_num) (by norm_num) (by norm_num)
  have q54 : cnw 2 38 (a 5) (a 4) = true :=
    cnw_chain (K := 2 * 10) (c := 18) hc' hw' hX (i := 5) (j := 4)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have s5 : st5 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) = true := by
    simp only [st5, p50, q50, p54, q54, Bool.and_self]
  have p60 : ccw 12 (a 6) (a 0) = true :=
    ccw_chain hc' hX (i := 6) (j := 0) (by norm_num) (by norm_num) (by norm_num)
  have q60 : cnw 12 28 (a 6) (a 0) = true :=
    cnw_chain (K := 2 * 10) (c := 8) hc' hw' hX (i := 6) (j := 0)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have p65 : ccw 2 (a 6) (a 5) = true :=
    ccw_chain hc' hX (i := 6) (j := 5) (by norm_num) (by norm_num) (by norm_num)
  have q65 : cnw 2 38 (a 6) (a 5) = true :=
    cnw_chain (K := 2 * 10) (c := 18) hc' hw' hX (i := 6) (j := 5)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have s6 : st6 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) = true := by
    simp only [st6, p60, q60, p65, q65, Bool.and_self]
  have p70 : ccw 14 (a 7) (a 0) = true :=
    ccw_chain hc' hX (i := 7) (j := 0) (by norm_num) (by norm_num) (by norm_num)
  have q70 : cnw 14 26 (a 7) (a 0) = true :=
    cnw_chain (K := 2 * 10) (c := 6) hc' hw' hX (i := 7) (j := 0)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have p76 : ccw 2 (a 7) (a 6) = true :=
    ccw_chain hc' hX (i := 7) (j := 6) (by norm_num) (by norm_num) (by norm_num)
  have q76 : cnw 2 38 (a 7) (a 6) = true :=
    cnw_chain (K := 2 * 10) (c := 18) hc' hw' hX (i := 7) (j := 6)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have s7 : st7 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) = true := by
    simp only [st7, p70, q70, p76, q76, Bool.and_self]
  have p80 : ccw 16 (a 8) (a 0) = true :=
    ccw_chain hc' hX (i := 8) (j := 0) (by norm_num) (by norm_num) (by norm_num)
  have q80 : cnw 16 24 (a 8) (a 0) = true :=
    cnw_chain (K := 2 * 10) (c := 4) hc' hw' hX (i := 8) (j := 0)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have p87 : ccw 2 (a 8) (a 7) = true :=
    ccw_chain hc' hX (i := 8) (j := 7) (by norm_num) (by norm_num) (by norm_num)
  have q87 : cnw 2 38 (a 8) (a 7) = true :=
    cnw_chain (K := 2 * 10) (c := 18) hc' hw' hX (i := 8) (j := 7)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have s8 : st8 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) = true := by
    simp only [st8, p80, q80, p87, q87, Bool.and_self]
  have p90 : ccw 18 (a 9) (a 0) = true :=
    ccw_chain hc' hX (i := 9) (j := 0) (by norm_num) (by norm_num) (by norm_num)
  have q90 : cnw 18 22 (a 9) (a 0) = true :=
    cnw_chain (K := 2 * 10) (c := 2) hc' hw' hX (i := 9) (j := 0)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have p98 : ccw 2 (a 9) (a 8) = true :=
    ccw_chain hc' hX (i := 9) (j := 8) (by norm_num) (by norm_num) (by norm_num)
  have q98 : cnw 2 38 (a 9) (a 8) = true :=
    cnw_chain (K := 2 * 10) (c := 18) hc' hw' hX (i := 9) (j := 8)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have s9 : st9 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) = true := by
    simp only [st9, p90, q90, p98, q98, Bool.and_self]
  have h := chk_sound (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9)
    h0
    (ha 1 (by norm_num))
    (ha 2 (by norm_num))
    (ha 3 (by norm_num))
    (ha 4 (by norm_num))
    (ha 5 (by norm_num))
    (ha 6 (by norm_num))
    (ha 7 (by norm_num))
    (ha 8 (by norm_num))
    (ha 9 (by norm_num))
    s1 s2 s3 s4 s5 s6 s7 s8 s9
  rw [div_le_one (by norm_num)]
  exact_mod_cast h

/-- Kernel check: the primal is invariant under the reflection
`(a, b) ↦ (19-a, 19-b)` of cell pairs (i.e. `x ↦ -x`). -/
def symChk : Bool :=
  allBelow 10 fun k => allBelow 20 fun a => allBelow 20 fun b =>
    Nat.beq (G k (Nat.sub 19 a) (Nat.sub 19 b)) (G k a b)

theorem symChk_true : symChk = true := by decide +kernel

theorem G_refl (k a b : ℕ) (hk : k < 10) (ha : a < 20) (hb : b < 20) :
    G k (19 - a) (19 - b) = G k a b :=
  Nat.eq_of_beq_eq_true
    (allBelow_spec (allBelow_spec (allBelow_spec symChk_true k hk) a ha) b hb)

theorem rowN_refl (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ)
    (h0 : a0 < 20)
    (h1 : a1 < 20)
    (h2 : a2 < 20)
    (h3 : a3 < 20)
    (h4 : a4 < 20)
    (h5 : a5 < 20)
    (h6 : a6 < 20)
    (h7 : a7 < 20)
    (h8 : a8 < 20)
    (h9 : a9 < 20) :
    rowN (19 - a0) (19 - a1) (19 - a2) (19 - a3) (19 - a4)
      (19 - a5) (19 - a6) (19 - a7) (19 - a8) (19 - a9) = rowN a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 := by
  delta rowN
  rw [G_refl 1 a0 a1 (by decide) h0 h1, G_refl 2 a0 a2 (by decide) h0 h2,
    G_refl 1 a1 a2 (by decide) h1 h2, G_refl 3 a0 a3 (by decide) h0 h3,
    G_refl 2 a1 a3 (by decide) h1 h3, G_refl 1 a2 a3 (by decide) h2 h3,
    G_refl 4 a0 a4 (by decide) h0 h4, G_refl 3 a1 a4 (by decide) h1 h4,
    G_refl 2 a2 a4 (by decide) h2 h4, G_refl 1 a3 a4 (by decide) h3 h4,
    G_refl 5 a0 a5 (by decide) h0 h5, G_refl 4 a1 a5 (by decide) h1 h5,
    G_refl 3 a2 a5 (by decide) h2 h5, G_refl 2 a3 a5 (by decide) h3 h5,
    G_refl 1 a4 a5 (by decide) h4 h5, G_refl 6 a0 a6 (by decide) h0 h6,
    G_refl 5 a1 a6 (by decide) h1 h6, G_refl 4 a2 a6 (by decide) h2 h6,
    G_refl 3 a3 a6 (by decide) h3 h6, G_refl 2 a4 a6 (by decide) h4 h6,
    G_refl 1 a5 a6 (by decide) h5 h6, G_refl 7 a0 a7 (by decide) h0 h7,
    G_refl 6 a1 a7 (by decide) h1 h7, G_refl 5 a2 a7 (by decide) h2 h7,
    G_refl 4 a3 a7 (by decide) h3 h7, G_refl 3 a4 a7 (by decide) h4 h7,
    G_refl 2 a5 a7 (by decide) h5 h7, G_refl 1 a6 a7 (by decide) h6 h7,
    G_refl 8 a0 a8 (by decide) h0 h8, G_refl 7 a1 a8 (by decide) h1 h8,
    G_refl 6 a2 a8 (by decide) h2 h8, G_refl 5 a3 a8 (by decide) h3 h8,
    G_refl 4 a4 a8 (by decide) h4 h8, G_refl 3 a5 a8 (by decide) h5 h8,
    G_refl 2 a6 a8 (by decide) h6 h8, G_refl 1 a7 a8 (by decide) h7 h8,
    G_refl 9 a0 a9 (by decide) h0 h9, G_refl 8 a1 a9 (by decide) h1 h9,
    G_refl 7 a2 a9 (by decide) h2 h9, G_refl 6 a3 a9 (by decide) h3 h9,
    G_refl 5 a4 a9 (by decide) h4 h9, G_refl 4 a5 a9 (by decide) h5 h9,
    G_refl 3 a6 a9 (by decide) h6 h9, G_refl 2 a7 a9 (by decide) h7 h9,
    G_refl 1 a8 a9 (by decide) h8 h9]

/-- **Primal feasibility on `E_10`**: for `x ∈ E_10` with `x_i` in the open cell `a_i`,
the step functions satisfy Züst's constraint `∑_(i<j) F_(j-i)(x_i, x_j) ≤ 1`.  Cell tuples
with `a_0 ≥ 10` are reduced to `box_feasible_lo` by the reflection `x ↦ -x`. -/
theorem box_feasible (x : ℕ → ℝ) (hc : ∀ m, m < 9 → |x m - x (m + 1)| ≤ 1)
    (hw : |x 9 + x 0| ≤ 1) (a : ℕ → ℕ) (ha : ∀ i, i ≤ 9 → a i < 20)
    (hx : ∀ i, i ≤ 9 → (a i : ℝ) / 2 - (10 : ℕ) / 2 < x i ∧
      x i < ((a i : ℝ) + 1) / 2 - (10 : ℕ) / 2) :
    (rowN (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) : ℝ) / 1000000 ≤ 1 := by
  by_cases h0 : a 0 < 10
  · exact box_feasible_lo x hc hw a ha h0 hx
  have hc2 : ∀ m, m < 9 → |(fun i => -x i) m - (fun i => -x i) (m + 1)| ≤ 1 := by
    intro m hm
    rw [show (fun i => -x i) m - (fun i => -x i) (m + 1) = -(x m - x (m + 1)) by ring,
      abs_neg]
    exact hc m hm
  have hw2 : |(fun i => -x i) 9 + (fun i => -x i) 0| ≤ 1 := by
    rw [show (fun i => -x i) 9 + (fun i => -x i) 0 = -(x 9 + x 0) by ring, abs_neg]
    exact hw
  have ha2 : ∀ i, i ≤ 9 → (fun i => 19 - a i) i < 20 := fun i hi => by
    have := ha i hi
    simp only
    omega
  have hx2 : ∀ i, i ≤ 9 →
      (((fun i => 19 - a i) i : ℕ) : ℝ) / 2 - (10 : ℕ) / 2 <
        (fun i => -x i) i ∧
      (fun i => -x i) i <
        ((((fun i => 19 - a i) i : ℕ) : ℝ) + 1) / 2 - (10 : ℕ) / 2 := by
    intro i hi
    obtain ⟨h1, h2⟩ := hx i hi
    have hai := ha i hi
    have e : (((19 - a i : ℕ)) : ℝ) = 19 - (a i : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    simp only [e]
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have h02 : (fun i => 19 - a i) 0 < 10 := by
    have := ha 0 (by norm_num)
    simp only
    omega
  have hl : (rowN (19 - a 0) (19 - a 1) (19 - a 2) (19 - a 3) (19 - a 4)
      (19 - a 5) (19 - a 6) (19 - a 7) (19 - a 8) (19 - a 9) : ℝ) / 1000000 ≤ 1 :=
    box_feasible_lo (fun i => -x i) hc2 hw2 (fun i => 19 - a i) ha2 h02 hx2
  rwa [rowN_refl (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9)
    (ha 0 (by norm_num)) (ha 1 (by norm_num)) (ha 2 (by norm_num)) (ha 3 (by norm_num))
    (ha 4 (by norm_num)) (ha 5 (by norm_num)) (ha 6 (by norm_num)) (ha 7 (by norm_num))
    (ha 8 (by norm_num)) (ha 9 (by norm_num))] at hl

/-- Weighted objective numerator `∑_k (n-k) ∑_(a,b) AN k a b · G k a b`. -/
def objN : ℕ :=
  9 * dot2 AN1 G1 +
  8 * dot2 AN2 G2 +
  7 * dot2 AN3 G3 +
  6 * dot2 AN4 G4 +
  5 * dot2 AN5 G5 +
  4 * dot2 AN6 G6 +
  3 * dot2 AN7 G7 +
  2 * dot2 AN8 G8 +
  1 * dot2 AN9 G9

theorem objN_eq : objN = 452057640 := by decide +kernel

/-- The step function's objective `∑_k (10-k) ∫_(R_k) F_k` equals `11301441 / 200000`. -/
theorem obj_value : (objN : ℝ) / (D * Da) = (11301441 / 200000 : ℝ) := by
  rw [objN_eq]
  norm_num [D, Da]

/-- The calibration lower bound carried by the certified primal value. -/
theorem fill_bound : (697 / 125 : ℝ) < (Real.pi / 10) ^ 2 * (11301441 / 200000) := by
  have h := Real.pi_gt_d6
  nlinarith [h]

end CertifiedZustSplitN10M05
