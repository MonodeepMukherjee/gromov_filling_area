/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN4M05S3
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.IntervalCases

/-! Main theorems of `CertifiedZustSplitN4M05`
(see `CertifiedZustSplitN4M05Data` for the description). -/

@[expose] public section

namespace CertifiedZustSplitN4M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

/-- Half of the enumeration: first coordinate `a0 < 4`. -/
def chkH : Bool := allBelow 4 fun a0 => L1 a0

theorem chkH_true : chkH = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [c0, c1, c2, c3]

theorem chk_sound (a0 a1 a2 a3 : ℕ)
    (h0 : a0 < 4)
    (h1 : a1 < 8)
    (h2 : a2 < 8)
    (h3 : a3 < 8)
    (s1 : st1 a0 a1 = true)
    (s2 : st2 a0 a1 a2 = true)
    (s3 : st3 a0 a1 a2 a3 = true) :
    rowN a0 a1 a2 a3 ≤ 6 := by
  have e1 : L1 a0 = true := allBelow_spec chkH_true a0 h0
  have e2 : L2 a0 a1 = true :=
    allBelow_step (s := st1 a0) (q := L2 a0) e1 h1 s1
  have e3 : L3 a0 a1 a2 = true :=
    allBelow_step (s := st2 a0 a1) (q := L3 a0 a1) e2 h2 s2
  have w : (!st3 a0 a1 a2 a3 ||
      Nat.ble (preS a0 a1 a2
        (sumNth (rowsL a0 a1 a2) a3)) 6) = true :=
    walkAll_spec0 e3 h3
  rw [s3, Bool.not_true, Bool.false_or] at w
  have e : rowN a0 a1 a2 a3 =
      preS a0 a1 a2 (sumNth (rowsL a0 a1 a2) a3) := rfl
  rw [e]
  exact Nat.le_of_ble_eq_true w

/-- **Primal feasibility on `E_4`**: for `x ∈ E_4` with `x_i` in the open cell `a_i`,
the step functions satisfy Züst's constraint `∑_(i<j) F_(j-i)(x_i, x_j) ≤ 1`. -/
theorem box_feasible_lo (x : ℕ → ℝ) (hc : ∀ m, m < 3 → |x m - x (m + 1)| ≤ 1)
    (hw : |x 3 + x 0| ≤ 1) (a : ℕ → ℕ) (ha : ∀ i, i ≤ 3 → a i < 8)
    (h0 : a 0 < 4)
    (hx : ∀ i, i ≤ 3 → (a i : ℝ) / 2 - (4 : ℕ) / 2 < x i ∧
      x i < ((a i : ℝ) + 1) / 2 - (4 : ℕ) / 2) :
    (rowN (a 0) (a 1) (a 2) (a 3) : ℝ) / 6 ≤ 1 := by
  have hc' := scale_chain (N := 3) 2 4 hc
  have hw' := scale_wrap (N := 3) 2 4 hw
  have hX : ∀ i, i ≤ 3 → (a i : ℝ) < ((2 : ℕ) : ℝ) * x i + ((4 : ℕ) : ℝ) ∧
      ((2 : ℕ) : ℝ) * x i + ((4 : ℕ) : ℝ) < a i + 1 :=
    fun i hi => scaled_cell_open (u := 2) (by norm_num) (hx i hi)
  have p10 : ccw 2 (a 1) (a 0) = true :=
    ccw_chain hc' hX (i := 1) (j := 0) (by norm_num) (by norm_num) (by norm_num)
  have q10 : cnw 2 14 (a 1) (a 0) = true :=
    cnw_chain (K := 2 * 4) (c := 6) hc' hw' hX (i := 1) (j := 0)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have s1 : st1 (a 0) (a 1) = true := by
    simp only [st1, p10, q10, Bool.and_self]
  have p20 : ccw 4 (a 2) (a 0) = true :=
    ccw_chain hc' hX (i := 2) (j := 0) (by norm_num) (by norm_num) (by norm_num)
  have q20 : cnw 4 12 (a 2) (a 0) = true :=
    cnw_chain (K := 2 * 4) (c := 4) hc' hw' hX (i := 2) (j := 0)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have p21 : ccw 2 (a 2) (a 1) = true :=
    ccw_chain hc' hX (i := 2) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  have q21 : cnw 2 14 (a 2) (a 1) = true :=
    cnw_chain (K := 2 * 4) (c := 6) hc' hw' hX (i := 2) (j := 1)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have s2 : st2 (a 0) (a 1) (a 2) = true := by
    simp only [st2, p20, q20, p21, q21, Bool.and_self]
  have p30 : ccw 6 (a 3) (a 0) = true :=
    ccw_chain hc' hX (i := 3) (j := 0) (by norm_num) (by norm_num) (by norm_num)
  have q30 : cnw 6 10 (a 3) (a 0) = true :=
    cnw_chain (K := 2 * 4) (c := 2) hc' hw' hX (i := 3) (j := 0)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have p32 : ccw 2 (a 3) (a 2) = true :=
    ccw_chain hc' hX (i := 3) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  have q32 : cnw 2 14 (a 3) (a 2) = true :=
    cnw_chain (K := 2 * 4) (c := 6) hc' hw' hX (i := 3) (j := 2)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have s3 : st3 (a 0) (a 1) (a 2) (a 3) = true := by
    simp only [st3, p30, q30, p32, q32, Bool.and_self]
  have h := chk_sound (a 0) (a 1) (a 2) (a 3)
    h0
    (ha 1 (by norm_num))
    (ha 2 (by norm_num))
    (ha 3 (by norm_num))
    s1 s2 s3
  rw [div_le_one (by norm_num)]
  exact_mod_cast h

/-- Kernel check: the primal is invariant under the reflection
`(a, b) ↦ (7-a, 7-b)` of cell pairs (i.e. `x ↦ -x`). -/
def symChk : Bool :=
  allBelow 4 fun k => allBelow 8 fun a => allBelow 8 fun b =>
    Nat.beq (G k (Nat.sub 7 a) (Nat.sub 7 b)) (G k a b)

theorem symChk_true : symChk = true := by decide +kernel

theorem G_refl (k a b : ℕ) (hk : k < 4) (ha : a < 8) (hb : b < 8) :
    G k (7 - a) (7 - b) = G k a b :=
  Nat.eq_of_beq_eq_true
    (allBelow_spec (allBelow_spec (allBelow_spec symChk_true k hk) a ha) b hb)

theorem rowN_refl (a0 a1 a2 a3 : ℕ)
    (h0 : a0 < 8)
    (h1 : a1 < 8)
    (h2 : a2 < 8)
    (h3 : a3 < 8) :
    rowN (7 - a0) (7 - a1) (7 - a2) (7 - a3) = rowN a0 a1 a2 a3 := by
  simp (disch := omega) only [rowN, G_refl]

/-- **Primal feasibility on `E_4`**: for `x ∈ E_4` with `x_i` in the open cell `a_i`,
the step functions satisfy Züst's constraint `∑_(i<j) F_(j-i)(x_i, x_j) ≤ 1`.  Cell tuples
with `a_0 ≥ 4` are reduced to `box_feasible_lo` by the reflection `x ↦ -x`. -/
theorem box_feasible (x : ℕ → ℝ) (hc : ∀ m, m < 3 → |x m - x (m + 1)| ≤ 1)
    (hw : |x 3 + x 0| ≤ 1) (a : ℕ → ℕ) (ha : ∀ i, i ≤ 3 → a i < 8)
    (hx : ∀ i, i ≤ 3 → (a i : ℝ) / 2 - (4 : ℕ) / 2 < x i ∧
      x i < ((a i : ℝ) + 1) / 2 - (4 : ℕ) / 2) :
    (rowN (a 0) (a 1) (a 2) (a 3) : ℝ) / 6 ≤ 1 := by
  by_cases h0 : a 0 < 4
  · exact box_feasible_lo x hc hw a ha h0 hx
  have hc2 : ∀ m, m < 3 → |(fun i => -x i) m - (fun i => -x i) (m + 1)| ≤ 1 := by
    intro m hm
    rw [show (fun i => -x i) m - (fun i => -x i) (m + 1) = -(x m - x (m + 1)) by ring,
      abs_neg]
    exact hc m hm
  have hw2 : |(fun i => -x i) 3 + (fun i => -x i) 0| ≤ 1 := by
    rw [show (fun i => -x i) 3 + (fun i => -x i) 0 = -(x 3 + x 0) by ring, abs_neg]
    exact hw
  have ha2 : ∀ i, i ≤ 3 → (fun i => 7 - a i) i < 8 := fun i hi => by
    have := ha i hi
    simp only
    omega
  have hx2 : ∀ i, i ≤ 3 →
      (((fun i => 7 - a i) i : ℕ) : ℝ) / 2 - (4 : ℕ) / 2 <
        (fun i => -x i) i ∧
      (fun i => -x i) i <
        ((((fun i => 7 - a i) i : ℕ) : ℝ) + 1) / 2 - (4 : ℕ) / 2 := by
    intro i hi
    obtain ⟨h1, h2⟩ := hx i hi
    have hai := ha i hi
    have e : (((7 - a i : ℕ)) : ℝ) = 7 - (a i : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    simp only [e]
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have h02 : (fun i => 7 - a i) 0 < 4 := by
    have := ha 0 (by norm_num)
    simp only
    omega
  have hl : (rowN (7 - a 0) (7 - a 1) (7 - a 2) (7 - a 3) : ℝ) / 6 ≤ 1 :=
    box_feasible_lo (fun i => -x i) hc2 hw2 (fun i => 7 - a i) ha2 h02 hx2
  rwa [rowN_refl (a 0) (a 1) (a 2) (a 3)
    (ha 0 (by norm_num)) (ha 1 (by norm_num)) (ha 2 (by norm_num)) (ha 3 (by norm_num))] at hl

/-- Weighted objective numerator `∑_k (n-k) ∑_(a,b) AN k a b · G k a b`. -/
def objN : ℕ :=
  3 * dot2 AN1 G1 +
  2 * dot2 AN2 G2 +
  1 * dot2 AN3 G3

theorem objN_eq : objN = 416 := by decide +kernel

/-- The step function's objective `∑_k (4-k) ∫_(R_k) F_k` equals `26 / 3`. -/
theorem obj_value : (objN : ℝ) / (D * Da) = (26 / 3 : ℝ) := by
  rw [objN_eq]
  norm_num [D, Da]

/-- The calibration lower bound carried by the certified primal value. -/
theorem fill_bound : (1069 / 200 : ℝ) < (Real.pi / 4) ^ 2 * (26 / 3) := by
  have h := Real.pi_gt_d6
  nlinarith [h]

end CertifiedZustSplitN4M05
