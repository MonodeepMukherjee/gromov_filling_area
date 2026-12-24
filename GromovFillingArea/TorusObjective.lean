/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.TorusWalk
public import GromovFillingArea.TorusBoundary
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The integer objective of the torus calibration

The rim functions of the torus calibration take the integer values `uZ i m` at the integers
`m`, where `uZ i m = tentZ (m - i) - 6` and `tentZ n = min (n mod 24) (24 - n mod 24)`. The
trapezoid sums of `GromovFillingArea.TorusBoundary` evaluate, for each pair `i < j` and each
pair of cells `a, b`, to `twoJZ i j (a-6) (b-6)`. The weighted total `obj2` is computed by the
kernel, and `rim_integral` relates the boundary integrals to it.
-/

@[expose] public section

namespace TorusObjective

open TorusCalibration TorusBoundary Finset Set MeasureTheory intervalIntegral

/-- The triangle wave of period `24` with values in `[0, 12]`. -/
def tentZ (n : ℤ) : ℤ := min (n % 24) (24 - n % 24)

/-- The integer rim value of the `i`-th boundary function at the integer `m`. -/
def uZ (i m : ℤ) : ℤ := tentZ (m - i) - 6

/-- The integer unit ramp at `c`. -/
def clampZ (c n : ℤ) : ℤ := max 0 (min 1 (n - c))

theorem clampc_cast (c n : ℤ) : clampc c (n : ℝ) = (clampZ c n : ℝ) := by
  simp [clampc, clampZ]

theorem tentZ_step (n : ℤ) : tentZ (n + 1) - tentZ n ≤ 1 ∧ tentZ n - tentZ (n + 1) ≤ 1 := by
  unfold tentZ
  omega

theorem uZ_step (i m : ℤ) : uZ i (m + 1) - uZ i m ≤ 1 ∧ uZ i m - uZ i (m + 1) ≤ 1 := by
  have h := tentZ_step (m - i)
  unfold uZ
  rw [show m + 1 - i = m - i + 1 by ring]
  constructor <;> linarith [h.1, h.2]

/-- The trapezoid sum for the pair of boundary functions `i`, `j` and the cells `a`, `b`,
twice. -/
def twoJZ (i j a b : ℤ) : ℤ :=
  ∑ m ∈ range 24, (clampZ a (uZ i m) + clampZ a (uZ i ((m + 1 : ℕ) : ℤ))) *
    (clampZ b (uZ j ((m + 1 : ℕ) : ℤ)) - clampZ b (uZ j m))

/-- The packed weight table as an integer. -/
noncomputable def wtZ (k a b : ℕ) : ℤ := (wt k a b : ℤ) - 32768

/-- The weighted trapezoid total for the pair `i < j`. -/
noncomputable def pairVal (i j : ℕ) : ℤ :=
  ∑ a ∈ range 12, ∑ b ∈ range 12,
    wtZ (j - i) a b * twoJZ i j ((a : ℤ) - 6) ((b : ℤ) - 6)

theorem pairVal_0_1 : pairVal 0 1 = 2250070 := by decide +kernel
theorem pairVal_0_2 : pairVal 0 2 = 1354620 := by decide +kernel
theorem pairVal_0_3 : pairVal 0 3 = 2554420 := by decide +kernel
theorem pairVal_0_4 : pairVal 0 4 = 2728280 := by decide +kernel
theorem pairVal_0_5 : pairVal 0 5 = 2877150 := by decide +kernel
theorem pairVal_0_6 : pairVal 0 6 = 6646056 := by decide +kernel
theorem pairVal_0_7 : pairVal 0 7 = 2877150 := by decide +kernel
theorem pairVal_0_8 : pairVal 0 8 = 2728280 := by decide +kernel
theorem pairVal_0_9 : pairVal 0 9 = 2554420 := by decide +kernel
theorem pairVal_0_10 : pairVal 0 10 = 1354620 := by decide +kernel
theorem pairVal_0_11 : pairVal 0 11 = 2250070 := by decide +kernel
theorem pairVal_1_2 : pairVal 1 2 = 2250070 := by decide +kernel
theorem pairVal_1_3 : pairVal 1 3 = 1354620 := by decide +kernel
theorem pairVal_1_4 : pairVal 1 4 = 2554420 := by decide +kernel
theorem pairVal_1_5 : pairVal 1 5 = 2728280 := by decide +kernel
theorem pairVal_1_6 : pairVal 1 6 = 2877150 := by decide +kernel
theorem pairVal_1_7 : pairVal 1 7 = 6646056 := by decide +kernel
theorem pairVal_1_8 : pairVal 1 8 = 2877150 := by decide +kernel
theorem pairVal_1_9 : pairVal 1 9 = 2728280 := by decide +kernel
theorem pairVal_1_10 : pairVal 1 10 = 2554420 := by decide +kernel
theorem pairVal_1_11 : pairVal 1 11 = 1354620 := by decide +kernel
theorem pairVal_2_3 : pairVal 2 3 = 2250070 := by decide +kernel
theorem pairVal_2_4 : pairVal 2 4 = 1354620 := by decide +kernel
theorem pairVal_2_5 : pairVal 2 5 = 2554420 := by decide +kernel
theorem pairVal_2_6 : pairVal 2 6 = 2728280 := by decide +kernel
theorem pairVal_2_7 : pairVal 2 7 = 2877150 := by decide +kernel
theorem pairVal_2_8 : pairVal 2 8 = 6646056 := by decide +kernel
theorem pairVal_2_9 : pairVal 2 9 = 2877150 := by decide +kernel
theorem pairVal_2_10 : pairVal 2 10 = 2728280 := by decide +kernel
theorem pairVal_2_11 : pairVal 2 11 = 2554420 := by decide +kernel
theorem pairVal_3_4 : pairVal 3 4 = 2250070 := by decide +kernel
theorem pairVal_3_5 : pairVal 3 5 = 1354620 := by decide +kernel
theorem pairVal_3_6 : pairVal 3 6 = 2554420 := by decide +kernel
theorem pairVal_3_7 : pairVal 3 7 = 2728280 := by decide +kernel
theorem pairVal_3_8 : pairVal 3 8 = 2877150 := by decide +kernel
theorem pairVal_3_9 : pairVal 3 9 = 6646056 := by decide +kernel
theorem pairVal_3_10 : pairVal 3 10 = 2877150 := by decide +kernel
theorem pairVal_3_11 : pairVal 3 11 = 2728280 := by decide +kernel
theorem pairVal_4_5 : pairVal 4 5 = 2250070 := by decide +kernel
theorem pairVal_4_6 : pairVal 4 6 = 1354620 := by decide +kernel
theorem pairVal_4_7 : pairVal 4 7 = 2554420 := by decide +kernel
theorem pairVal_4_8 : pairVal 4 8 = 2728280 := by decide +kernel
theorem pairVal_4_9 : pairVal 4 9 = 2877150 := by decide +kernel
theorem pairVal_4_10 : pairVal 4 10 = 6646056 := by decide +kernel
theorem pairVal_4_11 : pairVal 4 11 = 2877150 := by decide +kernel
theorem pairVal_5_6 : pairVal 5 6 = 2250070 := by decide +kernel
theorem pairVal_5_7 : pairVal 5 7 = 1354620 := by decide +kernel
theorem pairVal_5_8 : pairVal 5 8 = 2554420 := by decide +kernel
theorem pairVal_5_9 : pairVal 5 9 = 2728280 := by decide +kernel
theorem pairVal_5_10 : pairVal 5 10 = 2877150 := by decide +kernel
theorem pairVal_5_11 : pairVal 5 11 = 6646056 := by decide +kernel
theorem pairVal_6_7 : pairVal 6 7 = 2250070 := by decide +kernel
theorem pairVal_6_8 : pairVal 6 8 = 1354620 := by decide +kernel
theorem pairVal_6_9 : pairVal 6 9 = 2554420 := by decide +kernel
theorem pairVal_6_10 : pairVal 6 10 = 2728280 := by decide +kernel
theorem pairVal_6_11 : pairVal 6 11 = 2877150 := by decide +kernel
theorem pairVal_7_8 : pairVal 7 8 = 2250070 := by decide +kernel
theorem pairVal_7_9 : pairVal 7 9 = 1354620 := by decide +kernel
theorem pairVal_7_10 : pairVal 7 10 = 2554420 := by decide +kernel
theorem pairVal_7_11 : pairVal 7 11 = 2728280 := by decide +kernel
theorem pairVal_8_9 : pairVal 8 9 = 2250070 := by decide +kernel
theorem pairVal_8_10 : pairVal 8 10 = 1354620 := by decide +kernel
theorem pairVal_8_11 : pairVal 8 11 = 2554420 := by decide +kernel
theorem pairVal_9_10 : pairVal 9 10 = 2250070 := by decide +kernel
theorem pairVal_9_11 : pairVal 9 11 = 1354620 := by decide +kernel
theorem pairVal_10_11 : pairVal 10 11 = 2250070 := by decide +kernel

/-- The integer objective, twice the weighted sum of the trapezoid sums. -/
noncomputable def obj2 : ℤ :=
  ∑ i ∈ range 12, ∑ j ∈ range 12, if i < j then pairVal i j else 0

theorem obj2_eq : obj2 = 181050816 := by
  unfold obj2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [pairVal_0_1, pairVal_0_2, pairVal_0_3, pairVal_0_4, pairVal_0_5, pairVal_0_6,
    pairVal_0_7, pairVal_0_8, pairVal_0_9, pairVal_0_10, pairVal_0_11, pairVal_1_2,
    pairVal_1_3, pairVal_1_4, pairVal_1_5, pairVal_1_6, pairVal_1_7, pairVal_1_8, pairVal_1_9,
    pairVal_1_10, pairVal_1_11, pairVal_2_3, pairVal_2_4, pairVal_2_5, pairVal_2_6,
    pairVal_2_7, pairVal_2_8, pairVal_2_9, pairVal_2_10, pairVal_2_11, pairVal_3_4,
    pairVal_3_5, pairVal_3_6, pairVal_3_7, pairVal_3_8, pairVal_3_9, pairVal_3_10,
    pairVal_3_11, pairVal_4_5, pairVal_4_6, pairVal_4_7, pairVal_4_8, pairVal_4_9,
    pairVal_4_10, pairVal_4_11, pairVal_5_6, pairVal_5_7, pairVal_5_8, pairVal_5_9,
    pairVal_5_10, pairVal_5_11, pairVal_6_7, pairVal_6_8, pairVal_6_9, pairVal_6_10,
    pairVal_6_11, pairVal_7_8, pairVal_7_9, pairVal_7_10, pairVal_7_11, pairVal_8_9,
    pairVal_8_10, pairVal_8_11, pairVal_9_10, pairVal_9_11, pairVal_10_11]

/-- **Rim integral.** For boundary functions with the integer values `uZ i`, `uZ j` at the
integers, the boundary integral of the unit ramps is the trapezoid sum divided by two. -/
theorem rim_integral (i j a b : ℤ) {u v : ℝ → ℝ}
    (hu : ∀ m : ℕ, m < 24 → ∃ p q : ℝ, ∀ t ∈ Icc (m : ℝ) (m + 1), u t = p + q * t)
    (hv : ∀ m : ℕ, m < 24 → ∃ r w : ℝ, ∀ t ∈ Icc (m : ℝ) (m + 1), v t = r + w * t)
    (hun : ∀ m : ℕ, m ≤ 24 → u m = (uZ i m : ℝ))
    (hvn : ∀ m : ℕ, m ≤ 24 → v m = (uZ j m : ℝ)) :
    ∫ s in (0 : ℝ)..24, clampc a (u s) * deriv (fun t => clampc b (v t)) s =
      (twoJZ i j a b : ℝ) / 2 := by
  have hstep : ∀ m : ℕ, m < 24 → u ((m : ℝ) + 1) - u m ≤ 1 ∧ u m - u ((m : ℝ) + 1) ≤ 1 := by
    intro m hm
    have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have h1 := hun (m + 1) (by omega)
    rw [hc] at h1
    have h2 := hun m (by omega)
    have hz := uZ_step i (m : ℤ)
    have hz' : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    rw [hz'] at h1
    rw [h1, h2]
    exact ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩
  have hstepv : ∀ m : ℕ, m < 24 → v ((m : ℝ) + 1) - v m ≤ 1 ∧ v m - v ((m : ℝ) + 1) ≤ 1 := by
    intro m hm
    have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have h1 := hvn (m + 1) (by omega)
    rw [hc] at h1
    have h2 := hvn m (by omega)
    have hz := uZ_step j (m : ℤ)
    have hz' : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    rw [hz'] at h1
    rw [h1, h2]
    exact ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩
  rw [rim_trapezoid a b hu hv (fun m hm => ⟨uZ i m, hun m hm⟩)
    (fun m hm => ⟨uZ j m, hvn m hm⟩) hstep hstepv]
  have hsum : (twoJZ i j a b : ℝ) = ∑ m ∈ range 24,
      ((clampZ a (uZ i m) + clampZ a (uZ i ((m + 1 : ℕ) : ℤ))) *
        (clampZ b (uZ j ((m + 1 : ℕ) : ℤ)) - clampZ b (uZ j m)) : ℤ) := by
    unfold twoJZ
    push_cast
    rfl
  rw [hsum, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m < 24 := Finset.mem_range.1 hm
  rw [hun m (by omega), hun (m + 1) (by omega), hvn m (by omega), hvn (m + 1) (by omega)]
  simp only [clampc_cast]
  push_cast
  ring

/-- **The final arithmetic.** `(π/12)² · (obj/C) ≥ 5.917`, where `obj/C = 90525408/1048578`. -/
theorem area_numeric : (5.917 : ℝ) ≤ (Real.pi / 12) ^ 2 * (90525408 / 1048578) := by
  have h := Real.pi_gt_d6
  have h2 : (3.141592 / 12 : ℝ) ^ 2 ≤ (Real.pi / 12) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h3 := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 90525408 / 1048578)
  norm_num at h3 ⊢
  linarith

end TorusObjective
