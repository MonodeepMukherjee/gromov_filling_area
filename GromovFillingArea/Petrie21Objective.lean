/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Rim
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The integer objective of the Petrie-cube calibration

The kernel evaluates the twenty boundary sums `fastVal k`. Their total is
`obj8 = 2260119624 = 8 · 282514953` (`obj8_eq`), and with the certified constant `1048731` this
gives the area bound `6.0289` (`area_numeric`).
-/

@[expose] public section

namespace Petrie21Rim

theorem fastVal_1 : fastVal 1 = 9260032 := by decide +kernel
theorem fastVal_2 : fastVal 2 = 7483600 := by decide +kernel
theorem fastVal_3 : fastVal 3 = 9951096 := by decide +kernel
theorem fastVal_4 : fastVal 4 = 10048816 := by decide +kernel
theorem fastVal_5 : fastVal 5 = 15732616 := by decide +kernel
theorem fastVal_6 : fastVal 6 = 4217320 := by decide +kernel
theorem fastVal_7 : fastVal 7 = -6217304 := by decide +kernel
theorem fastVal_8 : fastVal 8 = 10754200 := by decide +kernel
theorem fastVal_9 : fastVal 9 = 14878368 := by decide +kernel
theorem fastVal_10 : fastVal 10 = 31516000 := by decide +kernel
theorem fastVal_11 : fastVal 11 = 31516000 := by decide +kernel
theorem fastVal_12 : fastVal 12 = 14878368 := by decide +kernel
theorem fastVal_13 : fastVal 13 = 10754200 := by decide +kernel
theorem fastVal_14 : fastVal 14 = -6217304 := by decide +kernel
theorem fastVal_15 : fastVal 15 = 4217320 := by decide +kernel
theorem fastVal_16 : fastVal 16 = 15732616 := by decide +kernel
theorem fastVal_17 : fastVal 17 = 10048816 := by decide +kernel
theorem fastVal_18 : fastVal 18 = 9951096 := by decide +kernel
theorem fastVal_19 : fastVal 19 = 7483600 := by decide +kernel
theorem fastVal_20 : fastVal 20 = 9260032 := by decide +kernel

theorem obj8_eq : obj8 = 2260119624 := by
  have h : ∀ i ∈ Finset.range 21, (∑ j ∈ Finset.range 21, if i < j then pairVal i j else 0) =
      ∑ j ∈ Finset.range 21, if i < j then fastVal (j - i) else 0 := fun i _ =>
    Finset.sum_congr rfl fun j _ => by
      split_ifs with hij
      · rw [← pairVal_eq_fast, ← pairVal_eq i (j - i), Nat.add_sub_cancel' hij.le]
      · rfl
  unfold obj8
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [fastVal_1, fastVal_2, fastVal_3, fastVal_4, fastVal_5, fastVal_6,
    fastVal_7, fastVal_8, fastVal_9, fastVal_10, fastVal_11, fastVal_12,
    fastVal_13, fastVal_14, fastVal_15, fastVal_16, fastVal_17, fastVal_18,
    fastVal_19, fastVal_20]

/-- **The final arithmetic.** `(π/21)² · obj/C ≥ 6.0289` with `obj/C = 282514953/1048731`. -/
theorem area_numeric : (6.0289 : ℝ) ≤ (Real.pi / 21) ^ 2 * (282514953 / 1048731) := by
  have h := Real.pi_gt_d20
  have h2 : (3.14159265358979323846 / 21 : ℝ) ^ 2 ≤ (Real.pi / 21) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h3 := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 282514953 / 1048731)
  norm_num at h3 ⊢
  linarith

end Petrie21Rim
