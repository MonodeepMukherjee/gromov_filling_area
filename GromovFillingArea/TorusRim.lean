/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.TorusObjective

/-!
# Realizing the integer rim values by piecewise-linear boundary functions

`interpZ i s` is the piecewise-linear interpolation of the integer rim values `uZ i m` on the
rim `[0, 24]`. It is affine on every unit interval, takes the values `uZ i m` at the integers,
and so satisfies the hypotheses of `TorusObjective.rim_integral`. Therefore the boundary
integrals of the unit ramps of these functions add up to the integer objective `obj2 / 2`.
-/

@[expose] public section

namespace TorusRim

open TorusObjective TorusBoundary Set MeasureTheory intervalIntegral

/-- The piecewise-linear interpolation of the integer rim values `uZ i`. -/
noncomputable def interpZ (i : ℤ) (s : ℝ) : ℝ :=
  (uZ i ⌊s⌋ : ℝ) + ((uZ i (⌊s⌋ + 1) : ℝ) - uZ i ⌊s⌋) * (s - ⌊s⌋)

theorem interpZ_affine (i : ℤ) {m : ℕ} :
    ∃ p q : ℝ, ∀ t ∈ Icc (m : ℝ) ((m : ℝ) + 1), interpZ i t = p + q * t := by
  refine ⟨(uZ i m : ℝ) - ((uZ i ((m : ℤ) + 1) : ℝ) - uZ i m) * m,
    (uZ i ((m : ℤ) + 1) : ℝ) - uZ i m, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.2 with h | h
  · have hf : ⌊t⌋ = (m : ℤ) + 1 :=
      Int.floor_eq_iff.2 ⟨by rw [h]; push_cast; linarith, by rw [h]; push_cast; linarith⟩
    unfold interpZ
    rw [hf, h]
    push_cast
    ring
  · have hf : ⌊t⌋ = (m : ℤ) :=
      Int.floor_eq_iff.2 ⟨by push_cast; exact ht.1, by push_cast; linarith⟩
    unfold interpZ
    rw [hf]
    push_cast
    ring

theorem interpZ_val (i : ℤ) (m : ℕ) : interpZ i m = uZ i m := by
  unfold interpZ
  rw [Int.floor_natCast]
  simp

/-- **The rim integral of the realized boundary functions.** -/
theorem rim_realized (i j a b : ℤ) :
    ∫ s in (0 : ℝ)..24, clampc a (interpZ i s) * deriv (fun t => clampc b (interpZ j t)) s =
      (twoJZ i j a b : ℝ) / 2 := by
  refine rim_integral i j a b (fun m _ => interpZ_affine i) (fun m _ => interpZ_affine j)
    (fun m _ => interpZ_val i m) (fun m _ => interpZ_val j m)

/-- **The boundary total.** Summing the boundary integrals of the realized calibration form
over the pairs `i < j` and the cells `a, b` gives `obj2 / 2`. -/
theorem boundary_total :
    ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 12, (if i < j then
      ∑ a ∈ Finset.range 12, ∑ b ∈ Finset.range 12, (wtZ (j - i) a b : ℝ) *
        ∫ s in (0 : ℝ)..24, clampc ((a : ℤ) - 6) (interpZ (i : ℤ) s) *
          deriv (fun t => clampc ((b : ℤ) - 6) (interpZ (j : ℤ) t)) s
      else 0) = (obj2 : ℝ) / 2 := by
  simp only [rim_realized]
  unfold obj2 pairVal
  push_cast
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [Finset.sum_div, mul_div_assoc]
  · simp

end TorusRim
