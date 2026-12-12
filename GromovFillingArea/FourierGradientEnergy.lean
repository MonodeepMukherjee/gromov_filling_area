/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.OddEnergyHalf
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Odd Fourier energy of a unit-bounded gradient pair

Step M2b-A of `plans/clz_unconditional_route.md`. Let `v₁, v₂ : ℝ → ℝ` be measurable with
`v₁² + v₂² ≤ 1` (the two components of a gradient of norm at most one, as a function of the
boundary parameter `θ ∈ (0, 2π]`) and let `ĉᵢ(n)` be the Fourier coefficients of `vᵢ` on
`(0, 2π]`. Then
`∑ₖ ‖ĉ₁(2k+1)‖² + ∑ₖ ‖ĉ₂(2k+1)‖² ≤ 1/2`.
This needs Parseval (Mathlib), conjugate symmetry of real functions, and `OddEnergyHalf`.
-/

open MeasureTheory intervalIntegral

@[expose] public section

noncomputable section

namespace FourierJordan

/-- Real functions have conjugate-symmetric Fourier coefficients. -/
theorem norm_fourierCoeffOn_neg (g : ℝ → ℝ) {a b : ℝ} (hab : a < b) (n : ℤ) :
    ‖fourierCoeffOn hab (fun x => (g x : ℂ)) (-n)‖ =
      ‖fourierCoeffOn hab (fun x => (g x : ℂ)) n‖ := by
  have := Fact.mk (by linarith : 0 < b - a)
  rw [fourierCoeffOn_eq_integral _ _ hab, fourierCoeffOn_eq_integral _ _ hab]
  simp only [norm_smul]
  congr 1
  have key : ∫ x in a..b, fourier (-(-n)) (x : AddCircle (b - a)) • (g x : ℂ) =
      (starRingEnd ℂ) (∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • (g x : ℂ)) := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp
  rw [key, RCLike.norm_conj]

/-- Parseval for a measurable function with `v² ≤ 1` on `(0, 2π]`. -/
theorem hasSum_sq_of_sq_le_one (v : ℝ → ℝ) (hm : Measurable v) (hb : ∀ θ, v θ ^ 2 ≤ 1) :
    HasSum (fun n : ℤ => ‖fourierCoeffOn Real.two_pi_pos (fun x => (v x : ℂ)) n‖ ^ 2)
      ((2 * Real.pi - 0)⁻¹ • ∫ x in (0 : ℝ)..2 * Real.pi, ‖(v x : ℂ)‖ ^ 2) := by
  apply hasSum_sq_fourierCoeffOn Real.two_pi_pos
  refine MemLp.of_bound (C := 1)
    (Complex.measurable_ofReal.comp hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [hb x])

/-- **Parseval + odd symmetry for a unit-bounded gradient pair.** -/
theorem odd_energy_gradient_le (v₁ v₂ : ℝ → ℝ) (m₁ : Measurable v₁) (m₂ : Measurable v₂)
    (hv : ∀ θ, v₁ θ ^ 2 + v₂ θ ^ 2 ≤ 1) :
    ∑' k : ℕ, ‖fourierCoeffOn Real.two_pi_pos (fun x => (v₁ x : ℂ)) (2 * (k : ℤ) + 1)‖ ^ 2 +
      ∑' k : ℕ, ‖fourierCoeffOn Real.two_pi_pos (fun x => (v₂ x : ℂ)) (2 * (k : ℤ) + 1)‖ ^ 2
        ≤ 1 / 2 := by
  have b1 : ∀ θ, v₁ θ ^ 2 ≤ 1 := fun θ => by nlinarith [hv θ, sq_nonneg (v₂ θ)]
  have b2 : ∀ θ, v₂ θ ^ 2 ≤ 1 := fun θ => by nlinarith [hv θ, sq_nonneg (v₁ θ)]
  obtain ⟨-, h1⟩ := odd_pos_energy_le (hasSum_sq_of_sq_le_one v₁ m₁ b1)
    (norm_fourierCoeffOn_neg v₁ Real.two_pi_pos)
  obtain ⟨-, h2⟩ := odd_pos_energy_le (hasSum_sq_of_sq_le_one v₂ m₂ b2)
    (norm_fourierCoeffOn_neg v₂ Real.two_pi_pos)
  have hint : ∀ (v : ℝ → ℝ), Measurable v → (∀ θ, v θ ^ 2 ≤ 1) →
      IntervalIntegrable (fun x => v x ^ 2) volume 0 (2 * Real.pi) := fun v hm hb =>
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' (hm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        simpa [abs_of_nonneg (sq_nonneg (v x))] using hb x)
  have hi1 := hint v₁ m₁ b1
  have hi2 := hint v₂ m₂ b2
  have hle : ∫ x in (0 : ℝ)..2 * Real.pi, (v₁ x ^ 2 + v₂ x ^ 2) ≤ 2 * Real.pi := by
    have := intervalIntegral.integral_mono_on Real.two_pi_pos.le (hi1.add hi2)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => hv x)
    simpa using this
  rw [intervalIntegral.integral_add hi1 hi2] at hle
  have hS : (2 * Real.pi - 0)⁻¹ • (∫ x in (0 : ℝ)..2 * Real.pi, ‖(v₁ x : ℂ)‖ ^ 2) +
      (2 * Real.pi - 0)⁻¹ • (∫ x in (0 : ℝ)..2 * Real.pi, ‖(v₂ x : ℂ)‖ ^ 2) ≤ 1 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul, sub_zero]
    rw [← mul_add]
    calc _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  linarith

end FourierJordan

end

end
