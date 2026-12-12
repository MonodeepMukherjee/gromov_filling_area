/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierCoeffLineDeriv

/-!
# Fourier coefficients of a family of 1-Lipschitz functions are 1-Lipschitz

Step M2b-C1 of `plans/clz_unconditional_route.md`. If every slice `y ↦ A y θ` is 1-Lipschitz
and `θ ↦ A y θ` is continuous, then `x ↦ ĉₘ(θ ↦ A x θ)` is 1-Lipschitz.
-/

open MeasureTheory

@[expose] public section

noncomputable section

namespace FourierJordan

theorem lipschitzWith_fourierCoeffOn {E : Type*} [PseudoMetricSpace E] {C : NNReal}
    (A : E → ℝ → ℝ)
    (hcont : ∀ y, Continuous fun θ : ℝ => A y θ) (h1 : ∀ θ, LipschitzWith C fun y => A y θ)
    (m : ℤ) :
    LipschitzWith C fun x => fourierCoeffOn Real.two_pi_pos (fun θ => (A x θ : ℂ)) m := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hi : ∀ z, IntervalIntegrable (fun θ : ℝ =>
      fourier (-m) (θ : AddCircle (2 * Real.pi - 0)) • (A z θ : ℂ)) volume 0 (2 * Real.pi) :=
    fun z => (continuous_fourier_mul m (hcont z)).intervalIntegrable _ _
  rw [dist_eq_norm, fourierCoeffOn_eq_integral _ _ Real.two_pi_pos,
    fourierCoeffOn_eq_integral _ _ Real.two_pi_pos, ← smul_sub,
    ← intervalIntegral.integral_sub (hi x) (hi y), norm_smul]
  have hb : ‖∫ θ in (0 : ℝ)..2 * Real.pi,
      (fourier (-m) (θ : AddCircle (2 * Real.pi - 0)) • (A x θ : ℂ) -
        fourier (-m) (θ : AddCircle (2 * Real.pi - 0)) • (A y θ : ℂ))‖ ≤
      C * dist x y * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [← smul_sub, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hn : ‖fourier (-m) (θ : AddCircle (2 * Real.pi - 0))‖ = 1 := by
      rw [fourier_apply]
      exact Circle.norm_coe _
    rw [hn, one_mul, ← Real.dist_eq]
    simpa using (h1 θ).dist_le_mul x y
  have hpos : (0 : ℝ) < 2 * Real.pi - 0 := by simpa using Real.two_pi_pos
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc 1 / (2 * Real.pi - 0) * _ ≤
        1 / (2 * Real.pi - 0) * (C * dist x y * |2 * Real.pi - 0|) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
        rw [abs_of_pos hpos]
        field_simp

end FourierJordan

end

end
