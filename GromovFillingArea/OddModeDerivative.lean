/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Basic

/-!
# Differentiating a Fourier coefficient under the integral (step M2b)

Step M2b of `plans/clz_unconditional_route.md`. Let `u_θ : H → ℝ` be a family of
1-Lipschitz functions (distance functions in Chen–Li–Zhong) and `w θ` a bounded complex weight
(`e^{-imθ}`). If `u_θ` has derivative `L θ` at `x₀` for a.e. `θ`, then the coefficient
`f(x) = ∫ u_θ(x) • w θ dθ` has derivative `∫ (L θ).smulRight (w θ) dθ` at `x₀`, and the
gradient family is integrable. So the gradient of the `m`-th Fourier mode of `u_θ` is the
`m`-th Fourier coefficient of the gradients `∇u_θ`, which is what M2a needs.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace FourierJordan

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
/-- A 1-Lipschitz function times a weight of norm `≤ 1` is 1-Lipschitz. -/
theorem lipschitzWith_smul_const {f : H → ℝ} (hf : LipschitzWith 1 f) {c : ℂ}
    (hc : ‖c‖ ≤ 1) : LipschitzWith 1 (fun x => f x • c) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_one, one_mul]
  calc ‖f x - f y‖ * ‖c‖ ≤ ‖f x - f y‖ * 1 := by gcongr
    _ = dist (f x) (f y) := by rw [mul_one, dist_eq_norm]
    _ ≤ dist x y := by simpa using hf.dist_le_mul x y

/-- **M2b.** The derivative of a weighted coefficient of a 1-Lipschitz family is the weighted
coefficient of the derivatives. -/
theorem hasFDerivAt_integral_smul_of_lipschitz (u : α → H → ℝ) (w : α → ℂ)
    (L : α → H →L[ℝ] ℝ) (x₀ : H)
    (hu_meas : ∀ x, AEStronglyMeasurable (fun a => u a x) μ)
    (hu_int : Integrable (fun a => u a x₀) μ)
    (hw_meas : AEStronglyMeasurable w μ) (hw : ∀ a, ‖w a‖ ≤ 1)
    (hL_meas : AEStronglyMeasurable L μ) (hlip : ∀ a, LipschitzWith 1 (u a))
    (hdiff : ∀ᵐ a ∂μ, HasFDerivAt (u a) (L a) x₀) :
    Integrable (fun a => (L a).smulRight (w a)) μ ∧
      HasFDerivAt (fun x => ∫ a, u a x • w a ∂μ)
        (∫ a, (L a).smulRight (w a) ∂μ) x₀ := by
  have hF_meas : ∀ x, AEStronglyMeasurable (fun a => u a x • w a) μ :=
    fun x => (hu_meas x).smul hw_meas
  have hF_int : Integrable (fun a => u a x₀ • w a) μ := by
    refine hu_int.mono (hF_meas x₀) (ae_of_all _ fun a => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hw a)
  have hF'_meas : AEStronglyMeasurable (fun a => (L a).smulRight (w a)) μ :=
    (ContinuousLinearMap.smulRightL ℝ H ℂ).continuous₂.comp_aestronglyMeasurable₂
      hL_meas hw_meas
  refine hasFDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => (1 : ℝ))
    (s := Set.univ) Filter.univ_mem (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    (Filter.Eventually.of_forall fun a => ?_) (integrable_const _)
    (hdiff.mono fun a ha => ha.smul_const (w a))
  simpa using (lipschitzWith_smul_const (hlip a) (hw a)).lipschitzOnWith (s := Set.univ)

end FourierJordan
