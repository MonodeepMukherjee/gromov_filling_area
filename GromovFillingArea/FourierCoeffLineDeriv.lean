/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierGradientEnergy
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Differentiating Fourier coefficients along a line

Step M2b-B1 of `plans/clz_unconditional_route.md`. For `A : E → ℝ → ℝ` jointly continuous with
every slice `y ↦ A y θ` 1-Lipschitz, and `x₀` a point where `y ↦ A y θ` is differentiable for
almost every `θ`, the map `t ↦ ĉₘ(θ ↦ A (x₀ + t w) θ)` has derivative
`ĉₘ(θ ↦ D_θ w)` at `t = 0`, where `D_θ = fderiv (A · θ) x₀`.
-/

open MeasureTheory Set Metric

@[expose] public section

noncomputable section

namespace FourierJordan

/-- The Fourier-coefficient integrand is continuous in `θ`. -/
theorem continuous_fourier_mul (m : ℤ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun θ : ℝ => fourier (-m) (θ : AddCircle (2 * Real.pi - 0)) • (g θ : ℂ) := by
  have h1 : Continuous fun θ : ℝ => fourier (-m) (θ : AddCircle (2 * Real.pi - 0)) :=
    (fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)
  exact h1.smul (Complex.continuous_ofReal.comp hg)

/-- **Derivative of a Fourier coefficient along a line.** -/
theorem hasDerivAt_fourierCoeffOn_line {C : NNReal} (A : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (hc : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => A p.1 p.2)
    (h1 : ∀ θ, LipschitzWith C fun y => A y θ) (x₀ w : EuclideanSpace ℝ (Fin 2))
    (hd : ∀ᵐ θ ∂(volume : Measure ℝ), DifferentiableAt ℝ (fun y => A y θ) x₀) (m : ℤ) :
    HasDerivAt (fun t : ℝ => fourierCoeffOn Real.two_pi_pos
        (fun θ => (A (x₀ + t • w) θ : ℂ)) m)
      (fourierCoeffOn Real.two_pi_pos
        (fun θ => ((fderiv ℝ (fun y => A y θ) x₀ w : ℝ) : ℂ)) m) 0 := by
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)) with hμ
  have hcont : ∀ t : ℝ, Continuous fun θ : ℝ => A (x₀ + t • w) θ := fun t =>
    hc.comp (continuous_const.prodMk continuous_id)
  have hk : Continuous fun θ : ℝ => fourier (-m) (θ : AddCircle (2 * Real.pi - 0)) :=
    (fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)
  have hnorm : ∀ θ : ℝ, ‖fourier (-m) (θ : AddCircle (2 * Real.pi - 0))‖ = 1 := fun θ => by
    rw [fourier_apply]
    exact Circle.norm_coe _
  have hD : Measurable fun θ : ℝ => fderiv ℝ (fun y => A y θ) x₀ w :=
    (measurable_fderiv_apply_const_with_param ℝ
      (f := fun (θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) => A y θ)
      (hc.comp continuous_swap) w).comp (measurable_id.prodMk measurable_const)
  have hlip : ∀ θ₀ : ℝ, LipschitzWith (Real.nnabs ((C : ℝ) * ‖w‖)) fun t : ℝ =>
      fourier (-m) (θ₀ : AddCircle (2 * Real.pi - 0)) • (A (x₀ + t • w) θ₀ : ℂ) := by
    intro θ₀
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, hnorm, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, Real.coe_nnabs, Real.dist_eq]
    have := (h1 θ₀).dist_le_mul (x₀ + s • w) (x₀ + t • w)
    rw [Real.dist_eq, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul,
      Real.norm_eq_abs] at this
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (C : ℝ) * ‖w‖)]
    nlinarith [this, abs_nonneg (s - t), norm_nonneg w]
  have hFd : ∀ᵐ θ : ℝ ∂μ, HasDerivAt
      (fun t : ℝ => fourier (-m) (θ : AddCircle (2 * Real.pi - 0)) • (A (x₀ + t • w) θ : ℂ))
      (fourier (-m) (θ : AddCircle (2 * Real.pi - 0)) •
        ((fderiv ℝ (fun y => A y θ) x₀ w : ℝ) : ℂ)) 0 := by
    filter_upwards [ae_restrict_of_ae hd] with θ hθ
    have hl : HasDerivAt (fun t : ℝ => x₀ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x₀
    have hf : HasFDerivAt (fun y => A y θ) (fderiv ℝ (fun y => A y θ) x₀)
        (x₀ + (0 : ℝ) • w) := by simpa using hθ.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => ((A (x₀ + t • w) θ : ℝ) : ℂ))
        (((fderiv ℝ (fun y => A y θ) x₀ w : ℝ)) : ℂ) 0 :=
      by
        have h3 := hf.comp_hasDerivAt (0 : ℝ) hl
        exact HasDerivAt.ofReal_comp h3
    exact HasDerivAt.const_smul (fourier (-m) (θ : AddCircle (2 * Real.pi - 0))) h2
  have hint : Integrable (fun θ : ℝ =>
      fourier (-m) (θ : AddCircle (2 * Real.pi - 0)) • (A (x₀ + (0 : ℝ) • w) θ : ℂ)) μ :=
    ((continuous_fourier_mul m (hcont 0)).integrableOn_Icc (a := 0) (b := 2 * Real.pi)).mono_set
      Ioc_subset_Icc_self
  have hF'm : AEStronglyMeasurable (fun θ : ℝ =>
      fourier (-m) (θ : AddCircle (2 * Real.pi - 0)) •
        ((fderiv ℝ (fun y => A y θ) x₀ w : ℝ) : ℂ)) μ :=
    hk.aestronglyMeasurable.smul (Complex.measurable_ofReal.comp hD).aestronglyMeasurable
  obtain ⟨-, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ)
    (F := fun (t : ℝ) (θ : ℝ) =>
      fourier (-m) (θ : AddCircle (2 * Real.pi - 0)) • (A (x₀ + t • w) θ : ℂ))
    (bound := fun _ => (C : ℝ) * ‖w‖) (x₀ := (0 : ℝ)) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (continuous_fourier_mul m (hcont t)).aestronglyMeasurable)
    hint hF'm (Filter.Eventually.of_forall fun θ => (hlip θ).lipschitzOnWith)
    (integrable_const _) hFd
  simp_rw [fourierCoeffOn_eq_integral _ _ Real.two_pi_pos,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact hder.const_smul (1 / (2 * Real.pi - 0) : ℝ)

end FourierJordan

end

end
