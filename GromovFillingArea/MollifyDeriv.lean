/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.LipschitzMollify
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Derivative of a mollified Lipschitz function (step B of Green's theorem for Lipschitz maps)

For `K`-Lipschitz `f : ℝ × ℝ → ℝ` and the mollifier `φ_ε` of `LipschitzMollify`,
`D(φ_ε ⋆ f)(x) v = ∫ φ_ε(t) · Df(x - t) v dt`, where `Df` is the derivative of `f`, which
exists almost everywhere (Rademacher). Proof: the difference quotients of `φ_ε ⋆ f` are the
integrals of `φ_ε(t)` times the difference quotients of `f` at `x - t`; these are bounded by
`φ_ε(t) K ‖v‖` and converge for a.e. `t`, so dominated convergence applies.

This is step B of the Lipschitz case of `GreenBox.integral_jac_eq_of_tendsto` (Ivanov route,
M3b). Step C (a.e. convergence of `D(φ_ε ⋆ f)` as `ε → 0`) then follows from Lebesgue
differentiation, `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`.
-/

@[expose] public section

namespace LipschitzMollify

open MeasureTheory Filter Topology

local instance volume_isAddHaar' : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

variable {f : ℝ × ℝ → ℝ} {K : NNReal}

theorem moll_apply {ε : ℝ} (hε : 0 < ε) (y : ℝ × ℝ) :
    moll ε hε f y = ∫ t, (bump ε hε).normed volume t * f (y - t) := by
  simp [moll, convolution_def]

theorem integrable_moll_integrand (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) (y : ℝ × ℝ) :
    Integrable (fun t => (bump ε hε).normed volume t * f (y - t)) :=
  Continuous.integrable_of_hasCompactSupport
    ((bump ε hε).continuous_normed.mul (hf.comp (continuous_const.sub continuous_id)))
    (bump ε hε).hasCompactSupport_normed.mul_right

/-- Difference quotients of `φ ⋆ f` are integrals of difference quotients of `f`. -/
theorem slope_moll_eq (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) (x v : ℝ × ℝ) (h : ℝ) :
    h⁻¹ • (moll ε hε f (x + h • v) - moll ε hε f x) =
      ∫ t, (bump ε hε).normed volume t * (h⁻¹ * (f (x - t + h • v) - f (x - t))) := by
  rw [moll_apply, moll_apply, ← integral_sub (integrable_moll_integrand hf hε _)
    (integrable_moll_integrand hf hε _), smul_eq_mul, ← integral_const_mul]
  congr 1
  ext t
  rw [show x + h • v - t = x - t + h • v by abel]
  ring

/-- At a differentiability point `a`, the difference quotients of `f` converge. -/
theorem tendsto_slope_of_differentiableAt {a v : ℝ × ℝ} (ha : DifferentiableAt ℝ f a) :
    Tendsto (fun h : ℝ => h⁻¹ * (f (a + h • v) - f a)) (𝓝[≠] 0) (𝓝 (fderiv ℝ f a v)) := by
  have hline : HasDerivAt (fun h : ℝ => a + h • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have hcomp : HasDerivAt (fun h : ℝ => f (a + h • v)) (fderiv ℝ f a v) 0 := by
    have := ha.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hline (by simp)
    simpa [Function.comp_def] using this
  simpa [smul_eq_mul] using hcomp.tendsto_slope_zero

/-- **Step B.** `D(φ_ε ⋆ f)(x) v = ∫ φ_ε(t) · Df(x - t) v dt` for Lipschitz `f`. -/
theorem fderiv_moll_apply (hf : LipschitzWith K f) {ε : ℝ} (hε : 0 < ε) (x v : ℝ × ℝ) :
    fderiv ℝ (moll ε hε f) x v =
      ∫ t, (bump ε hε).normed volume t * fderiv ℝ f (x - t) v := by
  set φ := (bump ε hε).normed (volume : Measure (ℝ × ℝ)) with hφ
  -- the derivative of `φ ⋆ f` along `v` is the limit of its difference quotients
  have hdiff : DifferentiableAt ℝ (moll ε hε f) x :=
    ((contDiff_moll hf.continuous hε).differentiable (by simp)) x
  have hL : Tendsto (fun h : ℝ => h⁻¹ • (moll ε hε f (x + h • v) - moll ε hε f x)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (moll ε hε f) x v)) := by
    simpa [smul_eq_mul] using tendsto_slope_of_differentiableAt (f := moll ε hε f) (v := v) hdiff
  -- dominated convergence for the integrals of the difference quotients of `f`
  have hR : Tendsto (fun h : ℝ => ∫ t, φ t * (h⁻¹ * (f (x - t + h • v) - f (x - t))))
      (𝓝[≠] 0) (𝓝 (∫ t, φ t * fderiv ℝ f (x - t) v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => φ t * (K * ‖v‖))
      (Eventually.of_forall fun h => ?_) ?_ ((bump ε hε).integrable_normed.mul_const _) ?_
    · exact (((bump ε hε).continuous_normed.mul (continuous_const.mul
        ((hf.continuous.comp ((continuous_const.sub continuous_id).add continuous_const)).sub
          (hf.continuous.comp (continuous_const.sub continuous_id)))))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      refine Eventually.of_forall fun t => ?_
      have hlip := hf.dist_le_mul (x - t + h • v) (x - t)
      have hd : dist (x - t + h • v) (x - t) = ‖h • v‖ := by
        rw [dist_eq_norm, add_sub_cancel_left]
      rw [hd, norm_smul, Real.dist_eq] at hlip
      rw [norm_mul, Real.norm_of_nonneg ((bump ε hε).nonneg_normed t), norm_mul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
      refine mul_le_mul_of_nonneg_left ?_ ((bump ε hε).nonneg_normed t)
      have hh' : 0 < |h| := abs_pos.2 hh
      rw [inv_mul_le_iff₀ hh']
      calc |f (x - t + h • v) - f (x - t)| ≤ K * (‖h‖ * ‖v‖) := hlip
        _ = |h| * (K * ‖v‖) := by rw [Real.norm_eq_abs]; ring
    · have hae : ∀ᵐ a ∂(volume : Measure (ℝ × ℝ)), DifferentiableAt ℝ f a :=
        hf.ae_differentiableAt
      have hae' : ∀ᵐ t ∂(volume : Measure (ℝ × ℝ)), DifferentiableAt ℝ f (x - t) :=
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hae
      filter_upwards [hae'] with t ht
      exact (tendsto_slope_of_differentiableAt (v := v) ht).const_mul (φ t)
  have hEq : (fun h : ℝ => h⁻¹ • (moll ε hε f (x + h • v) - moll ε hε f x)) =
      fun h => ∫ t, φ t * (h⁻¹ * (f (x - t + h • v) - f (x - t))) :=
    funext fun h => slope_moll_eq hf.continuous hε x v h
  rw [hEq] at hL
  exact tendsto_nhds_unique hL hR

end LipschitzMollify

end
