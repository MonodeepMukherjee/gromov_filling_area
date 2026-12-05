/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mollification of Lipschitz functions on the plane

A `K`-Lipschitz `f : ℝ × ℝ → ℝ` is the uniform limit of `C^∞` functions that are again
`K`-Lipschitz: `f_ε = φ_ε ⋆ f` for a normed bump `φ_ε` with outer radius `ε` satisfies
`|f_ε - f| ≤ K ε` and `Lip(f_ε) ≤ K`.  This is the first half of step 2 of
`plans/hypercompute_next_bound.md` (Green's theorem for Lipschitz maps); the a.e. convergence of
the gradients is separate.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology ContDiffBump
open scoped NNReal ContDiff Convolution

namespace LipschitzMollify

/-- Lebesgue measure on the plane is an additive Haar measure. -/
local instance volume_isAddHaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The mollifier of radius `ε` (inner radius `ε / 2`). -/
noncomputable def bump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ × ℝ) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

/-- The mollification `φ_ε ⋆ f`. -/
noncomputable def moll (ε : ℝ) (hε : 0 < ε) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (bump ε hε).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

variable {f : ℝ × ℝ → ℝ} {K : ℝ≥0}

theorem contDiff_moll (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (moll ε hε f) :=
  (bump ε hε).hasCompactSupport_normed.contDiff_convolution_left _
    (bump ε hε).contDiff_normed (hf.locallyIntegrable)

theorem dist_moll_le (hf : LipschitzWith K f) {ε : ℝ} (hε : 0 < ε) (a : ℝ × ℝ) :
    dist (moll ε hε f a) (f a) ≤ K * ε := by
  refine (bump ε hε).dist_normed_convolution_le hf.continuous.aestronglyMeasurable ?_
  intro x hx
  have : dist x a < ε := hx
  calc dist (f x) (f a) ≤ K * dist x a := hf.dist_le_mul x a
    _ ≤ K * ε := by gcongr

theorem lipschitzWith_moll (hf : LipschitzWith K f) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith K (moll ε hε f) := by
  set φ := (bump ε hε).normed (volume : Measure (ℝ × ℝ)) with hφ
  have hex : ConvolutionExists φ f (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    (bump ε hε).hasCompactSupport_normed.convolutionExists_left _
      ((bump ε hε).contDiff_normed (n := 0)).continuous hf.continuous.locallyIntegrable
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hφi : Integrable φ := (bump ε hε).integrable_normed
  simp only [moll, convolution_def, Real.dist_eq]
  rw [← integral_sub (hex x) (hex y)]
  have : ∀ t, ‖(ContinuousLinearMap.lsmul ℝ ℝ) (φ t) (f (x - t)) -
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ t) (f (y - t))‖ ≤ φ t * (K * dist x y) := by
    intro t
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← mul_sub, norm_mul,
      Real.norm_eq_abs]
    rw [abs_of_nonneg ((bump ε hε).nonneg_normed t)]
    refine mul_le_mul_of_nonneg_left ?_ ((bump ε hε).nonneg_normed t)
    have := hf.dist_le_mul (x - t) (y - t)
    simpa [Real.dist_eq, dist_sub_right] using this
  calc |∫ t, _| ≤ ∫ t, φ t * (K * dist x y) := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_of_norm_le (hφi.mul_const _) (Eventually.of_forall this)
    _ = K * dist x y := by
        rw [integral_mul_const, (bump ε hε).integral_normed, one_mul]

end LipschitzMollify
