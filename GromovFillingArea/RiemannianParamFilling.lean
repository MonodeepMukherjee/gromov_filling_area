/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierJacobianIntegral
public import GromovFillingArea.FourierJordanData
public import GromovFillingArea.Basic

/-!
# Riemannian-parametrized fillings and the `jacobian` field

Step M3-C of `plans/clz_unconditional_route.md`. A `RiemannianParamFilling` is an isometric
filling `M` with a Lipschitz parametrization `param : ℝ² → M` of a measurable domain `D`, a
frame field `S` and density `ρ` describing the Riemannian metric of the pullback
(`‖d(dist(param ·, p))_x ∘ S x‖ ≤ 1`, `ρ = √det g ≥ 1/|det S|`), and the **area formula**
`(4/π) ∫_D ρ ≤ μH[2](M)` taken as a field (true for compact Riemannian surfaces; Kirchheim).

From the class we derive the `jacobian` field of `FourierJordanData` with
`Area = ∫_D ρ` and `I n U j = ∫_D |J₂ Gⱼ|`, where `A x θ = dist (param x) (ι θ)`.
-/

open MeasureTheory

@[expose] public section

noncomputable section

namespace FourierJordan

/-- An isometric filling with a Riemannian-type Lipschitz parametrization by a planar domain. -/
structure RiemannianParamFilling (M : Type*) [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] extends IsometricFilling M where
  /-- The parameter domain. -/
  dom : Set E2
  param : E2 → M
  lip : NNReal
  lipschitz_param : LipschitzWith lip param
  param_surj : param '' dom = Set.univ
  /-- The frame field of the pulled-back metric. -/
  frame : E2 → E2 →L[ℝ] E2
  /-- The area density `√det g`. -/
  dens : E2 → ℝ
  dens_spec : ∀ x, 0 ≤ dens x ∧ 1 ≤ dens x * |frameDet (frame x)|
  dens_integrable : IntegrableOn dens dom
  /-- Distance functions to boundary points have `g`-gradient of norm `≤ 1`. -/
  grad_le : ∀ᵐ x ∂(volume : Measure E2), ∀ θ : ℝ,
    DifferentiableAt ℝ (fun y => dist (param y) (ι (θ : Circle2Pi))) x →
      ‖(fderiv ℝ (fun y => dist (param y) (ι (θ : Circle2Pi))) x).comp (frame x)‖ ≤ 1
  /-- **Area formula** (assumed): the Riemannian area is dominated by the Hausdorff measure. -/
  area_formula : ENNReal.ofReal (4 / Real.pi * ∫ x in dom, dens x) ≤
    MeasureTheory.Measure.hausdorffMeasure 2 (Set.univ : Set M)

namespace RiemannianParamFilling

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (F : RiemannianParamFilling M)

/-- The distance from `param x` to the boundary point `ι θ`. -/
def distFun (x : E2) (θ : ℝ) : ℝ := dist (F.param x) (F.ι (θ : Circle2Pi))

theorem lipschitz_coe : LipschitzWith 1 (fun θ : ℝ => (θ : Circle2Pi)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (2 * Real.pi))
    (m := x - y)
  rw [QuotientAddGroup.mk_sub] at h
  rw [dist_eq_norm, dist_eq_norm]
  simpa using h

theorem lipschitz_joint :
    LipschitzWith (2 * max F.lip 1) fun p : E2 × ℝ => F.distFun p.1 p.2 := by
  have h1 : LipschitzWith (max F.lip 1) fun p : E2 × ℝ => F.param p.1 := by
    have h := F.lipschitz_param.comp (LipschitzWith.prod_fst (α := E2) (β := ℝ))
    rw [mul_one] at h
    exact h.weaken (le_max_left _ _)
  have h2 : LipschitzWith (max F.lip 1) fun p : E2 × ℝ => F.ι (p.2 : Circle2Pi) := by
    have h := F.isometry_ι.lipschitzWith.comp
      (lipschitz_coe.comp (LipschitzWith.prod_snd (α := E2) (β := ℝ)))
    rw [one_mul, one_mul] at h
    exact h.weaken (le_max_right _ _)
  have h := LipschitzWith.dist.comp (h1.prodMk h2)
  rw [max_self] at h
  exact h

theorem lipschitz_slice (θ : ℝ) : LipschitzWith F.lip fun y => F.distFun y θ := by
  have h := (LipschitzWith.dist_left (F.ι (θ : Circle2Pi))).comp F.lipschitz_param
  rw [one_mul] at h
  exact h

/-- **The `jacobian` field.** With `I n U j = ∫_D |J₂ Gⱼ|` the integrals sum to `∫_D ρ`. -/
theorem sum_integral_le (N : ℕ) (U : Matrix (Fin N) (Fin N) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    ∑ j, ∫ x in F.dom, |jac2 (fderiv ℝ (mixMap F.distFun U j) x)| ≤ ∫ x in F.dom, F.dens x :=
  sum_integral_jac2_le F.distFun F.lipschitz_joint F.lipschitz_slice F.frame F.grad_le F.dens
    F.dens_spec F.dom F.dens_integrable N U hU

end RiemannianParamFilling

end FourierJordan

end

end
