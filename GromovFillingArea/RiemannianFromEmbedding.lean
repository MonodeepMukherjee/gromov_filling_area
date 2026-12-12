/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.EmbeddedParamFilling
public import GromovFillingArea.RiemannianParamFilling

/-!
# From Nash-embedded fillings to `RiemannianParamFilling`

`RiemannianParamFilling` takes the gradient bound `grad_le` as a field. Here it is derived from
an embedding `emb : M → ℝᴺ` (1-Lipschitz, infinitesimally isometric along `param`) and a frame
`S x` that maps the unit ball into the unit ball of the metric differential:
`‖D(emb ∘ param)(x) (S x v)‖ ≤ ‖v‖`. That frame condition is pure linear algebra (an
orthonormal frame of the Gram matrix of `Df(x)` satisfies it with equality).

* `EmbeddedRiemannianData M N`: the input data;
* `opNorm_comp_frame_le`: the pointwise gradient bound `‖L ∘ S‖ ≤ 1`;
* `EmbeddedRiemannianData.toRiemannianParamFilling`: the converter (`grad_le` is a theorem).

The area formula stays an assumed field, as in `RiemannianParamFilling`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace FourierJordan

/-- If `|L v| ≤ ‖A v‖` for all `v` and `‖A (S v)‖ ≤ ‖v‖`, then `‖L ∘ S‖ ≤ 1`. -/
theorem opNorm_comp_frame_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E2 →L[ℝ] ℝ} {A : E2 →L[ℝ] F} {S : E2 →L[ℝ] E2} (hL : ∀ v, |L v| ≤ ‖A v‖)
    (hS : ∀ v, ‖A (S v)‖ ≤ ‖v‖) : ‖L.comp S‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, ContinuousLinearMap.comp_apply, Real.norm_eq_abs]
  exact (hL (S v)).trans (hS v)

/-- Data of a Nash-embedded Riemannian-type filling, parametrized by `E2`. -/
structure EmbeddedRiemannianData (M : Type*) [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (N : ℕ) extends IsometricFilling M where
  dom : Set E2
  param : E2 → M
  lip : NNReal
  lipschitz_param : LipschitzWith lip param
  param_surj : param '' dom = Set.univ
  /-- The embedding. -/
  emb : M → EuclideanSpace ℝ (Fin N)
  lipschitz_emb : LipschitzWith 1 emb
  /-- Infinitesimal isometry along `param`, at a.e. parameter point. -/
  infinitesimal_isometry : ∀ᵐ x ∂(volume : Measure E2), ∀ ε > 0, ∀ᶠ y in 𝓝 x,
    dist (param y) (param x) ≤ (1 + ε) * ‖emb (param y) - emb (param x)‖
  frame : E2 → E2 →L[ℝ] E2
  /-- The frame maps the unit ball into the unit ball of the metric differential. -/
  frame_spec : ∀ᵐ x ∂(volume : Measure E2), ∀ v,
    ‖fderiv ℝ (emb ∘ param) x (frame x v)‖ ≤ ‖v‖
  dens : E2 → ℝ
  dens_spec : ∀ x, 0 ≤ dens x ∧ 1 ≤ dens x * |frameDet (frame x)|
  dens_integrable : IntegrableOn dens dom
  area_formula : ENNReal.ofReal (4 / Real.pi * ∫ x in dom, dens x) ≤
    MeasureTheory.Measure.hausdorffMeasure 2 (Set.univ : Set M)

namespace EmbeddedRiemannianData

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {N : ℕ}

/-- Rademacher for `emb ∘ param` on all of `E2`. -/
theorem ae_differentiableAt (D : EmbeddedRiemannianData M N) :
    ∀ᵐ x ∂(volume : Measure E2), DifferentiableAt ℝ (D.emb ∘ D.param) x :=
  (D.lipschitz_emb.comp D.lipschitz_param).ae_differentiableAt

/-- Gradient bound for a 1-Lipschitz `u` at a point of differentiability, given the
infinitesimal isometry at that point. -/
theorem abs_grad_le (D : EmbeddedRiemannianData M N) {u : M → ℝ} (hu : LipschitzWith 1 u)
    {x : E2} (hiso : ∀ ε > 0, ∀ᶠ y in 𝓝 x,
      dist (D.param y) (D.param x) ≤ (1 + ε) * ‖D.emb (D.param y) - D.emb (D.param x)‖)
    (hA : DifferentiableAt ℝ (D.emb ∘ D.param) x)
    (hL : DifferentiableAt ℝ (u ∘ D.param) x) (v : E2) :
    |fderiv ℝ (u ∘ D.param) x v| ≤ ‖fderiv ℝ (D.emb ∘ D.param) x v‖ := by
  have key : ∀ ε > 0, |fderiv ℝ (u ∘ D.param) x v| ≤
      (1 + ε) * ‖fderiv ℝ (D.emb ∘ D.param) x v‖ := by
    intro ε hε
    refine abs_fderiv_le_of_eventually hL.hasFDerivAt hA.hasFDerivAt ?_ v
    filter_upwards [hiso ε hε] with y hy
    have := hu.dist_le_mul (D.param y) (D.param x)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at this
    exact this.trans hy
  set a := ‖fderiv ℝ (D.emb ∘ D.param) x v‖
  have hlim : Tendsto (fun ε : ℝ => (1 + ε) * a) (𝓝[>] 0) (𝓝 a) := by
    have : Tendsto (fun ε : ℝ => (1 + ε) * a) (𝓝 0) (𝓝 ((1 + 0) * a)) :=
      ((continuous_const.add continuous_id).mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact key ε hε

/-- The derived `grad_le` field. -/
theorem grad_le (D : EmbeddedRiemannianData M N) :
    ∀ᵐ x ∂(volume : Measure E2), ∀ θ : ℝ,
      DifferentiableAt ℝ (fun y => dist (D.param y) (D.ι (θ : Circle2Pi))) x →
        ‖(fderiv ℝ (fun y => dist (D.param y) (D.ι (θ : Circle2Pi))) x).comp
          (D.frame x)‖ ≤ 1 := by
  filter_upwards [D.ae_differentiableAt, D.infinitesimal_isometry, D.frame_spec]
    with x hA hiso hS θ hL
  have hu : LipschitzWith 1 (fun p : M => dist p (D.ι (θ : Circle2Pi))) :=
    LipschitzWith.dist_left _
  exact opNorm_comp_frame_le (fun v => D.abs_grad_le hu hiso hA hL v) hS

/-- **Converter**: a Nash-embedded filling is a `RiemannianParamFilling`. -/
def toRiemannianParamFilling (D : EmbeddedRiemannianData M N) : RiemannianParamFilling M where
  toIsometricFilling := D.toIsometricFilling
  dom := D.dom
  param := D.param
  lip := D.lip
  lipschitz_param := D.lipschitz_param
  param_surj := D.param_surj
  frame := D.frame
  dens := D.dens
  dens_spec := D.dens_spec
  dens_integrable := D.dens_integrable
  grad_le := D.grad_le
  area_formula := D.area_formula

end EmbeddedRiemannianData

end FourierJordan
