/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.LipschitzParamFilling
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Embedded (Nash-type) parametrized fillings

Scope decision for step M2 of `plans/clz_unconditional_route.md`: the odd-mode bound needs the
pulled-back metric norm to be Euclidean at a.e. parameter point, and numerics show it fails for
general norms. Following Nash's embedding theorem, an `EmbeddedParamFilling` is a
`LipschitzParamFilling` together with a 1-Lipschitz map `emb : M → ℝᴺ` which is an
*infinitesimal isometry along the parametrization*: near every interior parameter point the
intrinsic distance is at most `(1 + ε)` times the chordal one. Every smooth compact Riemannian
filling is of this form (Nash embedding plus a chart parametrization).

Main results:

* `parallelogram_norm_clm`: the metric differential `v ↦ ‖A v‖` of a linear map into an inner
  product space obeys the parallelogram law, so it comes from an inner product;
* `abs_fderiv_le_of_eventually`: a pointwise comparison `|φ y - φ x| ≤ C‖ψ y - ψ x‖`
  near `x` passes to derivatives: `|L v| ≤ C‖A v‖`;
* `EmbeddedParamFilling.ae_differentiableAt_embParam`: Rademacher for `emb ∘ param`;
* `EmbeddedParamFilling.abs_grad_le_metricDiff`: for a 1-Lipschitz `u : M → ℝ`, the gradient of
  `u ∘ param` is bounded by the Euclidean metric differential: `|L v| ≤ ‖Df(x) v‖`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

/-- The metric differential of a linear map into an inner product space satisfies the
parallelogram law (so it is the norm of the pulled-back inner product). -/
theorem parallelogram_norm_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (v w : E) :
    ‖A (v + w)‖ ^ 2 + ‖A (v - w)‖ ^ 2 = 2 * (‖A v‖ ^ 2 + ‖A w‖ ^ 2) := by
  rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- Polarization: the pulled-back form `⟪A v, A w⟫` recovers the metric differential. -/
theorem inner_clm_self {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (v : E) :
    inner ℝ (A v) (A v) = ‖A v‖ ^ 2 :=
  real_inner_self_eq_norm_sq _

/-- A local comparison `|φ y - φ x| ≤ C ‖ψ y - ψ x‖` passes to the derivatives at `x`. -/
theorem abs_fderiv_le_of_eventually {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → ℝ} {ψ : E → F} {x : E}
    {L : E →L[ℝ] ℝ} {A : E →L[ℝ] F} (hφ : HasFDerivAt φ L x) (hψ : HasFDerivAt ψ A x)
    {C : ℝ} (h : ∀ᶠ y in 𝓝 x, |φ y - φ x| ≤ C * ‖ψ y - ψ x‖) (v : E) :
    |L v| ≤ C * ‖A v‖ := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : x + (0 : ℝ) • v = x := by simp
  have hg : HasDerivAt (fun t : ℝ => φ (x + t • v)) (L v) 0 := by
    have := (h0 ▸ hφ).comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def] using this
  have hk : HasDerivAt (fun t : ℝ => ψ (x + t • v)) (A v) 0 := by
    have := (h0 ▸ hψ).comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def] using this
  have tg := (continuous_abs.tendsto _).comp hg.tendsto_slope_zero
  have tk : Tendsto
      (fun t : ℝ => C * ‖t⁻¹ • (ψ (x + (0 + t) • v) - ψ (x + (0:ℝ) • v))‖)
      (𝓝[≠] 0) (𝓝 (C * ‖A v‖)) :=
    (hk.tendsto_slope_zero.norm).const_mul C
  have hcont : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
    have := hline.continuousAt.tendsto
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto tg tk ?_
  filter_upwards [hcont.eventually h] with t ht
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, abs_mul,
    norm_smul, Real.norm_eq_abs] at ht ⊢
  calc |t⁻¹| * |φ (x + t • v) - φ x|
        ≤ |t⁻¹| * (C * ‖ψ (x + t • v) - ψ x‖) := by gcongr
    _ = C * (|t⁻¹| * ‖ψ (x + t • v) - ψ x‖) := by ring

/-- A filling of `M` with a Lipschitz parametrization and a 1-Lipschitz map into `ℝᴺ` which is
an infinitesimal isometry along the parametrization at interior points. -/
structure EmbeddedParamFilling (M : Type*) [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (N : ℕ) extends LipschitzParamFilling M where
  /-- The (Nash) embedding. -/
  emb : M → EuclideanSpace ℝ (Fin N)
  /-- Chordal distance is at most intrinsic distance. -/
  lipschitz_emb : LipschitzWith 1 emb
  /-- Intrinsic distance is at most `(1 + ε)` times chordal distance, infinitesimally. -/
  infinitesimal_isometry : ∀ x ∈ interior param_dom, ∀ ε > 0, ∀ᶠ y in 𝓝 x,
    dist (param y) (param x) ≤ (1 + ε) * ‖emb (param y) - emb (param x)‖

namespace EmbeddedParamFilling

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {N : ℕ}

/-- The parametrization read in `ℝᴺ`. -/
def embParam (F : EmbeddedParamFilling M N) : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin N) :=
  F.emb ∘ F.param

theorem lipschitzOnWith_embParam (F : EmbeddedParamFilling M N) :
    ∃ K, LipschitzOnWith K (embParam F) F.param_dom := by
  obtain ⟨K, hK⟩ := F.lipschitz_param
  exact ⟨1 * K, F.lipschitz_emb.comp_lipschitzOnWith hK⟩

/-- Rademacher: `emb ∘ param` is differentiable at a.e. interior parameter point. -/
theorem ae_differentiableAt_embParam (F : EmbeddedParamFilling M N) :
    ∀ᵐ x ∂(volume : Measure (Fin 2 → ℝ)), x ∈ interior F.param_dom →
      DifferentiableAt ℝ (embParam F) x := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_embParam F
  filter_upwards [hK.ae_differentiableWithinAt_of_mem] with x hx hint
  exact (hx (interior_subset hint)).differentiableAt (mem_interior_iff_mem_nhds.1 hint)

/-- For a 1-Lipschitz `u : M → ℝ`, the gradient of `u ∘ param` at an interior point is
bounded by `(1 + ε)` times the Euclidean metric differential. -/
theorem abs_grad_le_one_add (F : EmbeddedParamFilling M N) {u : M → ℝ}
    (hu : LipschitzWith 1 u) {x : Fin 2 → ℝ} (hx : x ∈ interior F.param_dom)
    {L : (Fin 2 → ℝ) →L[ℝ] ℝ} {A : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hL : HasFDerivAt (u ∘ F.param) L x) (hA : HasFDerivAt (embParam F) A x)
    {ε : ℝ} (hε : 0 < ε) (v : Fin 2 → ℝ) : |L v| ≤ (1 + ε) * ‖A v‖ := by
  refine abs_fderiv_le_of_eventually hL hA ?_ v
  filter_upwards [F.infinitesimal_isometry x hx ε hε] with y hy
  have := hu.dist_le_mul (F.param y) (F.param x)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at this
  exact this.trans hy

/-- **Euclidean gradient bound.** For a 1-Lipschitz `u : M → ℝ` (e.g. a distance function
`u_θ`), the gradient of `u ∘ param` is bounded by the Euclidean metric differential of the
embedding: `|L v| ≤ ‖Df(x) v‖`. This is the weight condition of steps M2a/M2b. -/
theorem abs_grad_le_metricDiff (F : EmbeddedParamFilling M N) {u : M → ℝ}
    (hu : LipschitzWith 1 u) {x : Fin 2 → ℝ} (hx : x ∈ interior F.param_dom)
    {L : (Fin 2 → ℝ) →L[ℝ] ℝ} {A : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hL : HasFDerivAt (u ∘ F.param) L x) (hA : HasFDerivAt (embParam F) A x)
    (v : Fin 2 → ℝ) : |L v| ≤ ‖A v‖ := by
  have hlim : Tendsto (fun ε : ℝ => (1 + ε) * ‖A v‖) (𝓝[>] 0) (𝓝 ‖A v‖) := by
    have : Tendsto (fun ε : ℝ => (1 + ε) * ‖A v‖) (𝓝 0) (𝓝 ((1 + 0) * ‖A v‖)) :=
      ((continuous_const.add continuous_id).mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact abs_grad_le_one_add F hu hx hL hA hε v

end EmbeddedParamFilling
