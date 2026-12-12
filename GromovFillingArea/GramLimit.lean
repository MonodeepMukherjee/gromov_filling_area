/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.GramFrame
public import GromovFillingArea.RiemannianCLZ

/-!
# Removing the regularization `δ → 0`

`GramFrame` builds the frame from the `δ`-regularized Gram matrix and needs the area formula
for `√det(G + δI)`. Here the `δ` is removed. The CLZ argument
(`area_ge_fourier_constant_of_data`) never uses the area formula, so for every `δ > 0`

    14 ζ(3) / π ≤ ∫_dom √det(G + δI).

As `δ → 0⁺` the integrand tends to the true area density `√det G = gramDens 0 (Df)`, dominated
by `lip² + 1`, so dominated convergence gives `14 ζ(3) / π ≤ ∫_dom √det G`. Only the **true**
area formula `(4/π) ∫_dom √det G ≤ μH[2](M)` is then needed for the `μH` bound.

* `embedded_bound_delta`: the bound for each `δ > 0`;
* `tendsto_integral_gramDens`: dominated convergence in `δ`;
* `embedded_riemannian_bound`, `embedded_hausdorff_bound`: the `δ`-free bounds.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace FourierJordan

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {N : ℕ}

/-- Distances to boundary points, read through the parametrization. -/
def embDistFun (Φ : IsometricFilling M) (param : E2 → M) (x : E2) (θ : ℝ) : ℝ :=
  dist (param x) (Φ.ι (θ : Circle2Pi))

theorem lipschitz_coe_circle : LipschitzWith 1 (fun θ : ℝ => (θ : Circle2Pi)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (2 * Real.pi))
    (m := x - y)
  rw [QuotientAddGroup.mk_sub] at h
  rw [dist_eq_norm, dist_eq_norm]
  simpa using h

theorem lipschitz_joint_embDistFun (Φ : IsometricFilling M) {param : E2 → M} {lip : NNReal}
    (hp : LipschitzWith lip param) :
    LipschitzWith (2 * max lip 1) fun p : E2 × ℝ => embDistFun Φ param p.1 p.2 := by
  have h1 : LipschitzWith (max lip 1) fun p : E2 × ℝ => param p.1 := by
    have h := hp.comp (LipschitzWith.prod_fst (α := E2) (β := ℝ))
    rw [mul_one] at h
    exact h.weaken (le_max_left _ _)
  have h2 : LipschitzWith (max lip 1) fun p : E2 × ℝ => Φ.ι (p.2 : Circle2Pi) := by
    have h := Φ.isometry_ι.lipschitzWith.comp
      (lipschitz_coe_circle.comp (LipschitzWith.prod_snd (α := E2) (β := ℝ)))
    rw [one_mul, one_mul] at h
    exact h.weaken (le_max_right _ _)
  have h := LipschitzWith.dist.comp (h1.prodMk h2)
  rw [max_self] at h
  exact h

theorem lipschitz_slice_embDistFun (Φ : IsometricFilling M) {param : E2 → M} {lip : NNReal}
    (hp : LipschitzWith lip param) (θ : ℝ) :
    LipschitzWith lip fun y => embDistFun Φ param y θ := by
  have h := (LipschitzWith.dist_left (Φ.ι (θ : Circle2Pi))).comp hp
  rw [one_mul] at h
  exact h

/-- Lemma 3.4 for the parametrized distance functions (independent of `δ`). -/
def EmbCoverage (Φ : IsometricFilling M) (dom : Set E2) (param : E2 → M) : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
    U ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ → ∀ j : Fin (n + 1),
      0 < gap (mixCoeff (U j)) oddFreq (n + 1) →
        curveArea (mixCoeff (U j)) oddFreq (n + 1) ≤
          ∫ x in dom, |jac2 (fderiv ℝ (mixMap (embDistFun Φ param) U j) x)|

section Hyp

variable {Φ : IsometricFilling M} {dom : Set E2} {param : E2 → M} {lip : NNReal}
  {emb : M → EuclideanSpace ℝ (Fin N)}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Gradient bound for a 1-Lipschitz `u` from the infinitesimal isometry at `x`. -/
theorem abs_grad_le_of_iso {u : M → ℝ} (hu : LipschitzWith 1 u) {x : E2}
    (hiso : ∀ ε > 0, ∀ᶠ y in 𝓝 x,
      dist (param y) (param x) ≤ (1 + ε) * ‖emb (param y) - emb (param x)‖)
    (hA : DifferentiableAt ℝ (emb ∘ param) x) (hL : DifferentiableAt ℝ (u ∘ param) x)
    (v : E2) : |fderiv ℝ (u ∘ param) x v| ≤ ‖fderiv ℝ (emb ∘ param) x v‖ := by
  have key : ∀ ε > 0, |fderiv ℝ (u ∘ param) x v| ≤
      (1 + ε) * ‖fderiv ℝ (emb ∘ param) x v‖ := by
    intro ε hε
    refine abs_fderiv_le_of_eventually hL.hasFDerivAt hA.hasFDerivAt ?_ v
    filter_upwards [hiso ε hε] with y hy
    have := hu.dist_le_mul (param y) (param x)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at this
    exact this.trans hy
  set a := ‖fderiv ℝ (emb ∘ param) x v‖
  have hlim : Tendsto (fun ε : ℝ => (1 + ε) * a) (𝓝[>] 0) (𝓝 a) := by
    have : Tendsto (fun ε : ℝ => (1 + ε) * a) (𝓝 0) (𝓝 ((1 + 0) * a)) :=
      ((continuous_const.add continuous_id).mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact key ε hε

/-- The `grad_le` hypothesis of `sum_integral_jac2_le` for the `δ`-Gram frame. -/
theorem grad_le_gram (hp : LipschitzWith lip param) (he : LipschitzWith 1 emb)
    (iso : ∀ᵐ x ∂(volume : Measure E2), ∀ ε > 0, ∀ᶠ y in 𝓝 x,
      dist (param y) (param x) ≤ (1 + ε) * ‖emb (param y) - emb (param x)‖)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂(volume : Measure E2), ∀ θ : ℝ,
      DifferentiableAt ℝ (fun y => embDistFun Φ param y θ) x →
        ‖(fderiv ℝ (fun y => embDistFun Φ param y θ) x).comp
          (gramFrame δ (fderiv ℝ (emb ∘ param) x))‖ ≤ 1 := by
  filter_upwards [(he.comp hp).ae_differentiableAt, iso] with x hA hiso θ hL
  have hu : LipschitzWith 1 (fun q : M => dist q (Φ.ι (θ : Circle2Pi))) :=
    LipschitzWith.dist_left _
  exact opNorm_comp_frame_le (fun v => abs_grad_le_of_iso hu hiso hA hL v)
    (gramFrame_spec hδ _)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The uniform bound `√det(G + δI) ≤ lip² + δ` along the parametrization. -/
theorem gramDens_fderiv_le (hp : LipschitzWith lip param) (he : LipschitzWith 1 emb)
    {δ : ℝ} (hδ : 0 < δ) (x : E2) :
    gramDens δ (fderiv ℝ (emb ∘ param) x) ≤ (lip : ℝ) ^ 2 + δ := by
  refine (gramDens_le hδ _).trans ?_
  have := norm_fderiv_le_of_lipschitz ℝ (he.comp hp) (x₀ := x)
  simp only [one_mul] at this
  gcongr

omit [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem aestronglyMeasurable_gramDens (δ : ℝ) (μ : Measure E2) :
    AEStronglyMeasurable (fun x => gramDens δ (fderiv ℝ (emb ∘ param) x)) μ :=
  ((continuous_gramDens δ).measurable.comp
    (measurable_fderiv ℝ (emb ∘ param))).aestronglyMeasurable

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem integrableOn_gramDens (hdom : volume dom ≠ ⊤) (hp : LipschitzWith lip param)
    (he : LipschitzWith 1 emb) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun x => gramDens δ (fderiv ℝ (emb ∘ param) x)) dom := by
  refine Measure.integrableOn_of_bounded (M := (lip : ℝ) ^ 2 + δ) hdom
    (aestronglyMeasurable_gramDens δ _) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gramDens_nonneg _ _)]
  exact gramDens_fderiv_le hp he hδ x

/-- The `δ`-regularized CLZ bound (no area formula used). -/
theorem embedded_bound_delta (hdom : volume dom ≠ ⊤) (hp : LipschitzWith lip param)
    (he : LipschitzWith 1 emb)
    (iso : ∀ᵐ x ∂(volume : Measure E2), ∀ ε > 0, ∀ᶠ y in 𝓝 x,
      dist (param y) (param x) ≤ (1 + ε) * ‖emb (param y) - emb (param x)‖)
    (hcov : EmbCoverage Φ dom param) {δ : ℝ} (hδ : 0 < δ) :
    14 * (riemannZeta 3).re / Real.pi ≤
      ∫ x in dom, gramDens δ (fderiv ℝ (emb ∘ param) x) := by
  let data : FourierJordanData (∫ x in dom, gramDens δ (fderiv ℝ (emb ∘ param) x)) :=
    { I := fun _ U j => ∫ x in dom, |jac2 (fderiv ℝ (mixMap (embDistFun Φ param) U j) x)|
      area_nonneg := integral_nonneg fun x => gramDens_nonneg _ _
      jacobian := fun n U hU => sum_integral_jac2_le (embDistFun Φ param)
        (lipschitz_joint_embDistFun Φ hp) (lipschitz_slice_embDistFun Φ hp)
        (fun x => gramFrame δ (fderiv ℝ (emb ∘ param) x)) (grad_le_gram hp he iso hδ)
        (fun x => gramDens δ (fderiv ℝ (emb ∘ param) x))
        (fun x => ⟨gramDens_nonneg _ _, (gramDens_mul_frameDet hδ _).ge⟩) dom
        (integrableOn_gramDens hdom hp he hδ) (n + 1) U hU
      coverage := hcov }
  exact area_ge_fourier_constant_of_data data

theorem continuous_gramDens_delta {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E2 →L[ℝ] F) : Continuous fun δ : ℝ => gramDens δ A := by
  unfold gramDens gramD gramP gramR gramQ
  fun_prop

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **Dominated convergence** in `δ`. -/
theorem tendsto_integral_gramDens (hdom : volume dom ≠ ⊤) (hp : LipschitzWith lip param)
    (he : LipschitzWith 1 emb) :
    Tendsto (fun δ => ∫ x in dom, gramDens δ (fderiv ℝ (emb ∘ param) x)) (𝓝[>] 0)
      (𝓝 (∫ x in dom, gramDens 0 (fderiv ℝ (emb ∘ param) x))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (lip : ℝ) ^ 2 + 1)
    (Eventually.of_forall fun δ => aestronglyMeasurable_gramDens δ _) ?_
    (integrableOn_const hdom) ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (gramDens_nonneg _ _)]
    exact (gramDens_fderiv_le hp he hδ.1 x).trans (by linarith [hδ.2])
  · refine Eventually.of_forall fun x => ?_
    exact ((continuous_gramDens_delta _).tendsto 0).mono_left nhdsWithin_le_nhds

/-- **CLZ for Nash-embedded fillings, Riemannian form**: `14 ζ(3)/π ≤ ∫_dom √det G`. -/
theorem embedded_riemannian_bound (hdom : volume dom ≠ ⊤) (hp : LipschitzWith lip param)
    (he : LipschitzWith 1 emb)
    (iso : ∀ᵐ x ∂(volume : Measure E2), ∀ ε > 0, ∀ᶠ y in 𝓝 x,
      dist (param y) (param x) ≤ (1 + ε) * ‖emb (param y) - emb (param x)‖)
    (hcov : EmbCoverage Φ dom param) :
    14 * (riemannZeta 3).re / Real.pi ≤
      ∫ x in dom, gramDens 0 (fderiv ℝ (emb ∘ param) x) := by
  refine ge_of_tendsto (tendsto_integral_gramDens hdom hp he) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact embedded_bound_delta hdom hp he iso hcov hδ

/-- **CLZ for Nash-embedded fillings**: `56 ζ(3)/π² ≤ μH[2](M)`, assuming only the true area
formula `(4/π) ∫_dom √det G ≤ μH[2](M)` and Lemma 3.4. -/
theorem embedded_hausdorff_bound (hdom : volume dom ≠ ⊤) (hp : LipschitzWith lip param)
    (he : LipschitzWith 1 emb)
    (iso : ∀ᵐ x ∂(volume : Measure E2), ∀ ε > 0, ∀ᶠ y in 𝓝 x,
      dist (param y) (param x) ≤ (1 + ε) * ‖emb (param y) - emb (param x)‖)
    (hcov : EmbCoverage Φ dom param)
    (area : ENNReal.ofReal (4 / Real.pi * ∫ x in dom, gramDens 0 (fderiv ℝ (emb ∘ param) x)) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (Set.univ : Set M)) :
    ENNReal.ofReal (56 * (riemannZeta 3).re / Real.pi ^ 2) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (Set.univ : Set M) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) area
  have h := mul_le_mul_of_nonneg_left (embedded_riemannian_bound hdom hp he iso hcov)
    (by positivity : (0 : ℝ) ≤ 4 / Real.pi)
  calc 56 * (riemannZeta 3).re / Real.pi ^ 2
      = 4 / Real.pi * (14 * (riemannZeta 3).re / Real.pi) := by
        field_simp
        ring
    _ ≤ _ := h

end Hyp

end FourierJordan
