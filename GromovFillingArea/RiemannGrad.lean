/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RiemannPath
public import GromovFillingArea.RiemannSharp
public import Mathlib.Geometry.Manifold.Riemannian.PathELength

/-!
# Upper distance bounds in a chart and gradients of Lipschitz functions

Let `φ` be the extended chart at `x₀`, `ψ = φ⁻¹` and `G(y) = gram x₀ y`.

* `riemannianEDist_symm_le`: if the segment from `y` to `z` lies in the chart target and
  `G` is at most `R²` on the vector `z - y` along it, then `d(ψ y, ψ z) ≤ R`;
* `exists_lipschitzOnWith_symm`: `ψ` is locally Lipschitz on the target, boundary included;
* `abs_fderiv_comp_symm_le`: for a `K`-Lipschitz `f : M → ℝ` and an interior point `x` where
  `f ∘ ψ` is differentiable, `|D(f ∘ ψ)(x) w| ≤ K √(G(ψ x)(w, w))`.
-/

@[expose] public section

namespace RiemannGrad

open RiemannSharp RiemannChart RiemannDist Bundle Manifold Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

section Topological

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]

/-- The Riemannian norm is the Gram form of the chart coordinates. -/
theorem norm_sq_eq_quadForm (x₀ y : M) (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x₀).source)
    (v : TangentSpace (𝓡∂ 2) y) :
    ‖v‖ ^ 2 = quadForm (gram x₀ y) (fun i => chartVec x₀ y v i) := by
  have hb : y ∈
      (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hy
  have hcl :
      (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀).continuousLinearMapAt
        ℝ y = mfderiv% (extChartAt (𝓡∂ 2) x₀) y :=
    TangentBundle.continuousLinearMapAt_trivializationAt hy
  have hvw : v = (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀).symmL
      ℝ y (chartVec x₀ y v) := by
    rw [chartVec, ← hcl]
    exact (Trivialization.symmL_continuousLinearMapAt _ hb v).symm
  rw [← inner_symmL_eq_quadForm x₀ y (chartVec x₀ y v), ← hvw, real_inner_self_eq_norm_sq]

/-- **Length of a chart segment.** -/
theorem riemannianEDist_symm_le (x₀ : M) {y z : EuclideanSpace ℝ (Fin 2)}
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, y + s • (z - y) ∈ (extChartAt (𝓡∂ 2) x₀).target) {R : ℝ}
    (hR0 : 0 ≤ R)
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, quadForm
      (gram x₀ ((extChartAt (𝓡∂ 2) x₀).symm (y + s • (z - y)))) (fun i => (z - y) i) ≤ R ^ 2) :
    riemannianEDist (𝓡∂ 2) ((extChartAt (𝓡∂ 2) x₀).symm y) ((extChartAt (𝓡∂ 2) x₀).symm z) ≤
      ENNReal.ofReal R := by
  set γ : ℝ → M := fun s => (extChartAt (𝓡∂ 2) x₀).symm (y + s • (z - y)) with hγdef
  have hline : ContDiff ℝ 1 fun s : ℝ => y + s • (z - y) := by fun_prop
  have hγ : CMDiff[Icc 0 1] 1 γ :=
    (contMDiffOn_extChartAt_symm x₀).comp hline.contMDiff.contMDiffOn hseg
  have hle := riemannianEDist_le_pathELength (I := 𝓡∂ 2) (γ := γ) hγ rfl rfl zero_le_one
  have h0 : γ 0 = (extChartAt (𝓡∂ 2) x₀).symm y := by simp [hγdef]
  have h1 : γ 1 = (extChartAt (𝓡∂ 2) x₀).symm z := by simp [hγdef]
  rw [h0, h1] at hle
  refine hle.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc ∫⁻ t in Ioo (0 : ℝ) 1, ‖mfderiv% γ t 1‖ₑ
      ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal R := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        have htI := Ioo_subset_Icc_self ht
        have hd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) γ t :=
          (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
        have hsrc : γ t ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
          rw [← extChartAt_source (𝓡∂ 2)]
          exact (extChartAt (𝓡∂ 2) x₀).map_target (hseg t htI)
        have hchart := RiemannPath.deriv_extChartAt_comp x₀ γ hd hsrc
        have heq : (fun s => extChartAt (𝓡∂ 2) x₀ (γ s)) =ᶠ[𝓝 t] fun s => y + s • (z - y) := by
          filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
          exact (extChartAt (𝓡∂ 2) x₀).right_inv (hseg s hs)
        have hder : HasDerivAt (fun s : ℝ => y + s • (z - y)) (z - y) t := by
          simpa using ((hasDerivAt_id t).smul_const (z - y)).const_add y
        rw [heq.deriv_eq, hder.deriv] at hchart
        have hn := norm_sq_eq_quadForm x₀ (γ t) hsrc (mfderiv% γ t 1)
        rw [← hchart] at hn
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        refine le_of_sq_le_sq ?_ hR0
        rw [hn]
        exact hR t htI
    _ = ENNReal.ofReal R := by
        rw [setLIntegral_const, Real.volume_Ioo]
        simp

theorem quadForm_smul (g : Fin 2 → Fin 2 → ℝ) (t : ℝ) (v : Fin 2 → ℝ) :
    quadForm g (fun i => t * v i) = t ^ 2 * quadForm g v := by
  simp only [quadForm, Fin.sum_univ_two]
  ring

theorem quadForm_le (g : Fin 2 → Fin 2 → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    quadForm g (fun i => v i) ≤ (|g 0 0| + |g 0 1| + |g 1 0| + |g 1 1|) * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [quadForm, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have a := le_abs_self (g 0 0)
  have d := le_abs_self (g 1 1)
  have b := abs_le.1 (le_refl |g 0 1|)
  have c := abs_le.1 (le_refl |g 1 0|)
  nlinarith [mul_nonneg (abs_nonneg (g 0 1)) (sq_nonneg (v 0 - v 1)),
    mul_nonneg (abs_nonneg (g 0 1)) (sq_nonneg (v 0 + v 1)),
    mul_nonneg (abs_nonneg (g 1 0)) (sq_nonneg (v 0 - v 1)),
    mul_nonneg (abs_nonneg (g 1 0)) (sq_nonneg (v 0 + v 1)),
    mul_nonneg (sub_nonneg.2 a) (sq_nonneg (v 0)), mul_nonneg (sub_nonneg.2 d) (sq_nonneg (v 1)),
    mul_nonneg (abs_nonneg (g 0 0)) (sq_nonneg (v 1)),
    mul_nonneg (abs_nonneg (g 1 1)) (sq_nonneg (v 0)),
    mul_nonneg (sub_nonneg.2 b.1) (sq_nonneg (v 0 - v 1)),
    mul_nonneg (sub_nonneg.2 b.2) (sq_nonneg (v 0 + v 1)),
    mul_nonneg (sub_nonneg.2 c.1) (sq_nonneg (v 0 - v 1)),
    mul_nonneg (sub_nonneg.2 c.2) (sq_nonneg (v 0 + v 1)),
    mul_nonneg (sub_nonneg.2 b.1) (sq_nonneg (v 0 + v 1)),
    mul_nonneg (sub_nonneg.2 b.2) (sq_nonneg (v 0 - v 1)),
    mul_nonneg (sub_nonneg.2 c.1) (sq_nonneg (v 0 + v 1)),
    mul_nonneg (sub_nonneg.2 c.2) (sq_nonneg (v 0 - v 1))]

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]

/-- The Gram entries, read in the chart, are continuous on the target. -/
theorem continuousWithinAt_gram_symm (x₀ : M) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (extChartAt (𝓡∂ 2) x₀).target) (i j : Fin 2) :
    ContinuousWithinAt (fun z => gram x₀ ((extChartAt (𝓡∂ 2) x₀).symm z) i j)
      (range (𝓡∂ 2)) x := by
  have hsrc : (extChartAt (𝓡∂ 2) x₀).symm x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
    rw [← extChartAt_source (𝓡∂ 2)]
    exact (extChartAt (𝓡∂ 2) x₀).map_target hx
  exact ContinuousAt.comp_continuousWithinAt (f := (extChartAt (𝓡∂ 2) x₀).symm)
    (continuousAt_gram x₀ hsrc i j) (continuousAt_extChartAt_symm'' hx).continuousWithinAt

end Topological

section Metric

variable {M : Type*} [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

/-- The inverse chart is locally Lipschitz on its target, boundary points included. -/
theorem exists_lipschitzOnWith_symm (x₀ : M) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (extChartAt (𝓡∂ 2) x₀).target) :
    ∃ ρ > 0, ∃ C : ℝ≥0, Metric.ball x ρ ∩ range (𝓡∂ 2) ⊆ (extChartAt (𝓡∂ 2) x₀).target ∧
      LipschitzOnWith C (extChartAt (𝓡∂ 2) x₀).symm (Metric.ball x ρ ∩ range (𝓡∂ 2)) := by
  set S : EuclideanSpace ℝ (Fin 2) → ℝ := fun z =>
    |gram x₀ ((extChartAt (𝓡∂ 2) x₀).symm z) 0 0| + |gram x₀ ((extChartAt (𝓡∂ 2) x₀).symm z) 0 1| +
    |gram x₀ ((extChartAt (𝓡∂ 2) x₀).symm z) 1 0| +
    |gram x₀ ((extChartAt (𝓡∂ 2) x₀).symm z) 1 1| with hS
  have hSc : ContinuousWithinAt S (range (𝓡∂ 2)) x :=
    (((continuousWithinAt_gram_symm x₀ hx 0 0).abs.add
      (continuousWithinAt_gram_symm x₀ hx 0 1).abs).add
      (continuousWithinAt_gram_symm x₀ hx 1 0).abs).add
      (continuousWithinAt_gram_symm x₀ hx 1 1).abs
  have hS0 : 0 ≤ S x := by positivity
  have hev : ∀ᶠ z in 𝓝[range (𝓡∂ 2)] x, z ∈ (extChartAt (𝓡∂ 2) x₀).target ∧ S z < S x + 1 := by
    have ht : (extChartAt (𝓡∂ 2) x₀).target ∈ 𝓝[range (𝓡∂ 2)] x :=
      extChartAt_target_mem_nhdsWithin_of_mem hx
    exact inter_mem ht (hSc.eventually_lt_const (by linarith))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨ρ, hρ, Real.toNNReal (Real.sqrt (S x + 1)), fun z hz => (hball hz).1,
    fun y hy z hz => ?_⟩
  have hconv : Convex ℝ (Metric.ball x ρ ∩ range (𝓡∂ 2)) :=
    (convex_ball _ _).inter (𝓡∂ 2).convex_range
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, y + s • (z - y) ∈ Metric.ball x ρ ∩ range (𝓡∂ 2) :=
    fun s hs => hconv.add_smul_sub_mem hy hz hs
  rw [IsRiemannianManifold.out (I := 𝓡∂ 2)]
  have h := riemannianEDist_symm_le x₀ (fun s hs => (hball (hmem s hs)).1)
    (R := Real.sqrt (S x + 1) * ‖z - y‖) (by positivity) fun s hs => by
      refine (quadForm_le _ _).trans ?_
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      exact mul_le_mul_of_nonneg_right (hball (hmem s hs)).2.le (sq_nonneg _)
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm, ← eDist_eq_eNorm_sub, edist_comm]
  rfl

/-- **Gradient bound.** A `K`-Lipschitz function has gradient at most `K` in the Riemannian
metric, at interior points of differentiability. -/
theorem abs_fderiv_comp_symm_le (x₀ : M) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : (extChartAt (𝓡∂ 2) x₀).target ∈ 𝓝 x) {f : M → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hd : DifferentiableAt ℝ (fun z => f ((extChartAt (𝓡∂ 2) x₀).symm z)) x)
    (w : EuclideanSpace ℝ (Fin 2)) :
    |fderiv ℝ (fun z => f ((extChartAt (𝓡∂ 2) x₀).symm z)) x w| ≤
      K * Real.sqrt (quadForm (gram x₀ ((extChartAt (𝓡∂ 2) x₀).symm x)) (fun i => w i)) := by
  set ψ := (extChartAt (𝓡∂ 2) x₀).symm with hψ
  set q : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => quadForm (gram x₀ (ψ z)) (fun i => w i) with hq
  have hxt := mem_of_mem_nhds hx
  have hrange : range (𝓡∂ 2) ∈ 𝓝 x := mem_of_superset hx (extChartAt_target_subset_range x₀)
  have hqc : ContinuousAt q x := by
    simp only [hq, quadForm, Fin.sum_univ_two]
    have h := fun i j => (continuousWithinAt_gram_symm x₀ hxt i j).continuousAt hrange
    exact ((((h 0 0).mul_const _).mul_const _).add (((h 0 1).mul_const _).mul_const _)).add
      ((((h 1 0).mul_const _).mul_const _).add (((h 1 1).mul_const _).mul_const _))
  have key : ∀ C : ℝ, Real.sqrt (q x) < C →
      |fderiv ℝ (fun z => f (ψ z)) x w| ≤ K * C := by
    intro C hC
    have hC0 : 0 < C := (Real.sqrt_nonneg _).trans_lt hC
    have hev : ∀ᶠ z in 𝓝 x, z ∈ (extChartAt (𝓡∂ 2) x₀).target ∧ q z < C ^ 2 :=
      inter_mem hx (hqc.eventually_lt_const ((Real.sqrt_lt' hC0).1 hC))
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have hd' : HasFDerivAt (fun z => f (ψ z)) (fderiv ℝ (fun z => f (ψ z)) x)
        (x + (0 : ℝ) • w) := by
      simpa using hd.hasFDerivAt
    have hder := hd'.comp_hasDerivAt (0 : ℝ) hline
    refine hder.le_of_lip' (by positivity) ?_
    have hsmall : ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ Metric.ball x ρ := by
      have hc : ContinuousAt (fun t : ℝ => x + t • w) 0 := by fun_prop
      exact hc (by simpa using Metric.ball_mem_nhds x hρ)
    filter_upwards [hsmall] with t ht
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, x + s • (x + t • w - x) ∈ Metric.ball x ρ := fun s hs =>
      (convex_ball x ρ).add_smul_sub_mem (Metric.mem_ball_self hρ) ht hs
    have hdist := riemannianEDist_symm_le x₀ (fun s hs => (hball _ (hmem s hs)).1)
      (R := C * |t|) (by positivity) fun s hs => by
        have h1 := (hball _ (hmem s hs)).2.le
        have h2 : (fun i => (x + t • w - x) i) = fun i => t * w i := by
          funext i
          simp
        rw [h2, quadForm_smul, mul_pow, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
    rw [← IsRiemannianManifold.out (I := 𝓡∂ 2)] at hdist
    have hL := hf (ψ (x + t • w)) (ψ x)
    rw [edist_comm (ψ (x + t • w))] at hL
    have h3 := hL.trans (mul_le_mul_right hdist _)
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    simpa [mul_assoc] using h3
  have hlim : Tendsto (fun C : ℝ => (K : ℝ) * C) (𝓝[>] (Real.sqrt (q x)))
      (𝓝 (K * Real.sqrt (q x))) :=
    ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with C hC
  exact key C hC

end Metric

end RiemannGrad
