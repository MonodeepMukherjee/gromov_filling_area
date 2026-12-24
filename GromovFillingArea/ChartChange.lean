/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.SurfaceOrientation
public import GromovFillingArea.TorusCalib

/-!
# Change of charts for the integral of `df ∧ dg`

* `chartJac_change`: under a coordinate change with derivative `L`, the Jacobian `chartJac` of two
  functions is multiplied by `det L`, at every interior point (no differentiability needed);
* `ae_abs_chartJac_le`, `integrableOn_chartJac`: `|chartJac f g| ≤ Kf Kg √(det Gram)`, so weighted
  Jacobians are integrable over a whole chart of a surface of finite area;
* `signed_integral_change`: the integral of `h df ∧ dg`, multiplied by the sign of the chart, does
  not depend on the chart, when `h` and `f` are supported in the two chart neighbourhoods.
-/

@[expose] public section

namespace ChartChange

open Set Filter Topology MeasureTheory TorusForm TorusCalib RiemannArea RiemannNormal
  RiemannGrad RiemannChart ChartStokes SurfaceOrientation Bundle Manifold
open scoped NNReal ENNReal

/-- The determinant of a linear map of the plane. -/
theorem det_plane (L : Pl →L[ℝ] Pl) :
    L.det = L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
      L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 := by
  change LinearMap.det (L : Pl →ₗ[ℝ] Pl) = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- Gradients pull back by the transpose, so determinants of gradients scale by `det L`. -/
theorem det2_comp (P Q : Pl →L[ℝ] ℝ) (L : Pl →L[ℝ] Pl) :
    det2 (P (L (EuclideanSpace.single 0 1)), P (L (EuclideanSpace.single 1 1)))
      (Q (L (EuclideanSpace.single 0 1)), Q (L (EuclideanSpace.single 1 1))) =
    L.det * det2 (P (EuclideanSpace.single 0 1), P (EuclideanSpace.single 1 1))
      (Q (EuclideanSpace.single 0 1), Q (EuclideanSpace.single 1 1)) := by
  have h : ∀ (R : Pl →L[ℝ] ℝ) (v : Pl), R v = v 0 * R (EuclideanSpace.single 0 1) +
      v 1 * R (EuclideanSpace.single 1 1) := fun R v => by
    conv_lhs => rw [vec_eq_sum v, map_sum]
    simp [Fin.sum_univ_two]
  rw [det_plane]
  simp only [det2]
  rw [h P (L (EuclideanSpace.single 0 1)), h P (L (EuclideanSpace.single 1 1)),
    h Q (L (EuclideanSpace.single 0 1)), h Q (L (EuclideanSpace.single 1 1))]
  ring

/-- The chain rule under a locally invertible change of variables holds for every function. -/
theorem fderiv_comp_of_inverse {F : Pl → ℝ} {τ τ' : Pl → Pl} {L L' : Pl →L[ℝ] Pl} {x : Pl}
    (hτ : HasFDerivAt τ L x) (hτ' : HasFDerivAt τ' L' (τ x)) (hx : τ' (τ x) = x)
    (hinv : ∀ᶠ w in 𝓝 (τ x), τ (τ' w) = w) :
    fderiv ℝ (fun v => F (τ v)) x = (fderiv ℝ F (τ x)).comp L := by
  by_cases hF : DifferentiableAt ℝ F (τ x)
  · exact (hF.hasFDerivAt.comp x hτ).fderiv
  · have hF' : ¬ DifferentiableAt ℝ (fun v => F (τ v)) x := by
      intro h
      apply hF
      rw [← hx] at h
      have h2 := h.comp (τ x) hτ'.differentiableAt
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hinv] with w hw
      simp [hw]
    rw [fderiv_zero_of_not_differentiableAt hF, fderiv_zero_of_not_differentiableAt hF']
    simp

/-- The open part of the domain of the inverse chart. -/
noncomputable def dom {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (z : M) : Set Pl :=
  interior (extChartAt (𝓡∂ 2) z).target

section Topological

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

theorem mem_dom_iff (z : M) {x : Pl} :
    x ∈ dom z ↔ x ∈ (extChartAt (𝓡∂ 2) z).target ∧ 0 < x 0 := by
  constructor
  · intro h
    have := interior_mono (extChartAt_target_subset_range z) h
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at this
    exact ⟨interior_subset h, this⟩
  · rintro ⟨h, h0⟩
    have hn : range (𝓡∂ 2) ∈ 𝓝 x := by
      rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
      exact h0
    rw [dom, mem_interior_iff_mem_nhds, ← nhdsWithin_eq_nhds.2 hn]
    exact extChartAt_target_mem_nhdsWithin_of_mem h

variable [IsManifold (𝓡∂ 2) 1 M]

/-- Interior points stay interior points in every chart. -/
theorem change_mem_dom (z z' : M) {x : Pl} (hx : x ∈ dom z)
    (hx' : (extChartAt (𝓡∂ 2) z).symm x ∈ (extChartAt (𝓡∂ 2) z').source) :
    extChartAt (𝓡∂ 2) z' ((extChartAt (𝓡∂ 2) z).symm x) ∈ dom z' := by
  obtain ⟨hxt, hx0⟩ := (mem_dom_iff z).1 hx
  set y := (extChartAt (𝓡∂ 2) z).symm x
  have hys := (extChartAt (𝓡∂ 2) z).map_target hxt
  have hyb : y ∉ (𝓡∂ 2).boundary M := by
    intro h
    have := (mem_boundary_iff z hys).1 h
    rw [(extChartAt (𝓡∂ 2) z).right_inv hxt] at this
    exact hx0.ne' this
  have hyt := (extChartAt (𝓡∂ 2) z').map_source hx'
  refine (mem_dom_iff z').2 ⟨hyt, ?_⟩
  have h0 := extChartAt_target_subset_range z' hyt
  rw [range_modelWithCornersEuclideanHalfSpace] at h0
  exact lt_of_le_of_ne h0 fun h => hyb ((mem_boundary_iff z' hx').2 h.symm)

/-- **The Jacobian under a change of charts.** -/
theorem chartJac_change (z z' : M) (f g : M → ℝ) {x : Pl} (hx : x ∈ dom z)
    (hx' : (extChartAt (𝓡∂ 2) z).symm x ∈ (extChartAt (𝓡∂ 2) z').source) {L : Pl →L[ℝ] Pl}
    (hL : HasFDerivAt (fun v => extChartAt (𝓡∂ 2) z' ((extChartAt (𝓡∂ 2) z).symm v)) L x) :
    chartJac z f g x =
      L.det * chartJac z' f g (extChartAt (𝓡∂ 2) z' ((extChartAt (𝓡∂ 2) z).symm x)) := by
  have hxt := interior_subset hx
  set τ : Pl → Pl := fun v => extChartAt (𝓡∂ 2) z' ((extChartAt (𝓡∂ 2) z).symm v) with hτ
  set τ' : Pl → Pl := fun v => extChartAt (𝓡∂ 2) z ((extChartAt (𝓡∂ 2) z').symm v) with hτ'
  have hτx := change_mem_dom z z' hx hx'
  have hback : (extChartAt (𝓡∂ 2) z').symm (τ x) = (extChartAt (𝓡∂ 2) z).symm x :=
    (extChartAt (𝓡∂ 2) z').left_inv hx'
  have hys := (extChartAt (𝓡∂ 2) z).map_target hxt
  obtain ⟨L', hL', -⟩ := hasFDerivAt_coordChange z' z hτx (by
    rw [hback, ← extChartAt_source (𝓡∂ 2)]
    exact hys)
  have hxx : τ' (τ x) = x := by
    simp only [hτ']
    rw [hback, (extChartAt (𝓡∂ 2) z).right_inv hxt]
  have hinv : ∀ᶠ w in 𝓝 (τ x), τ (τ' w) = w := by
    have hc := continuousAt_extChartAt_symm'' (I := 𝓡∂ 2) (x := z') (interior_subset hτx)
    have hn : (extChartAt (𝓡∂ 2) z).source ∈ 𝓝 ((extChartAt (𝓡∂ 2) z').symm (τ x)) := by
      rw [hback]
      exact (isOpen_extChartAt_source z).mem_nhds hys
    filter_upwards [hc hn, isOpen_interior.mem_nhds hτx] with w hw hwt
    simp only [hτ, hτ']
    rw [(extChartAt (𝓡∂ 2) z).left_inv hw, (extChartAt (𝓡∂ 2) z').right_inv (interior_subset hwt)]
  have hev : ∀ k : M → ℝ, (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) =ᶠ[𝓝 x]
      fun v => k ((extChartAt (𝓡∂ 2) z').symm (τ v)) := by
    intro k
    have hc := continuousAt_extChartAt_symm'' (I := 𝓡∂ 2) (x := z) hxt
    filter_upwards [hc ((isOpen_extChartAt_source z').mem_nhds hx')] with v hv
    simp only [hτ]
    rw [(extChartAt (𝓡∂ 2) z').left_inv hv]
  have hgrad : ∀ k : M → ℝ, fderiv ℝ (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x =
      (fderiv ℝ (fun v => k ((extChartAt (𝓡∂ 2) z').symm v)) (τ x)).comp L := fun k => by
    rw [(hev k).fderiv_eq]
    exact fderiv_comp_of_inverse (F := fun v => k ((extChartAt (𝓡∂ 2) z').symm v)) hL hL' hxx hinv
  unfold chartJac grad
  rw [hgrad f, hgrad g]
  exact det2_comp _ _ L

end Topological

section Metric

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The Jacobian of two Lipschitz functions is bounded by the area density. -/
theorem ae_abs_chartJac_le (z : M) {f g : M → ℝ} {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f)
    (hg : LipschitzWith Kg g) :
    ∀ᵐ x : Pl, x ∈ dom z → |chartJac z f g x| ≤
      Kf * Kg * areaDens z ((extChartAt (𝓡∂ 2) z).symm x) := by
  filter_upwards [ae_differentiableAt_comp_symm z hf, ae_differentiableAt_comp_symm z hg]
    with x h1 h2 hx
  have hxn := mem_interior_iff_mem_nhds.1 hx
  set y := (extChartAt (𝓡∂ 2) z).symm x with hy
  have hsrc : y ∈ (chartAt (EuclideanHalfSpace 2) z).source := by
    rw [← extChartAt_source (𝓡∂ 2)]
    exact (extChartAt (𝓡∂ 2) z).map_target (interior_subset hx)
  have hlin : ∀ (k : M → ℝ) (K : ℝ≥0), LipschitzWith K k →
      DifferentiableAt ℝ (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x →
      (A0 z y 0 0 * (grad (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x).1 +
          A0 z y 1 0 * (grad (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x).2) ^ 2 +
        (A0 z y 0 1 * (grad (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x).1 +
          A0 z y 1 1 * (grad (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x).2) ^ 2 ≤
        (K : ℝ) ^ 2 := by
    intro k K hk hd
    refine normalized_grad_le (transf_A0_gram z hsrc) fun w => ?_
    have h := abs_fderiv_comp_symm_le z hxn hk hd (WithLp.toLp 2 w)
    have he : fderiv ℝ (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x (WithLp.toLp 2 w) =
        w 0 * (grad (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x).1 +
        w 1 * (grad (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x).2 := by
      conv_lhs => rw [vec_eq_sum (WithLp.toLp 2 w), map_sum]
      simp [Fin.sum_univ_two, grad]
    rw [he] at h
    exact h
  have a1 := hlin f Kf hf (h1 hx)
  have a2 := hlin g Kg hg (h2 hx)
  have hdet := det_A0_mul_areaDens z hsrc
  have hDpos := areaDens_pos z hsrc
  unfold chartJac
  set P := grad (fun v => f ((extChartAt (𝓡∂ 2) z).symm v)) x
  set Q := grad (fun v => g ((extChartAt (𝓡∂ 2) z).symm v)) x
  set A := A0 z y
  set D := areaDens z y
  set v1 := A 0 0 * P.1 + A 1 0 * P.2
  set v2 := A 0 1 * P.1 + A 1 1 * P.2
  set w1 := A 0 0 * Q.1 + A 1 0 * Q.2
  set w2 := A 0 1 * Q.1 + A 1 1 * Q.2
  have hPQ : det2 P Q = D * (v1 * w2 - v2 * w1) := by
    have : D * (v1 * w2 - v2 * w1) = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * D * det2 P Q := by
      simp only [v1, v2, w1, w2, det2]
      ring
    rw [this, hdet, one_mul]
  have hb : |v1 * w2 - v2 * w1| ≤ Kf * Kg := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc (v1 * w2 - v2 * w1) ^ 2 ≤ (v1 ^ 2 + v2 ^ 2) * (w1 ^ 2 + w2 ^ 2) := by
          nlinarith [sq_nonneg (v1 * w1 + v2 * w2)]
      _ ≤ (Kf : ℝ) ^ 2 * (Kg : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  rw [hPQ, abs_mul, abs_of_pos hDpos, mul_comm]
  exact mul_le_mul_of_nonneg_right hb hDpos.le

omit [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] in
theorem measurable_chartJac (z : M) (f g : M → ℝ) : Measurable (chartJac z f g) :=
  ((measurable_fderiv_apply_const ℝ _ _).mul (measurable_fderiv_apply_const ℝ _ _)).sub
    ((measurable_fderiv_apply_const ℝ _ _).mul (measurable_fderiv_apply_const ℝ _ _))

/-- Weighted Jacobians are integrable over a chart of a surface of finite area. -/
theorem integrableOn_chartJac (hfin : μH[2] (univ : Set M) ≠ ⊤) (z : M) {f g h : M → ℝ}
    {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) (hh : Continuous h)
    {B : ℝ} (hB : ∀ y, |h y| ≤ B) :
    IntegrableOn (fun x => h ((extChartAt (𝓡∂ 2) z).symm x) * chartJac z f g x) (dom z) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB z)
  have hm : MeasurableSet (dom z) := isOpen_interior.measurableSet
  have hc : ContinuousOn (fun x => h ((extChartAt (𝓡∂ 2) z).symm x)) (dom z) :=
    hh.comp_continuousOn ((continuousOn_extChartAt_symm z).mono interior_subset)
  refine ⟨(hc.aestronglyMeasurable hm).mul (measurable_chartJac z f g).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc ∫⁻ x in dom z, ENNReal.ofReal ‖h ((extChartAt (𝓡∂ 2) z).symm x) * chartJac z f g x‖
      ≤ ∫⁻ x in dom z, ENNReal.ofReal (B * (Kf * Kg)) *
          ENNReal.ofReal (areaDens z ((extChartAt (𝓡∂ 2) z).symm x)) := by
        refine lintegral_mono_ae ?_
        refine (ae_restrict_iff' hm).2 ?_
        filter_upwards [ae_abs_chartJac_le z hf hg] with x hx hxd
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hB _) (hx hxd) (abs_nonneg _) hB0
    _ = ENNReal.ofReal (B * (Kf * Kg)) *
          ∫⁻ x in dom z, ENNReal.ofReal (areaDens z ((extChartAt (𝓡∂ 2) z).symm x)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (B * (Kf * Kg)) *
          (ENNReal.ofReal (Real.pi / 4) * μH[2] (univ : Set M)) := by
        gcongr
        exact (lintegral_areaDens_le z hm interior_subset).trans (by
          gcongr
          exact subset_univ _)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] in
/-- The Jacobian vanishes away from the support of the first function. -/
theorem chartJac_eq_zero (z : M) {f : M → ℝ} (g : M → ℝ) {C : Set M} (hC : IsClosed C)
    (hf : ∀ y ∉ C, f y = 0) {x : Pl} (hx : x ∈ dom z)
    (hxC : (extChartAt (𝓡∂ 2) z).symm x ∉ C) : chartJac z f g x = 0 := by
  have hc := continuousAt_extChartAt_symm'' (I := 𝓡∂ 2) (x := z) (interior_subset hx)
  have hev : (fun v => f ((extChartAt (𝓡∂ 2) z).symm v)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hc (hC.isOpen_compl.mem_nhds hxC)] with v hv using hf _ hv
  unfold chartJac grad
  rw [hev.fderiv_eq]
  simp [det2]

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] in
/-- **The signed integral does not depend on the chart.** -/
theorem signed_integral_change {σ : M → ℝ} {W : M → Set M}
    (hσ : ∀ z, (σ z = 1 ∨ σ z = -1) ∧ IsOpen (W z) ∧ z ∈ W z ∧
      W z ⊆ (chartAt (EuclideanHalfSpace 2) z).source ∧ ∀ z', ∀ y ∈ W z ∩ W z',
        0 < σ z * σ z' *
          coordDet (chartAt (EuclideanHalfSpace 2) z) (chartAt (EuclideanHalfSpace 2) z') y)
    (z z' : M) {f h : M → ℝ} (g : M → ℝ) (hh : ∀ y ∉ W z, h y = 0) {C : Set M} (hC : IsClosed C)
    (hCW : C ⊆ W z') (hf : ∀ y ∉ C, f y = 0) :
    σ z * ∫ x in dom z, h ((extChartAt (𝓡∂ 2) z).symm x) * chartJac z f g x =
      σ z' * ∫ x in dom z', h ((extChartAt (𝓡∂ 2) z').symm x) * chartJac z' f g x := by
  obtain ⟨hσz, hWo, -, hWs, hdet⟩ := hσ z
  obtain ⟨hσz', hWo', -, hWs', -⟩ := hσ z'
  set ψ := (extChartAt (𝓡∂ 2) z).symm with hψ
  set ψ' := (extChartAt (𝓡∂ 2) z').symm with hψ'
  set τ : Pl → Pl := fun v => extChartAt (𝓡∂ 2) z' (ψ v) with hτ
  -- both integrals only see the overlap
  have hred : ∀ w : M, ∫ x in dom w, h ((extChartAt (𝓡∂ 2) w).symm x) * chartJac w f g x =
      ∫ x in dom w ∩ (extChartAt (𝓡∂ 2) w).symm ⁻¹' (W z ∩ W z'),
        h ((extChartAt (𝓡∂ 2) w).symm x) * chartJac w f g x := by
    intro w
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_interior.measurableSet
      inter_subset_left ?_
    rintro x ⟨hx, hxn⟩
    by_cases h1 : (extChartAt (𝓡∂ 2) w).symm x ∈ W z
    · have h2 : (extChartAt (𝓡∂ 2) w).symm x ∉ C := fun hc => hxn ⟨hx, h1, hCW hc⟩
      rw [chartJac_eq_zero w g hC hf hx h2, mul_zero]
    · rw [hh _ h1, zero_mul]
  rw [hred z, hred z']
  set A := dom z ∩ ψ ⁻¹' (W z ∩ W z') with hA
  set A' := dom z' ∩ ψ' ⁻¹' (W z ∩ W z') with hA'
  have hsrc : ∀ {w : M} {y : M}, y ∈ (chartAt (EuclideanHalfSpace 2) w).source →
      y ∈ (extChartAt (𝓡∂ 2) w).source := fun {w y} hy => by rwa [extChartAt_source]
  have hAo : IsOpen A :=
    ((continuousOn_extChartAt_symm z).mono interior_subset).isOpen_inter_preimage
      isOpen_interior (hWo.inter hWo')
  have hinv : ∀ x ∈ A, ψ' (τ x) = ψ x := fun x hx =>
    (extChartAt (𝓡∂ 2) z').left_inv (hsrc (hWs' hx.2.2))
  have himg : τ '' A = A' := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨change_mem_dom z z' hx.1 (hsrc (hWs' hx.2.2)), ?_⟩
      change ψ' (τ x) ∈ W z ∩ W z'
      rw [hinv x hx]
      exact hx.2
    · rintro ⟨hv, hvW⟩
      have h1 := change_mem_dom z' z hv (hsrc (hWs hvW.1))
      have h2 : ψ (extChartAt (𝓡∂ 2) z (ψ' v)) = ψ' v :=
        (extChartAt (𝓡∂ 2) z).left_inv (hsrc (hWs hvW.1))
      refine ⟨extChartAt (𝓡∂ 2) z (ψ' v), ⟨h1, ?_⟩, ?_⟩
      · change ψ (extChartAt (𝓡∂ 2) z (ψ' v)) ∈ W z ∩ W z'
        rw [h2]
        exact hvW
      · simp only [hτ]
        rw [h2]
        exact (extChartAt (𝓡∂ 2) z').right_inv (interior_subset hv)
  have hinj : InjOn τ A := by
    intro x hx y hy hxy
    have h1 : ψ x = ψ y := by rw [← hinv x hx, ← hinv y hy, hxy]
    exact (extChartAt (𝓡∂ 2) z).symm.injOn (interior_subset hx.1) (interior_subset hy.1) h1
  have hder : ∀ x ∈ A, ∃ L : Pl →L[ℝ] Pl, HasFDerivAt τ L x ∧
      L.det = coordDet (chartAt (EuclideanHalfSpace 2) z) (chartAt (EuclideanHalfSpace 2) z')
        (ψ x) := fun x hx => hasFDerivAt_coordChange z z' hx.1 (hWs' hx.2.2)
  choose! L hL hLdet using hder
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hAo.measurableSet
    (fun x hx => (hL x hx).hasFDerivWithinAt) hinj, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun hAo.measurableSet fun x hx => ?_
  have hd := hdet z' (ψ x) hx.2
  rw [← hLdet x hx] at hd
  simp only [smul_eq_mul]
  rw [hinv x hx, chartJac_change z z' f g hx.1 (hsrc (hWs' hx.2.2)) (hL x hx)]
  have habs : σ z' * |(L x).det| = σ z * (L x).det := by
    rcases hσz with h1 | h1 <;> rcases hσz' with h2 | h2 <;> rw [h1, h2] at hd ⊢
    · rw [abs_of_pos (by linarith)]
    · rw [abs_of_neg (by linarith)]
      ring
    · rw [abs_of_neg (by linarith)]
      ring
    · rw [abs_of_pos (by linarith)]
  calc σ z * (h (ψ x) * ((L x).det * chartJac z' f g (τ x)))
      = σ z * (L x).det * (h (ψ x) * chartJac z' f g (τ x)) := by ring
    _ = σ z' * |(L x).det| * (h (ψ x) * chartJac z' f g (τ x)) := by rw [habs]
    _ = _ := by ring

end Metric

end ChartChange
