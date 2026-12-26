/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.MobiusBandDensity
public import GromovFillingArea.SurfaceOrientation

/-!
# Area does not depend on the charts

Let `M` be a `C¹` surface, possibly with boundary, with a continuous Riemannian metric. For any
chart `e` of the maximal `C¹` atlas, `chartDens e x = √(det Gram)` is the area density at the point
`x` of the coordinate domain, where the Gram matrix is that of the coordinate vector fields.

* `chartDens_change`: `chartDens e x = |det Dτ(x)| chartDens e' (τ x)` for the coordinate change
  `τ` from `e` to `e'`.
* `setLIntegral_change`: so the density integral of a set in two charts is the same in both. No
  distance or Hausdorff measure is involved.
* `lintegral_chartDens_eq`: the density integral in any chart is `(π / 4) μH[2]`.
* `tsum_chartDens_eq_tsum`: the total area is the same for any two partitions into chart pieces,
  with any charts.
-/

@[expose] public section

namespace ChartIndependentArea

open RiemannArea RiemannChart RiemannAreaIntegral SurfaceOrientation Bundle Manifold Set Filter
  Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### Linear algebra -/

/-- The Gram determinant of the images of the two basis vectors. -/
noncomputable def gramDet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : Pl →ₗ[ℝ] V) : ℝ :=
  inner ℝ (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 0 1)) *
    inner ℝ (L (EuclideanSpace.single 1 1)) (L (EuclideanSpace.single 1 1)) -
    inner ℝ (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) ^ 2

theorem det_eq (A : Pl →ₗ[ℝ] Pl) : LinearMap.det A =
    A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 1 1) 1 -
      A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 0 1) 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The Gram determinant changes by the square of the determinant. -/
theorem gramDet_comp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : Pl →ₗ[ℝ] V) (A : Pl →ₗ[ℝ] Pl) :
    gramDet (L ∘ₗ A) = LinearMap.det A ^ 2 * gramDet L := by
  have h : ∀ v : Pl, L v = v 0 • L (EuclideanSpace.single 0 1) +
      v 1 • L (EuclideanSpace.single 1 1) := fun v => by
    conv_lhs => rw [vec_eq_sum v]
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul]
  rw [det_eq]
  simp only [gramDet, LinearMap.comp_apply]
  rw [h (A (EuclideanSpace.single 0 1)), h (A (EuclideanSpace.single 1 1))]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1))]
  ring

theorem sqrt_gramDet_comp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : Pl →ₗ[ℝ] V) (A : Pl →ₗ[ℝ] Pl) :
    √(gramDet (L ∘ₗ A)) = |LinearMap.det A| * √(gramDet L) := by
  rw [gramDet_comp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-! ### The density in an arbitrary chart -/

section Density

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The derivative of the coordinate change from `e` to `e'` at the point `y`. -/
noncomputable def coordDeriv (e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (y : M) :
    Pl →L[ℝ] Pl :=
  fderivWithin ℝ (e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm) (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) y)

variable {e e' e'' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}

theorem coordDeriv_comp [IsManifold (𝓡∂ 2) 1 M]
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M)
    (he'' : e'' ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) {y : M} (hy : y ∈ e.source)
    (hy' : y ∈ e'.source) (hy'' : y ∈ e''.source) :
    coordDeriv e e'' y = coordDeriv e' e'' y ∘L coordDeriv e e' y := by
  have hu := (𝓡∂ 2).uniqueDiffOn _ (mem_range_self (e y))
  have hval : (e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm) (e.extend (𝓡∂ 2) y) =
      e'.extend (𝓡∂ 2) y := by
    simp only [Function.comp_apply, e.extend_left_inv hy]
  have hd1 := differentiableWithinAt_coordChange he he' hy hy'
  have hd2 := differentiableWithinAt_coordChange he' he'' hy' hy''
  rw [← hval] at hd2
  have hcomp := fderivWithin_comp (e.extend (𝓡∂ 2) y) hd2 hd1
    (fun x _ => mem_range_self _) hu
  have heq : (e''.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm) =ᶠ[𝓝[range (𝓡∂ 2)]
      (e.extend (𝓡∂ 2) y)] (e''.extend (𝓡∂ 2) ∘ (e'.extend (𝓡∂ 2)).symm) ∘
        (e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm) := by
    filter_upwards [coordDom_mem_nhdsWithin hy hy'] with x hx
    simp only [Function.comp_apply, e'.extend_left_inv hx.2]
  unfold coordDeriv
  rw [heq.fderivWithin_eq (by
    simp only [Function.comp_apply, e.extend_left_inv hy, e'.extend_left_inv hy']), hcomp, hval]

variable [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]

/-- **The area density `√(det Gram)` of the chart `e`** at the point `x` of its coordinate domain.
The Gram matrix is that of the coordinate vectors, the images of the basis vectors under the
derivative of the inverse chart. -/
noncomputable def chartDens (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (x : Pl) : ℝ :=
  √(gramDet (V := TangentSpace (𝓡∂ 2) ((e.extend (𝓡∂ 2)).symm x))
    (mfderivWithin 𝓘(ℝ, Pl) (𝓡∂ 2) (e.extend (𝓡∂ 2)).symm (range (𝓡∂ 2)) x).toLinearMap)

/-- The density at the point `y`, computed in the preferred chart at `y`. -/
noncomputable def densAt (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (y : M) : ℝ :=
  √(gramDet (V := TangentSpace (𝓡∂ 2) y)
    (coordDeriv e (chartAt (EuclideanHalfSpace 2) y) y).toLinearMap)

variable [IsManifold (𝓡∂ 2) 1 M]

omit [ChartedSpace (EuclideanHalfSpace 2) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] [IsManifold (𝓡∂ 2) 1 M] in
theorem mem_source_of_mem_target {x : Pl} (hx : x ∈ (e.extend (𝓡∂ 2)).target) :
    (e.extend (𝓡∂ 2)).symm x ∈ e.source := by
  rw [← e.extend_source (I := 𝓡∂ 2)]
  exact (e.extend (𝓡∂ 2)).map_target hx

omit [IsManifold (𝓡∂ 2) 1 M] in
theorem chartDens_eq_densAt (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) {x : Pl}
    (hx : x ∈ (e.extend (𝓡∂ 2)).target) :
    chartDens e x = densAt e ((e.extend (𝓡∂ 2)).symm x) := by
  have hr : x ∈ range (𝓡∂ 2) := e.extend_target_subset_range hx
  have hd : MDifferentiableWithinAt 𝓘(ℝ, Pl) (𝓡∂ 2) (e.extend (𝓡∂ 2)).symm (range (𝓡∂ 2)) x := by
    have h1 : e.extend (𝓡∂ 2) ((e.extend (𝓡∂ 2)).symm x) = x := (e.extend (𝓡∂ 2)).right_inv hx
    have h2 := e.extend_target_mem_nhdsWithin (I := 𝓡∂ 2) (mem_source_of_mem_target hx)
    rw [h1] at h2
    have h3 := contMDiffOn_extend_symm he
    rw [← e.extend_target'] at h3
    exact ((h3 x hx).mdifferentiableWithinAt one_ne_zero).mono_of_mem_nhdsWithin h2
  rw [chartDens, densAt, hd.mfderivWithin_abuse, coordDeriv, (e.extend (𝓡∂ 2)).right_inv hx]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, preimage_id, modelWithCornersSelf_coe, range_id, inter_univ, id_eq,
    Function.comp_id]
  rfl

theorem densAt_change (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) {y : M} (hy : y ∈ e.source)
    (hy' : y ∈ e'.source) : densAt e y = |coordDet e e' y| * densAt e' y := by
  rw [densAt, coordDeriv_comp he he' (IsManifold.chart_mem_maximalAtlas y) hy hy'
    (mem_chart_source _ y)]
  exact sqrt_gramDet_comp (V := TangentSpace (𝓡∂ 2) y) _ _

/-- **The transformation law of the area density:** with the coordinate change `τ` from `e` to
`e'`, `chartDens e x = |det Dτ(x)| chartDens e' (τ x)`. -/
theorem chartDens_change (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) {x : Pl} (hx : x ∈ coordDom e e') :
    chartDens e x = |(fderivWithin ℝ (e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm)
      (range (𝓡∂ 2)) x).det| * chartDens e' (e'.extend (𝓡∂ 2) ((e.extend (𝓡∂ 2)).symm x)) := by
  have hy' : (e.extend (𝓡∂ 2)).symm x ∈ e'.source := hx.2
  have hs : (e.extend (𝓡∂ 2)).symm x ∈ (e'.extend (𝓡∂ 2)).source := by rwa [e'.extend_source]
  rw [chartDens_eq_densAt he hx.1, chartDens_eq_densAt he' ((e'.extend (𝓡∂ 2)).map_source hs),
    e'.extend_left_inv hy', densAt_change he he' (mem_source_of_mem_target hx.1) hy', coordDet,
    (e.extend (𝓡∂ 2)).right_inv hx.1]

/-- For the preferred charts this is the density of `RiemannArea`. -/
theorem areaDens_eq_chartDens (z : M) {x : Pl} (hx : x ∈ (extChartAt (𝓡∂ 2) z).target) :
    areaDens z ((extChartAt (𝓡∂ 2) z).symm x) =
      chartDens (chartAt (EuclideanHalfSpace 2) z) x := by
  have hs : (extChartAt (𝓡∂ 2) z).symm x ∈ (chartAt (EuclideanHalfSpace 2) z).source :=
    mem_source_of_mem_target (e := chartAt (EuclideanHalfSpace 2) z) hx
  have h1 : chartDens (chartAt (EuclideanHalfSpace 2) z) x =
      densAt (chartAt (EuclideanHalfSpace 2) z) ((extChartAt (𝓡∂ 2) z).symm x) :=
    chartDens_eq_densAt (e := chartAt (EuclideanHalfSpace 2) z)
      (IsManifold.chart_mem_maximalAtlas z) hx
  rw [h1]
  generalize (extChartAt (𝓡∂ 2) z).symm x = y at hs
  have hf : ∀ i, frame z i y = coordDeriv (chartAt (EuclideanHalfSpace 2) z)
      (chartAt (EuclideanHalfSpace 2) y) y (EuclideanSpace.single i 1) := fun i => by
    rw [frame, TangentBundle.symmL_trivializationAt_eq_core hs,
      tangentBundleCore_coordChange_achart]
    rfl
  have hg : ∀ i j, gram z y i j = inner ℝ (frame z i y) (frame z j y) := fun _ _ => rfl
  rw [areaDens, hg, hg, hg, hf, hf]
  rfl

/-- **Chart independence in coordinates.** The density integral over a set `S` in the chart `e`
equals the density integral over the same set of points in the chart `e'`. -/
theorem setLIntegral_change (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) {S : Set Pl} (hS : MeasurableSet S)
    (hSd : S ⊆ coordDom e e') :
    ∫⁻ x in S, ENNReal.ofReal (chartDens e x) =
      ∫⁻ x in (e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm) '' S,
        ENNReal.ofReal (chartDens e' x) := by
  have hr : S ⊆ range (𝓡∂ 2) := fun x hx => e.extend_target_subset_range (hSd hx).1
  have hinj : InjOn (e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm) S := by
    refine (e'.extend (𝓡∂ 2)).injOn.comp
      ((e.extend (𝓡∂ 2)).symm.injOn.mono fun x hx => (hSd hx).1) fun x hx => ?_
    rw [e'.extend_source]
    exact (hSd hx).2
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS (fun x hx => ?_) hinj]
  · refine setLIntegral_congr_fun hS fun x hx => ?_
    rw [chartDens_change he he' (hSd hx), ENNReal.ofReal_mul (abs_nonneg _)]
    rfl
  · have h := differentiableWithinAt_coordChange he he'
      (mem_source_of_mem_target (hSd hx).1) (hSd hx).2
    rw [(e.extend (𝓡∂ 2)).right_inv (hSd hx).1] at h
    exact h.hasFDerivWithinAt.mono hr

end Density

/-! ### The Hausdorff area in an arbitrary chart -/

section Area

variable {M : Type*} [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}

omit [ChartedSpace (EuclideanHalfSpace 2) M] in
theorem measurableSet_symm_image (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) {S : Set Pl}
    (hS : MeasurableSet S) (hST : S ⊆ (e.extend (𝓡∂ 2)).target) :
    MeasurableSet ((e.extend (𝓡∂ 2)).symm '' S) := by
  rw [(e.extend (𝓡∂ 2)).symm_image_eq_source_inter_preimage hST, ← Subtype.image_preimage_coe]
  exact e.isOpen_extend_source.measurableSet.subtype_image
    (e.continuousOn_extend.domRestrict.measurable hS)

variable [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

/-- The area formula for a set that also lies in the preferred chart at `z`. -/
theorem lintegral_chartDens_eq_of_subset (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) (z : M)
    {S : Set Pl} (hS : MeasurableSet S)
    (hSd : S ⊆ coordDom e (chartAt (EuclideanHalfSpace 2) z)) :
    ∫⁻ x in S, ENNReal.ofReal (chartDens e x) =
      ENNReal.ofReal (Real.pi / 4) * μH[2] ((e.extend (𝓡∂ 2)).symm '' S) := by
  have hST : S ⊆ (e.extend (𝓡∂ 2)).target := fun x hx => (hSd hx).1
  have hA := measurableSet_symm_image e hS hST
  have hAz : (e.extend (𝓡∂ 2)).symm '' S ⊆ (extChartAt (𝓡∂ 2) z).source := by
    rintro _ ⟨x, hx, rfl⟩
    rw [extChartAt_source]
    exact (hSd hx).2
  rw [setLIntegral_change he (IsManifold.chart_mem_maximalAtlas z) hS hSd,
    ← lintegral_reading z hA hAz]
  have himg : ((chartAt (EuclideanHalfSpace 2) z).extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm) '' S =
      reading z ((e.extend (𝓡∂ 2)).symm '' S) := by
    rw [image_comp]
    exact (extChartAt (𝓡∂ 2) z).image_eq_target_inter_inv_preimage hAz
  rw [himg]
  exact setLIntegral_congr_fun (measurableSet_reading z hA) fun x hx => by
    rw [areaDens_eq_chartDens z hx.1]

/-- **The area formula in any chart.** For every chart `e` of the maximal `C¹` atlas and every
measurable set in it, the integral of `√(det Gram)` is `(π / 4) μH[2]`. The right side does not
mention the chart. -/
theorem lintegral_chartDens_eq (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) {S : Set Pl}
    (hS : MeasurableSet S) (hST : S ⊆ (e.extend (𝓡∂ 2)).target) :
    ∫⁻ x in S, ENNReal.ofReal (chartDens e x) =
      ENNReal.ofReal (Real.pi / 4) * μH[2] ((e.extend (𝓡∂ 2)).symm '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set ψ := (e.extend (𝓡∂ 2)).symm with hψ
  have hloc : ∀ x ∈ S, ∃ O : Set Pl, IsOpen O ∧ x ∈ O ∧
      S ∩ O ⊆ coordDom e (chartAt (EuclideanHalfSpace 2) (ψ x)) := fun x hx => by
    have h1 := coordDom_mem_nhdsWithin (mem_source_of_mem_target (hST hx))
      (mem_chart_source (EuclideanHalfSpace 2) (ψ x))
    rw [(e.extend (𝓡∂ 2)).right_inv (hST hx)] at h1
    obtain ⟨O, hO, hxO, hOs⟩ := mem_nhdsWithin.1 h1
    exact ⟨O, hO, hxO, fun y hy => hOs ⟨hy.2, e.extend_target_subset_range (hST hy.1)⟩⟩
  choose! O hOo hxO hOs using hloc
  obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (fun x hx => mem_nhdsWithin_of_mem_nhds ((hOo x hx).mem_nhds (hxO x hx)) :
      ∀ x ∈ S, O x ∈ 𝓝[S] x)
  have htne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨y, hy⟩
  obtain ⟨f, hf⟩ := htc.exists_eq_range htne
  have hfS : ∀ n, f n ∈ S := fun n => htS (hf ▸ mem_range_self n)
  set T : ℕ → Set Pl := fun n => S ∩ disjointed (fun n => O (f n)) n with hT
  have hTm : ∀ n, MeasurableSet (T n) := fun n =>
    hS.inter (MeasurableSet.disjointed (fun n => (hOo _ (hfS n)).measurableSet) n)
  have hTd : Pairwise (Function.onFun Disjoint T) := fun i j hij =>
    (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
  have hTU : ⋃ n, T n = S := by
    rw [hT, ← inter_iUnion, iUnion_disjointed]
    refine inter_eq_left.2 fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    rw [hf] at hy
    obtain ⟨n, rfl⟩ := hy
    exact mem_iUnion.2 ⟨n, hxy⟩
  have hTS : ∀ n, T n ⊆ (e.extend (𝓡∂ 2)).target := fun n => inter_subset_left.trans hST
  have hinj : InjOn ψ (e.extend (𝓡∂ 2)).target := (e.extend (𝓡∂ 2)).symm.injOn
  have himd : Pairwise (Function.onFun Disjoint fun n => ψ '' T n) := fun i j hij =>
    disjoint_image_image fun x hx y hy h =>
      (hTd hij).ne_of_mem hx hy (hinj (hTS i hx) (hTS j hy) h)
  have hL : ∫⁻ x in S, ENNReal.ofReal (chartDens e x) =
      ∑' n, ∫⁻ x in T n, ENNReal.ofReal (chartDens e x) := by
    conv_lhs => rw [← hTU]
    exact lintegral_iUnion hTm hTd _
  have hR : μH[2] (ψ '' S) = ∑' n, μH[2] (ψ '' T n) := by
    conv_lhs => rw [← hTU, image_iUnion]
    exact measure_iUnion himd fun n => measurableSet_symm_image e (hTm n) (hTS n)
  rw [hL, hR, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => lintegral_chartDens_eq_of_subset he (ψ (f n)) (hTm n)
    ((inter_subset_inter_right _ (disjointed_subset _ n)).trans (hOs _ (hfS n)))

/-- The coordinates of the points of `A` in the chart `e`. -/
noncomputable def coords (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (A : Set M) :
    Set Pl :=
  e.extend (𝓡∂ 2) '' A

/-- The area of a measurable set `A` inside the chart `e`, as a density integral. -/
theorem lintegral_coords (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) {A : Set M}
    (hA : MeasurableSet A) (hAe : A ⊆ e.source) :
    ∫⁻ x in coords e A, ENNReal.ofReal (chartDens e x) =
      ENNReal.ofReal (Real.pi / 4) * μH[2] A := by
  have hs : A ⊆ (e.extend (𝓡∂ 2)).source := by rwa [e.extend_source]
  have ht : MeasurableSet (e.extend (𝓡∂ 2)).target := by
    rw [e.extend_target]
    exact ((e.open_target.preimage (𝓡∂ 2).continuous_symm).measurableSet).inter
      (𝓡∂ 2).isClosed_range.measurableSet
  have hm : MeasurableSet (coords e A) := by
    rw [coords, (e.extend (𝓡∂ 2)).image_eq_target_inter_inv_preimage hs,
      ← Subtype.image_preimage_coe]
    exact ht.subtype_image (e.continuousOn_extend_symm.domRestrict.measurable hA)
  rw [lintegral_chartDens_eq he hm ((e.extend (𝓡∂ 2)).mapsTo.mono_left hs).image_subset, coords,
    (e.extend (𝓡∂ 2)).symm_image_image_of_subset_source hs]

/-- **The total area in arbitrary charts.** -/
theorem tsum_lintegral_chartDens {κ : Type*} [Countable κ]
    {e : κ → OpenPartialHomeomorph M (EuclideanHalfSpace 2)} {A : κ → Set M}
    (he : ∀ k, e k ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) (hA : ∀ k, MeasurableSet (A k))
    (hAe : ∀ k, A k ⊆ (e k).source) (hd : Pairwise (Function.onFun Disjoint A))
    (hU : ⋃ k, A k = univ) :
    ∑' k, ∫⁻ x in coords (e k) (A k), ENNReal.ofReal (chartDens (e k) x) =
      ENNReal.ofReal (Real.pi / 4) * μH[2] (univ : Set M) := by
  rw [← hU, measure_iUnion hd hA, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun k => lintegral_coords (he k) (hA k) (hAe k)

/-- **Chart independence of area.** Any two countable measurable partitions into chart pieces, with
any charts of the maximal `C¹` atlas, give the same total area. -/
theorem tsum_chartDens_eq_tsum {κ κ' : Type*} [Countable κ] [Countable κ']
    {e : κ → OpenPartialHomeomorph M (EuclideanHalfSpace 2)} {A : κ → Set M}
    {e' : κ' → OpenPartialHomeomorph M (EuclideanHalfSpace 2)} {A' : κ' → Set M}
    (he : ∀ k, e k ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) (hA : ∀ k, MeasurableSet (A k))
    (hAe : ∀ k, A k ⊆ (e k).source) (hd : Pairwise (Function.onFun Disjoint A))
    (hU : ⋃ k, A k = univ)
    (he' : ∀ k, e' k ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) (hA' : ∀ k, MeasurableSet (A' k))
    (hAe' : ∀ k, A' k ⊆ (e' k).source) (hd' : Pairwise (Function.onFun Disjoint A'))
    (hU' : ⋃ k, A' k = univ) :
    ∑' k, ∫⁻ x in coords (e k) (A k), ENNReal.ofReal (chartDens (e k) x) =
      ∑' k, ∫⁻ x in coords (e' k) (A' k), ENNReal.ofReal (chartDens (e' k) x) :=
  (tsum_lintegral_chartDens he hA hAe hd hU).trans
    (tsum_lintegral_chartDens he' hA' hAe' hd' hU').symm

end Area

/-- The area of the flat Möbius band is `π²` in any charts of its maximal `C¹` atlas. -/
theorem tsum_mobiusBand {κ : Type*} [Countable κ]
    {e : κ → OpenPartialHomeomorph MobiusBand.Band (EuclideanHalfSpace 2)}
    {A : κ → Set MobiusBand.Band}
    (he : ∀ k, e k ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 MobiusBand.Band)
    (hA : ∀ k, MeasurableSet (A k)) (hAe : ∀ k, A k ⊆ (e k).source)
    (hd : Pairwise (Function.onFun Disjoint A)) (hU : ⋃ k, A k = univ) :
    ∑' k, ∫⁻ x in coords (e k) (A k), ENNReal.ofReal (chartDens (e k) x) =
      ENNReal.ofReal (Real.pi ^ 2) :=
  (tsum_lintegral_chartDens he hA hAe hd hU).trans MobiusBand.area_eq

end ChartIndependentArea

end
