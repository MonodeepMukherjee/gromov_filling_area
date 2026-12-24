/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ChartStokes

/-!
# Orientable surfaces and signs of charts

Mathlib has no notion of orientable manifold. `IsOrientable M` is the textbook definition: `M` is
covered by a family of `C¹` charts whose coordinate changes have positive Jacobian determinant.

The rest of the development uses the preferred charts `extChartAt z`. `exists_chart_signs` gives
each of them a sign `σ z = ±1` near `z` such that `σ z · σ z' · det (coordinate change) > 0` where
two of the neighbourhoods meet.
-/

@[expose] public section

namespace SurfaceOrientation

open Set Filter Topology RiemannArea Bundle Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The Jacobian determinant of the coordinate change from the chart `e` to the chart `e'` at the
point `y`, taken within the closed half-plane. -/
noncomputable def coordDet (e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (y : M) : ℝ :=
  (fderivWithin ℝ (e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm) (range (𝓡∂ 2))
    (e.extend (𝓡∂ 2) y)).det

variable (M) in
/-- **Orientable surface with boundary**: there is a family of `C¹` charts covering `M` such that
all coordinate changes between them have positive Jacobian determinant. -/
def IsOrientable : Prop :=
  ∃ 𝒜 ⊆ IsManifold.maximalAtlas (𝓡∂ 2) 1 M, (∀ x : M, ∃ e ∈ 𝒜, x ∈ e.source) ∧
    ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, ∀ x ∈ e.source ∩ e'.source, 0 < coordDet e e' x

variable {e e' e'' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}

/-- The domain of the coordinate change. -/
noncomputable def coordDom (e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) : Set Pl :=
  (e.extend (𝓡∂ 2)).target ∩ (e.extend (𝓡∂ 2)).symm ⁻¹' e'.source

omit [ChartedSpace (EuclideanHalfSpace 2) M] in
theorem coordDom_mem_nhdsWithin {y : M} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    coordDom e e' ∈ 𝓝[range (𝓡∂ 2)] (e.extend (𝓡∂ 2) y) := by
  refine inter_mem (e.extend_target_mem_nhdsWithin hy) ?_
  refine mem_nhdsWithin_of_mem_nhds (e.continuousAt_extend_symm hy ?_)
  rw [e.extend_left_inv hy]
  exact e'.open_source.mem_nhds hy'

theorem contDiffOn_coordChange [IsManifold (𝓡∂ 2) 1 M]
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) :
    ContDiffOn ℝ 1 (e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm) (coordDom e e') := by
  rw [← contMDiffOn_iff_contDiffOn]
  refine (e'.contMDiffOn_extend he').comp ?_ fun x hx => hx.2
  refine (contMDiffOn_extend_symm he).mono fun x hx => ?_
  rw [← e.extend_target']
  exact hx.1

theorem differentiableWithinAt_coordChange [IsManifold (𝓡∂ 2) 1 M]
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) {y : M} (hy : y ∈ e.source)
    (hy' : y ∈ e'.source) :
    DifferentiableWithinAt ℝ (e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm) (range (𝓡∂ 2))
      (e.extend (𝓡∂ 2) y) := by
  have hm := coordDom_mem_nhdsWithin hy hy'
  have hy1 : e.extend (𝓡∂ 2) y ∈ range (𝓡∂ 2) := mem_range_self _
  exact ((contDiffOn_coordChange he he').differentiableOn one_ne_zero _
    (mem_of_mem_nhdsWithin hy1 hm)).mono_of_mem_nhdsWithin hm

/-- Coordinate changes compose, so their determinants multiply. -/
theorem coordDet_mul [IsManifold (𝓡∂ 2) 1 M]
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M)
    (he'' : e'' ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) {y : M} (hy : y ∈ e.source)
    (hy' : y ∈ e'.source) (hy'' : y ∈ e''.source) :
    coordDet e e'' y = coordDet e' e'' y * coordDet e e' y := by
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
  unfold coordDet
  rw [heq.fderivWithin_eq (by
    simp only [Function.comp_apply, e.extend_left_inv hy, e'.extend_left_inv hy']), hcomp, hval]
  exact LinearMap.det_comp _ _

omit [ChartedSpace (EuclideanHalfSpace 2) M] in
theorem coordDet_self {y : M} (hy : y ∈ e.source) : coordDet e e y = 1 := by
  have hu : UniqueDiffWithinAt ℝ (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) y) :=
    (𝓡∂ 2).uniqueDiffOn _ (mem_range_self (e y))
  have heq : (e.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm) =ᶠ[𝓝[range (𝓡∂ 2)]
      (e.extend (𝓡∂ 2) y)] id := by
    filter_upwards [e.extend_target_mem_nhdsWithin hy] with x hx
    exact (e.extend (𝓡∂ 2)).right_inv hx
  unfold coordDet
  rw [heq.fderivWithin_eq (by simp only [Function.comp_apply, e.extend_left_inv hy, id]),
    fderivWithin_id hu]
  exact LinearMap.det_id

/-- The Jacobian determinant is continuous. -/
theorem continuousAt_coordDet [IsManifold (𝓡∂ 2) 1 M]
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) {y : M} (hy : y ∈ e.source)
    (hy' : y ∈ e'.source) : ContinuousAt (coordDet e e') y := by
  set S := coordDom e e' with hS
  set t := e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm with ht
  have hSr : S ⊆ range (𝓡∂ 2) := inter_subset_left.trans (e.extend_target_subset_range)
  have hloc : ∀ x ∈ S, S ∈ 𝓝[range (𝓡∂ 2)] x := by
    intro x hx
    have h1 : (e.extend (𝓡∂ 2)).symm x ∈ e.source := by
      have := (e.extend (𝓡∂ 2)).map_target hx.1
      rwa [e.extend_source] at this
    have h2 := coordDom_mem_nhdsWithin h1 hx.2
    rwa [(e.extend (𝓡∂ 2)).right_inv hx.1] at h2
  have huS : UniqueDiffOn ℝ S := fun x hx =>
    ((𝓡∂ 2).uniqueDiffOn x (hSr hx)).mono_nhds (nhdsWithin_le_iff.2 (hloc x hx))
  have hc := (contDiffOn_coordChange he he').continuousOn_fderivWithin huS le_rfl
  have hyr : e.extend (𝓡∂ 2) y ∈ range (𝓡∂ 2) := mem_range_self (e y)
  have hyS : e.extend (𝓡∂ 2) y ∈ S :=
    mem_of_mem_nhdsWithin hyr (coordDom_mem_nhdsWithin hy hy')
  have heq : ∀ x ∈ S, fderivWithin ℝ t (range (𝓡∂ 2)) x = fderivWithin ℝ t S x := fun x hx =>
    fderivWithin_of_mem_nhdsWithin (hloc x hx) ((𝓡∂ 2).uniqueDiffOn x (hSr hx))
      ((contDiffOn_coordChange he he').differentiableOn one_ne_zero x hx)
  have h1 : ContinuousWithinAt (fun x => fderivWithin ℝ t (range (𝓡∂ 2)) x) (range (𝓡∂ 2))
      (e.extend (𝓡∂ 2) y) :=
    ((hc _ hyS).congr heq (heq _ hyS)).mono_of_mem_nhdsWithin (hloc _ hyS)
  have h2 : Tendsto (e.extend (𝓡∂ 2)) (𝓝 y) (𝓝[range (𝓡∂ 2)] (e.extend (𝓡∂ 2) y)) :=
    tendsto_nhdsWithin_iff.2 ⟨e.continuousAt_extend hy,
      Eventually.of_forall fun x => mem_range_self (e x)⟩
  exact (ContinuousLinearMap.continuous_det.tendsto _).comp (h1.tendsto.comp h2)

/-- **Signs of the preferred charts.** On an orientable surface every point `z` has a
neighbourhood `W z` in its preferred chart and a sign `σ z`, such that `σ z σ z'` is the sign of
the Jacobian of the coordinate change wherever `W z` and `W z'` meet. -/
theorem exists_chart_signs [IsManifold (𝓡∂ 2) 1 M] (hor : IsOrientable M) :
    ∃ (σ : M → ℝ) (W : M → Set M), ∀ z, (σ z = 1 ∨ σ z = -1) ∧ IsOpen (W z) ∧ z ∈ W z ∧
      W z ⊆ (chartAt (EuclideanHalfSpace 2) z).source ∧ ∀ z', ∀ y ∈ W z ∩ W z',
        0 < σ z * σ z' *
          coordDet (chartAt (EuclideanHalfSpace 2) z) (chartAt (EuclideanHalfSpace 2) z') y := by
  obtain ⟨𝒜, h𝒜, hcov, hpos⟩ := hor
  choose e he𝒜 hze using hcov
  have hc : ∀ z : M, chartAt (EuclideanHalfSpace 2) z ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M :=
    fun z => IsManifold.chart_mem_maximalAtlas z
  have hinv : ∀ z y, y ∈ (chartAt (EuclideanHalfSpace 2) z).source → y ∈ (e z).source →
      coordDet (e z) (chartAt (EuclideanHalfSpace 2) z) y *
        coordDet (chartAt (EuclideanHalfSpace 2) z) (e z) y = 1 := fun z y h1 h2 => by
    rw [← coordDet_mul (hc z) (h𝒜 (he𝒜 z)) (hc z) h1 h2 h1, coordDet_self h1]
  set σ : M → ℝ := fun z =>
    if 0 < coordDet (chartAt (EuclideanHalfSpace 2) z) (e z) z then 1 else -1 with hσ
  have hσ1 : ∀ z, σ z = 1 ∨ σ z = -1 := fun z => by
    simp only [hσ]
    split_ifs <;> simp
  have hσz : ∀ z, 0 < σ z * coordDet (chartAt (EuclideanHalfSpace 2) z) (e z) z := by
    intro z
    have hne : coordDet (chartAt (EuclideanHalfSpace 2) z) (e z) z ≠ 0 := by
      have h := hinv z z (mem_chart_source _ z) (hze z)
      exact right_ne_zero_of_mul (h ▸ one_ne_zero)
    simp only [hσ]
    split_ifs with h
    · linarith
    · have := lt_of_le_of_ne (not_lt.1 h) hne
      linarith
  have hev : ∀ z, ∀ᶠ y in 𝓝 z, (y ∈ (chartAt (EuclideanHalfSpace 2) z).source ∧
      y ∈ (e z).source) ∧ 0 < σ z * coordDet (chartAt (EuclideanHalfSpace 2) z) (e z) y := by
    intro z
    have h1 : ∀ᶠ y in 𝓝 z, y ∈ (chartAt (EuclideanHalfSpace 2) z).source ∧ y ∈ (e z).source :=
      inter_mem ((chartAt (EuclideanHalfSpace 2) z).open_source.mem_nhds
        (mem_chart_source _ z)) ((e z).open_source.mem_nhds (hze z))
    refine h1.and ?_
    exact (continuousAt_const.mul (continuousAt_coordDet (hc z) (h𝒜 (he𝒜 z))
      (mem_chart_source _ z) (hze z))).eventually_const_lt (hσz z)
  choose W hW hWo hzW using fun z => eventually_nhds_iff.1 (hev z)
  refine ⟨σ, W, fun z => ⟨hσ1 z, hWo z, hzW z, fun y hy => (hW z y hy).1.1, ?_⟩⟩
  rintro z' y ⟨hy, hy'⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := hW z y hy
  obtain ⟨⟨b1, b2⟩, b3⟩ := hW z' y hy'
  have hk := hpos (e z) (he𝒜 z) (e z') (he𝒜 z') y ⟨a2, b2⟩
  have hm := hinv z' y b1 b2
  rw [coordDet_mul (hc z) (h𝒜 (he𝒜 z)) (hc z') a1 a2 b1,
    coordDet_mul (h𝒜 (he𝒜 z)) (h𝒜 (he𝒜 z')) (hc z') a2 b2 b1]
  set a := coordDet (chartAt (EuclideanHalfSpace 2) z) (e z) y
  set b := coordDet (chartAt (EuclideanHalfSpace 2) z') (e z') y
  set k := coordDet (e z) (e z') y
  set m := coordDet (e z') (chartAt (EuclideanHalfSpace 2) z') y
  have hm0 : m ≠ 0 := left_ne_zero_of_mul (hm ▸ one_ne_zero)
  have : σ z * σ z' * (m * k * a) = (σ z * a) * (σ z' * b) * m ^ 2 * k := by
    calc _ = σ z * a * (σ z' * (m * 1)) * k := by ring
      _ = σ z * a * (σ z' * (m * (m * b))) * k := by rw [hm]
      _ = _ := by ring
  rw [this]
  positivity

/-- At interior points the coordinate change has an ordinary derivative. -/
theorem hasFDerivAt_coordChange [IsManifold (𝓡∂ 2) 1 M] (z z' : M) {x : Pl}
    (hx : x ∈ interior (extChartAt (𝓡∂ 2) z).target)
    (hx' : (extChartAt (𝓡∂ 2) z).symm x ∈ (chartAt (EuclideanHalfSpace 2) z').source) :
    ∃ L : Pl →L[ℝ] Pl, HasFDerivAt
      (fun v => extChartAt (𝓡∂ 2) z' ((extChartAt (𝓡∂ 2) z).symm v)) L x ∧
      L.det = coordDet (chartAt (EuclideanHalfSpace 2) z) (chartAt (EuclideanHalfSpace 2) z')
        ((extChartAt (𝓡∂ 2) z).symm x) := by
  have hxt := interior_subset hx
  have hsrc : (extChartAt (𝓡∂ 2) z).symm x ∈ (chartAt (EuclideanHalfSpace 2) z).source := by
    rw [← extChartAt_source (𝓡∂ 2)]
    exact (extChartAt (𝓡∂ 2) z).map_target hxt
  have hd := differentiableWithinAt_coordChange (IsManifold.chart_mem_maximalAtlas z)
    (IsManifold.chart_mem_maximalAtlas z') hsrc hx'
  have hφ : (chartAt (EuclideanHalfSpace 2) z).extend (𝓡∂ 2) ((extChartAt (𝓡∂ 2) z).symm x) = x :=
    (extChartAt (𝓡∂ 2) z).right_inv hxt
  have hr : range (𝓡∂ 2) ∈ 𝓝 x := mem_of_superset (isOpen_interior.mem_nhds hx)
    (interior_subset.trans (extChartAt_target_subset_range z))
  unfold coordDet
  rw [hφ] at hd ⊢
  exact ⟨_, hd.hasFDerivWithinAt.hasFDerivAt hr, rfl⟩

end SurfaceOrientation
