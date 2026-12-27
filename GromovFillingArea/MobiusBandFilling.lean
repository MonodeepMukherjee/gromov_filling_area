/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.MobiusBand
public import GromovFillingArea.CompactSurface

/-!
# The flat Möbius band is a non-orientable isometric filling

`Band` carries the flat metric of the strip `[0, π] × ℝ` and its Riemannian distance.

* `not_isOrientable`: the band is not orientable. Going once along the core circle reverses the
  sign of the charts.
* `isometry_rim`: the boundary circle `rim`, of length `2π`, is isometrically embedded. A shortcut
  has to cross the band, which costs at least the width `π`.
* `boundary_eq`: the manifold boundary is the image of `rim`.
* `no_retraction`, `filling`: so the band is an `IsometricFilling` of the circle.
-/

@[expose] public section

noncomputable section

namespace MobiusBand

open Set Filter Topology Manifold RiemannArea BoxStokes SurfaceOrientation Bundle MeasureTheory
open scoped ContDiff ENNReal

/-! ### The band is not orientable -/

theorem chart_mem (a : ℝ) : chart a ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 Band :=
  IsManifold.subset_maximalAtlas (mem_range_self a)

theorem glide_zero (v : Pl) : glide 0 v = v := by
  ext i
  fin_cases i <;> simp [glide, flip, toPl]

/-- The core line of the strip. -/
def core (x : ℝ) : Pl := toPl (Real.pi / 2, x)

theorem core_mem {a x : ℝ} (h : x ∈ Ioo (a - Real.pi / 2) (a + Real.pi / 2)) :
    core x ∈ piece a :=
  ⟨⟨by change 0 ≤ Real.pi / 2; positivity, half_lt_self Real.pi_pos⟩, h⟩

theorem core_mem_self (x : ℝ) : core x ∈ piece x :=
  core_mem ⟨sub_lt_self _ (by positivity), lt_add_of_pos_right _ (by positivity)⟩

theorem continuous_core : Continuous core := toPl.continuous.comp (by fun_prop)

theorem glide_core (x : ℝ) : glide 1 (core x) = core (x + Real.pi) := by
  ext i
  fin_cases i <;> simp [glide, flip, toPl, core]

theorem sign_locally_constant {𝒜 : Set (OpenPartialHomeomorph Band (EuclideanHalfSpace 2))}
    (h𝒜 : 𝒜 ⊆ IsManifold.maximalAtlas (𝓡∂ 2) 1 Band)
    (hpos : ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, ∀ x ∈ e.source ∩ e'.source, 0 < coordDet e e' x)
    {e : Band → OpenPartialHomeomorph Band (EuclideanHalfSpace 2)} (he : ∀ y, e y ∈ 𝒜)
    (hye : ∀ y, y ∈ (e y).source) (x₀ : ℝ) :
    ∀ᶠ x in 𝓝 x₀, 0 < coordDet (chart x) (e (proj (core x))) (proj (core x)) *
      coordDet (chart x₀) (e (proj (core x₀))) (proj (core x₀)) := by
  set p : ℝ → Band := fun x => proj (core x) with hp
  have hpc : Continuous p := continuous_proj.comp continuous_core
  have h0 := proj_mem_source (core_mem_self x₀)
  have hc : ContinuousAt (fun x => coordDet (chart x₀) (e (p x₀)) (p x)) x₀ :=
    ContinuousAt.comp (f := p)
      (continuousAt_coordDet (chart_mem x₀) (h𝒜 (he (p x₀))) h0 (hye (p x₀))) hpc.continuousAt
  have hne : coordDet (chart x₀) (e (p x₀)) (p x₀) ≠ 0 := fun h => by
    have h1 := coordDet_mul (chart_mem x₀) (h𝒜 (he (p x₀))) (chart_mem x₀) h0 (hye (p x₀)) h0
    rw [h, mul_zero, coordDet_self h0] at h1
    exact one_ne_zero h1
  have h2 := (hc.mul (continuousAt_const (y := coordDet (chart x₀) (e (p x₀)) (p x₀)))).eventually
    (lt_mem_nhds (mul_self_pos.2 hne))
  filter_upwards [h2, hpc.continuousAt.preimage_mem_nhds
    ((e (p x₀)).open_source.mem_nhds (hye (p x₀))),
    Ioo_mem_nhds (sub_lt_self x₀ Real.pi_div_two_pos) (lt_add_of_pos_right x₀ Real.pi_div_two_pos)]
    with x h3 h4 h5
  have h6 := proj_mem_source (core_mem h5)
  have h7 := proj_mem_source (core_mem_self x)
  have h8 : coordDet (chart x) (chart x₀) (p x) = 1 := by
    rw [hp, coordDet_chart (k := 0) (core_mem_self x) (by rw [glide_zero]; exact core_mem h5),
      zpow_zero]
  have h9 := coordDet_mul (chart_mem x) (chart_mem x₀) (h𝒜 (he (p x))) h7 h6 (hye (p x))
  have h10 := coordDet_mul (chart_mem x₀) (h𝒜 (he (p x₀))) (h𝒜 (he (p x))) h6 h4 (hye (p x))
  change 0 < coordDet (chart x) (e (p x)) (p x) * _
  rw [h9, h8, mul_one, h10, mul_assoc]
  exact mul_pos (hpos _ (he _) _ (he _) _ ⟨h4, hye _⟩) h3

/-- **The Möbius band is not orientable.** -/
theorem not_isOrientable : ¬ IsOrientable Band := by
  rintro ⟨𝒜, h𝒜, hcov, hpos⟩
  choose e he hye using hcov
  set σ : ℝ → ℝ := fun x => coordDet (chart x) (e (proj (core x))) (proj (core x)) with hσ
  have hloc : ∀ x₀, ∀ᶠ x in 𝓝 x₀, 0 < σ x * σ x₀ := sign_locally_constant h𝒜 hpos he hye
  have hself : ∀ x, 0 < σ x * σ x := fun x => (hloc x).self_of_nhds
  have hclopen : IsClopen {x | 0 < σ x * σ 0} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [hloc x] with y hy hy0
      refine hx ?_
      have h1 := mul_pos (mul_pos hy hy0) (hself y)
      change 0 < σ x * σ 0
      by_contra hc
      nlinarith [mul_nonneg (mul_self_nonneg (σ y)) (mul_self_nonneg (σ y)), not_lt.1 hc,
        mul_nonneg (mul_nonneg (mul_self_nonneg (σ y)) (mul_self_nonneg (σ y)))
          (sub_nonneg.2 (not_lt.1 hc))]
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [hloc x] with y hy
      have h1 := mul_pos hy hx
      change 0 < σ y * σ 0
      by_contra hc
      nlinarith [mul_nonneg (mul_self_nonneg (σ x)) (sub_nonneg.2 (not_lt.1 hc))]
  have hpi : Real.pi ∈ {x | 0 < σ x * σ 0} := by
    rw [hclopen.eq_univ ⟨0, hself 0⟩]
    exact mem_univ _
  have hg : glide 1 (core 0) = core Real.pi := by rw [glide_core, zero_add]
  have hp : proj (core Real.pi) = proj (core 0) := by
    rw [← hg, proj_glide 1 (piece_subset 0 (core_mem_self 0))]
  have h0 := proj_mem_source (core_mem_self 0)
  have h1 : proj (core 0) ∈ (chart Real.pi).source := by
    rw [← hp]
    exact proj_mem_source (core_mem_self Real.pi)
  have h2 : σ 0 = -σ Real.pi := by
    have h3 := coordDet_mul (chart_mem 0) (chart_mem Real.pi) (h𝒜 (he (proj (core 0)))) h0 h1
      (hye _)
    rw [coordDet_chart (k := 1) (core_mem_self 0) (by rw [hg]; exact core_mem_self _),
      zpow_one] at h3
    simp only [hσ, hp]
    rw [h3]
    ring
  have h4 : 0 < σ Real.pi * σ 0 := hpi
  rw [h2] at h4
  linarith [hself Real.pi]

/-! ### The boundary -/

theorem base_mem (y : Band) : y ∈ (chart (base y)).source := mem_chart_source _ y

theorem maps_period (t : ℝ) : proj (toPl (0, t + 2 * Real.pi)) = proj (toPl (0, t)) := by
  have h : toPl (0, t) ∈ strip := left_mem_Icc.2 Real.pi_pos.le
  rw [← proj_glide 2 h]
  congr 1
  ext i
  fin_cases i <;> simp [glide, flip, toPl]

/-- The boundary circle, the image of the line `s = 0`. -/
def rim : Circle2Pi → Band :=
  Function.Periodic.lift (f := fun t : ℝ => proj (toPl (0, t))) maps_period

theorem rim_coe (t : ℝ) : rim (t : Circle2Pi) = proj (toPl (0, t)) := rfl

theorem line_mem (t : ℝ) : toPl (0, t) ∈ strip := left_mem_Icc.2 Real.pi_pos.le

theorem isBoundaryPoint_iff (y : Band) :
    (𝓡∂ 2).IsBoundaryPoint y ↔ ∃ v ∈ piece (base y), proj v = y ∧ v 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (chart (base y)).extend (𝓡∂ 2) y 0 ↔ _
  constructor
  · intro h
    obtain ⟨v, hv, hy⟩ := exists_piece (base_mem y)
    refine ⟨v, hv, hy, ?_⟩
    rw [h, ← extend_proj hv, hy]
  · rintro ⟨v, hv, hy, h0⟩
    rw [← h0, ← extend_proj hv, hy]

/-- The boundary of the band is the circle `rim`. -/
theorem boundary_eq : (𝓡∂ 2).boundary Band = range rim := by
  ext y
  change (𝓡∂ 2).IsBoundaryPoint y ↔ _
  rw [isBoundaryPoint_iff]
  constructor
  · rintro ⟨v, -, rfl, h0⟩
    refine ⟨(v 1 : ℝ), ?_⟩
    rw [rim_coe, ← h0, toPl_eta]
  · rintro ⟨θ, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    obtain ⟨v, hv, hy⟩ := exists_piece (base_mem (rim (t : Circle2Pi)))
    refine ⟨v, hv, hy, ?_⟩
    obtain ⟨k, rfl⟩ := exists_glide (line_mem t) (piece_subset _ hv) hy
    rcases flip_or k 0 with h | h
    · exact h
    · have h1 : flip k 0 < Real.pi := hv.1.2
      rw [h] at h1
      linarith

/-! ### The flat metric -/

/-- The flat inner product, read in the preferred chart. -/
def flat (y : Band) : TangentSpace (𝓡∂ 2) y →L[ℝ] TangentSpace (𝓡∂ 2) y →L[ℝ] ℝ :=
  (innerSL ℝ : Pl →L[ℝ] Pl →L[ℝ] ℝ)

theorem extend_eq (y : Band) : extChartAt (𝓡∂ 2) y = (chart (base y)).extend (𝓡∂ 2) := rfl

/-- The coordinate changes of the tangent bundle are linear parts of glide reflections. -/
theorem exists_coordChange (y₀ y : Band) (hy : y ∈ (chart (base y₀)).source) :
    ∃ k : ℤ, (tangentBundleCore (𝓡∂ 2) Band).coordChange
      (achart (EuclideanHalfSpace 2) y₀) (achart (EuclideanHalfSpace 2) y) y = lin k := by
  obtain ⟨v, hv, rfl⟩ := exists_piece hy
  obtain ⟨k, hk⟩ := exists_change hv (base_mem (proj v))
  refine ⟨k, ?_⟩
  rw [tangentBundleCore_coordChange_achart, extend_eq, extend_eq, extend_proj hv]
  exact fderivWithin_change hv hk

theorem continuous_flat : Continuous fun y : Band =>
    TotalSpace.mk' (Pl →L[ℝ] Pl →L[ℝ] ℝ)
      (E := fun y : Band => TangentSpace (𝓡∂ 2) y →L[ℝ] TangentSpace (𝓡∂ 2) y →L[ℝ] ℝ)
      y (flat y) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  refine (continuousAt_const (y := (innerSL ℝ : Pl →L[ℝ] Pl →L[ℝ] ℝ))).congr ?_
  filter_upwards [(trivializationAt Pl (TangentSpace (𝓡∂ 2)) y₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt Pl (TangentSpace (𝓡∂ 2)) y₀)] with y hq
  have hy : y ∈ (chart (base y₀)).source := hq
  obtain ⟨k, hk⟩ := exists_coordChange y₀ y hy
  ext v w
  rw [inCoordinates_apply_eq₂ hq hq (mem_univ _)]
  simp only [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq,
    Bundle.Trivial.fiberBundle_trivializationAt']
  rw [← (trivializationAt Pl (TangentSpace (𝓡∂ 2)) y₀).symmL_apply (R := ℝ) hq v,
    ← (trivializationAt Pl (TangentSpace (𝓡∂ 2)) y₀).symmL_apply (R := ℝ) hq w,
    TangentBundle.symmL_trivializationAt_eq_core hy, hk]
  exact (inner_lin k v w).symm

/-- The flat metric as a continuous Riemannian metric in the sense of Mathlib. -/
def metric : ContinuousRiemannianMetric Pl (fun y : Band => TangentSpace (𝓡∂ 2) y) where
  inner := flat
  symm _ v w := real_inner_comm (F := Pl) w v
  pos _ v hv := real_inner_self_pos (F := Pl).2 hv
  isVonNBounded _ := by
    change Bornology.IsVonNBounded ℝ {v : Pl | inner ℝ v v < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ Pl 1).subset fun v hv => ?_
    have h : inner ℝ v v < (1 : ℝ) := hv
    rw [real_inner_self_eq_norm_sq] at h
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg v]
  continuous := continuous_flat

instance : RiemannianBundle (fun y : Band => TangentSpace (𝓡∂ 2) y) :=
  ⟨metric.toRiemannianMetric⟩

instance : IsContinuousRiemannianBundle Pl (fun y : Band => TangentSpace (𝓡∂ 2) y) :=
  ⟨flat, continuous_flat, fun _ _ _ => rfl⟩

theorem norm_def (y : Band) (v : TangentSpace (𝓡∂ 2) y) : ‖v‖ = @norm Pl _ v := by
  refine (@norm_eq_sqrt_real_inner _ _ _ v).trans ?_
  exact (@norm_eq_sqrt_real_inner Pl _ _ v).symm

/-! ### Lengths of curves -/

/-- The speed of a curve in the band is the speed of its reading in any chart. -/
theorem norm_mfderivWithin {a c d t : ℝ} {γ : ℝ → Band} (hcd : c < d) (ht : t ∈ Icc c d)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) 1 γ (Icc c d)) (ha : MapsTo γ (Icc c d) (chart a).source) :
    ‖mfderivWithin 𝓘(ℝ) (𝓡∂ 2) γ (Icc c d) t 1‖ =
      ‖derivWithin ((chart a).extend (𝓡∂ 2) ∘ γ) (Icc c d) t‖ := by
  set ψ : ℝ → Pl := (chart a).extend (𝓡∂ 2) ∘ γ with hψ
  have hrep : ∀ r ∈ Icc c d, ψ r ∈ piece a ∧ proj (ψ r) = γ r := fun r hr => by
    obtain ⟨v, hv, he⟩ := exists_piece (ha hr)
    have : ψ r = v := by rw [hψ, Function.comp_apply, ← he, extend_proj hv]
    rw [this]
    exact ⟨hv, he⟩
  have hd : DifferentiableOn ℝ ψ (Icc c d) :=
    (contMDiffOn_iff_contDiffOn.1 (((chart a).contMDiffOn_extend (chart_mem a)).comp hγ
      ha)).differentiableOn one_ne_zero
  obtain ⟨k, hk⟩ := exists_change (b := base (γ t)) (hrep t ht).1
    (by rw [(hrep t ht).2]; exact base_mem _)
  have h1 : ((chart (base (γ t))).extend (𝓡∂ 2) ∘ γ) =ᶠ[𝓝[Icc c d] t] glide k ∘ ψ := by
    have h2 : Tendsto ψ (𝓝[Icc c d] t) (𝓝[strip] (ψ t)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hd t ht).continuousWithinAt,
        eventually_mem_nhdsWithin.mono fun r hr => piece_subset a (hrep r hr).1⟩
    filter_upwards [h2.eventually (extend_eventuallyEq hk), self_mem_nhdsWithin] with r hr hr'
    rw [Function.comp_apply, ← (hrep r hr').2, hr, Function.comp_apply]
  have h3 : HasDerivWithinAt ((chart (base (γ t))).extend (𝓡∂ 2) ∘ γ)
      (lin k (derivWithin ψ (Icc c d) t)) (Icc c d) t :=
    ((hasFDerivAt_glide k (ψ t)).comp_hasDerivWithinAt t
      (hd t ht).hasDerivWithinAt).congr_of_eventuallyEq h1 (h1.self_of_nhdsWithin ht)
  have hu := uniqueDiffOn_Icc hcd t ht
  rw [norm_def, ((hγ t ht).mdifferentiableWithinAt one_ne_zero).mfderivWithin_abuse]
  rw [← norm_lin k, ← h3.derivWithin hu, ← fderivWithin_derivWithin]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, preimage_id, modelWithCornersSelf_coe, range_id, inter_univ, id_eq,
    Function.comp_id]
  rfl

/-- A curve in one chart is at least as long as the segment between its end points. -/
theorem enorm_le_pathELength {a c d : ℝ} {γ : ℝ → Band} (hcd : c ≤ d)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) 1 γ (Icc c d)) (ha : MapsTo γ (Icc c d) (chart a).source) :
    edist ((chart a).extend (𝓡∂ 2) (γ c)) ((chart a).extend (𝓡∂ 2) (γ d)) ≤
      pathELength (𝓡∂ 2) γ c d := by
  rcases hcd.eq_or_lt with rfl | hcd'
  · simp
  have h1 := ((chart a).contMDiffOn_extend (chart_mem a)).comp hγ ha
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Pl)) (M := Pl)]
  refine (riemannianEDist_le_pathELength h1 rfl rfl hcd).trans_eq ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, pathELength_eq_lintegral_mfderivWithin_Icc]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [← ofReal_norm, ← ofReal_norm, norm_mfderivWithin hcd' ht hγ ha,
    norm_tangentSpace_vectorSpace, mfderivWithin_eq_fderivWithin, ← fderivWithin_derivWithin]
  rfl

/-- A function that is `1`-Lipschitz on the strip is `1`-Lipschitz for the Riemannian distance. -/
theorem edist_le_riemannianEDist {f : Band → ℝ}
    (hf : ∀ v ∈ strip, ∀ w ∈ strip, edist (f (proj v)) (f (proj w)) ≤ edist v w) (x y : Band) :
    edist (f x) (f y) ≤ riemannianEDist (𝓡∂ 2) x y := by
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨γ, rfl, rfl, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  refine lt_of_le_of_lt ?_ hlen
  have hc : Continuous ((Icc (0 : ℝ) 1).domRestrict γ) :=
    continuousOn_iff_continuous_domRestrict.1 hγ.continuousOn
  obtain ⟨t, h0, hm, ⟨m, hm1⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc zero_le_one
    (c := fun a : ℝ => (Icc (0 : ℝ) 1).domRestrict γ ⁻¹' (chart a).source)
    (fun a => (chart a).open_source.preimage hc)
    fun s _ => mem_iUnion.2 ⟨base (γ s), base_mem _⟩
  have key : ∀ n, edist (f (γ 0)) (f (γ (t n))) ≤ pathELength (𝓡∂ 2) γ 0 (t n) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have hle : (t n : ℝ) ≤ t (n + 1) := hm n.le_succ
      rw [← pathELength_add (t n).2.1 hle]
      refine (edist_triangle _ (f (γ (t n))) _).trans (add_le_add ih ?_)
      obtain ⟨a, ha⟩ := ht n
      have hmaps : MapsTo γ (Icc (t n : ℝ) (t (n + 1))) (chart a).source := fun s hs =>
        ha (show (⟨s, (t n).2.1.trans hs.1, hs.2.trans (t (n + 1)).2.2⟩ : Icc (0 : ℝ) 1) ∈ _ from
          ⟨hs.1, hs.2⟩)
      refine le_trans ?_ (enorm_le_pathELength hle
        (hγ.mono (Icc_subset_Icc (t n).2.1 (t (n + 1)).2.2)) hmaps)
      obtain ⟨v, hv, hv'⟩ := exists_piece (hmaps (left_mem_Icc.2 hle))
      obtain ⟨w, hw, hw'⟩ := exists_piece (hmaps (right_mem_Icc.2 hle))
      rw [← hv', ← hw', extend_proj hv, extend_proj hw]
      exact hf v (piece_subset a hv) w (piece_subset a hw)
  have h1 := key m
  rwa [hm1 m le_rfl] at h1

/-- The quotient map does not increase distances. -/
theorem riemannianEDist_proj_le {v w : Pl} (hv : v ∈ strip) (hw : w ∈ strip) :
    riemannianEDist (𝓡∂ 2) (proj v) (proj w) ≤ edist v w := by
  set l : ℝ → Pl := fun t => v + t • (w - v) with hl
  have hls : ∀ t ∈ Icc (0 : ℝ) 1, l t ∈ strip := fun t ht => by
    have h : l t 0 = v 0 + t * (w 0 - v 0) := rfl
    change l t 0 ∈ Icc 0 Real.pi
    rw [h]
    constructor <;> nlinarith [hv.1, hv.2, hw.1, hw.2, ht.1, ht.2]
  have hlc : ContDiff ℝ 1 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hld : ∀ t, HasDerivAt l (w - v) t := fun t => by
    have h := ((hasDerivAt_id t).smul_const (w - v)).const_add v
    rw [one_smul] at h
    exact h
  have hread : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, ((chart (base (proj (l t)))).extend (𝓡∂ 2) ∘
      (proj ∘ l)) =ᶠ[𝓝[Icc 0 1] t] glide k ∘ l := fun t ht => by
    obtain ⟨u, hu, hu'⟩ := exists_piece (base_mem (proj (l t)))
    obtain ⟨k, rfl⟩ := exists_glide (hls t ht) (piece_subset _ hu) hu'
    exact ⟨k, (tendsto_nhdsWithin_iff.2 ⟨hlc.continuous.continuousWithinAt,
      eventually_mem_nhdsWithin.mono hls⟩).eventually (extend_eventuallyEq hu)⟩
  have hsm : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) 1 (proj ∘ l) (Icc 0 1) := fun t ht => by
    obtain ⟨k, hk⟩ := hread t ht
    refine contMDiffWithinAt_iff.2
      ⟨(continuous_proj.comp hlc.continuous).continuousWithinAt, ?_⟩
    have h : ContDiffWithinAt ℝ 1 ((chart (base (proj (l t)))).extend (𝓡∂ 2) ∘ (proj ∘ l))
        (Icc 0 1) t := (((contDiff_glide k).of_le le_top).comp
          hlc).contDiffWithinAt.congr_of_eventuallyEq hk (hk.self_of_nhdsWithin ht)
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      preimage_id, modelWithCornersSelf_coe, range_id, inter_univ, id_eq, Function.comp_id]
    exact h
  refine (riemannianEDist_le_pathELength hsm (by simp [hl]) (by simp [hl]) zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  have hsp : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (proj ∘ l) (Icc 0 1) t 1‖ₑ = edist v w := fun t ht => by
    obtain ⟨k, hk⟩ := hread t ht
    have h3 := ((hasFDerivAt_glide k (l t)).comp_hasDerivWithinAt t
      (hld t).hasDerivWithinAt).congr_of_eventuallyEq hk (hk.self_of_nhdsWithin ht)
    rw [← ofReal_norm, norm_def,
      ((hsm t ht).mdifferentiableWithinAt one_ne_zero).mfderivWithin_abuse, edist_comm,
      edist_dist, dist_eq_norm, ← norm_lin k,
      ← h3.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), ← fderivWithin_derivWithin]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, preimage_id, modelWithCornersSelf_coe, range_id, inter_univ, id_eq,
      Function.comp_id]
    rfl
  rw [setLIntegral_congr_fun measurableSet_Icc hsp]
  simp

theorem riemannianEDist_ne_top (x y : Band) : riemannianEDist (𝓡∂ 2) x y ≠ ⊤ := by
  obtain ⟨v, hv, -, rfl⟩ := exists_rep x
  obtain ⟨w, hw, -, rfl⟩ := exists_rep y
  exact ((riemannianEDist_proj_le hv hw).trans_lt (edist_lt_top v w)).ne

/-- The band with its Riemannian distance. -/
instance : MetricSpace Band :=
  letI := EMetricSpace.ofRiemannianMetric (𝓡∂ 2) Band
  EMetricSpace.toMetricSpace fun x y => riemannianEDist_ne_top x y

instance : IsRiemannianManifold (𝓡∂ 2) Band := ⟨fun _ _ => rfl⟩

instance : MeasurableSpace Band := borel Band
instance : BorelSpace Band := ⟨rfl⟩

theorem edist_eq (x y : Band) : edist x y = riemannianEDist (𝓡∂ 2) x y := rfl

theorem dist_proj_le {v w : Pl} (hv : v ∈ strip) (hw : w ∈ strip) :
    dist (proj v) (proj w) ≤ dist v w := by
  have h := riemannianEDist_proj_le hv hw
  rw [← edist_eq, edist_dist, edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 h

/-- The points of the strip over a point of the band. -/
def fibre (y : Band) : Set Pl := {v | v ∈ strip ∧ proj v = y}

theorem dist_glide (k : ℤ) (v w : Pl) : dist (glide k v) (glide k w) = dist v w := by
  rw [dist_eq_norm, glide_sub, norm_lin, dist_eq_norm]

theorem infDist_fibre_le (u : Pl) {v w : Pl} (hv : v ∈ strip) (hw : w ∈ strip) :
    Metric.infDist u (fibre (proj v)) ≤ Metric.infDist u (fibre (proj w)) + dist v w := by
  rw [← sub_le_iff_le_add]
  have hne : (fibre (proj w)).Nonempty := ⟨w, hw, rfl⟩
  refine (Metric.le_infDist hne).2 ?_
  rintro z ⟨hz, hz'⟩
  obtain ⟨k, rfl⟩ := exists_glide hw hz hz'
  have h1 : Metric.infDist u (fibre (proj v)) ≤ dist u (glide k v) :=
    Metric.infDist_le_dist_of_mem ⟨glide_mem hv, proj_glide k hv⟩
  have h2 := dist_triangle u (glide k w) (glide k v)
  rw [dist_glide, dist_comm w v] at h2
  linarith

/-- The distance in the band is at least the distance to the nearest lift. -/
theorem infDist_le_dist {u : Pl} (hu : u ∈ strip) (y : Band) :
    Metric.infDist u (fibre y) ≤ dist (proj u) y := by
  have h := edist_le_riemannianEDist (f := fun y => Metric.infDist u (fibre y))
    (fun v hv w hw => by
      rw [edist_dist, edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨?_, ?_⟩)
      · linarith [infDist_fibre_le u hv hw]
      · linarith [infDist_fibre_le u hw hv, dist_comm v w]) (proj u) y
  rw [← edist_eq, edist_dist, edist_dist] at h
  have h1 := (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 h
  have h2 : u ∈ fibre (proj u) := ⟨hu, rfl⟩
  rw [Metric.infDist_zero_of_mem h2, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg Metric.infDist_nonneg] at h1
  exact h1

/-! ### The boundary circle keeps its distances -/

theorem dist_line (s t : ℝ) : dist (toPl (0, s)) (toPl (0, t)) = |s - t| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change √(dist (0 : ℝ) 0 ^ 2 + dist s t ^ 2) = _
  rw [dist_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq dist_nonneg, Real.dist_eq]

theorem dist_circle_le (s t : ℝ) : dist (s : Circle2Pi) t ≤ |s - t| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

theorem dist_circle_le_pi (θ φ : Circle2Pi) : dist θ φ ≤ Real.pi := by
  have h := AddCircle.norm_le_half_period (2 * Real.pi) (x := θ - φ) Real.two_pi_pos.ne'
  rw [abs_of_pos Real.two_pi_pos] at h
  rw [dist_eq_norm]
  linarith

theorem dist_le_dist_glide (s t : ℝ) (k : ℤ) :
    dist (s : Circle2Pi) t ≤ dist (toPl (0, s)) (glide k (toPl (0, t))) := by
  rcases Int.even_or_odd' k with ⟨n, rfl | rfl⟩
  · have h : glide (2 * n) (toPl (0, t)) = toPl (0, t + n • (2 * Real.pi)) := by
      have h1 : flip (2 * n) 0 = 0 := by
        rw [flip, (even_two_mul n).neg_one_zpow]
        ring
      change toPl (flip (2 * n) 0, t + ((2 * n : ℤ) : ℝ) * Real.pi) = _
      rw [h1, zsmul_eq_mul]
      push_cast
      congr 2
      ring
    rw [h, dist_line]
    have h2 : ((t + n • (2 * Real.pi) : ℝ) : Circle2Pi) = t := by
      rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    rw [← h2]
    exact dist_circle_le _ _
  · refine (dist_circle_le_pi _ _).trans ?_
    have h1 : flip (2 * n + 1) 0 = Real.pi := by
      rw [flip, (odd_two_mul_add_one n).neg_one_zpow]
      ring
    have h2 := PiLp.dist_apply_le (toPl (0, s)) (glide (2 * n + 1) (toPl (0, t))) 0
    refine le_trans ?_ h2
    change _ ≤ dist (0 : ℝ) (flip (2 * n + 1) 0)
    rw [h1, Real.dist_eq, zero_sub, abs_neg, abs_of_pos Real.pi_pos]

/-- **The boundary circle of the Möbius band is isometrically embedded.** -/
theorem isometry_rim : Isometry rim := by
  refine Isometry.of_dist_eq fun θ φ => ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective φ
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hs'⟩ := circle2Pi_exists_rep_Ioc (θ - (t : Circle2Pi))
    have h1 : θ = ((t + s : ℝ) : Circle2Pi) := by rw [AddCircle.coe_add, hs']; abel
    have h2 : dist θ (t : Circle2Pi) = |s| := by
      rw [dist_eq_norm, ← hs', circle2Pi_norm_coe_of_abs_le s (abs_le.2 ⟨hs.1.le, hs.2⟩)]
    change dist (rim θ) (rim (t : Circle2Pi)) ≤ dist θ (t : Circle2Pi)
    rw [h2, h1, rim_coe, rim_coe]
    refine (dist_proj_le (line_mem _) (line_mem _)).trans_eq ?_
    rw [dist_line, add_sub_cancel_left]
  · obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    refine le_trans ?_ (infDist_le_dist (line_mem s) _)
    have hne : (fibre (rim (t : Circle2Pi))).Nonempty := ⟨_, line_mem t, rfl⟩
    refine (Metric.le_infDist hne).2 ?_
    rintro z ⟨hz, hz'⟩
    obtain ⟨k, rfl⟩ := exists_glide (line_mem t) hz hz'
    exact dist_le_dist_glide s t k

/-! ### The filling -/

/-- **The boundary of the Möbius band is not a retract.** -/
theorem no_retraction : ¬ ∃ r : Band → Circle2Pi, Continuous r ∧ ∀ θ, r (rim θ) = θ :=
  CompactSurface.no_retraction isometry_rim.rimBiLip boundary_eq

/-- **The flat Möbius band is an isometric filling of the circle of length `2π`.** -/
def filling : IsometricFilling Band := CompactSurface.isometricFilling isometry_rim boundary_eq

end MobiusBand

end

end
