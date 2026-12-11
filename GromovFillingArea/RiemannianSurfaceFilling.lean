/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.NAnchorBound
public import GromovFillingArea.TopologicalSurfaceFilling
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Riemannian surface fillings are Lipschitz-parametrized

Let `M` be a compact `C¹` Riemannian surface with boundary: a manifold modelled on the closed
half-plane (`𝓡∂ 2`) whose distance is the Riemannian path-length distance
(`IsRiemannianManifold (𝓡∂ 2) M`). We show that `M` is the image of a compact subset of `ℝ²`
under a Lipschitz map. Hence every isometric filling on such an `M` is a
`LipschitzParamFilling` (`toLipschitzParamFilling`), and the `n`-anchor bound applies:

* `gromov_two_pi_sq_div_three`: `μH[2](M) ≥ 2π²/3` for every Riemannian isometric filling;
* `TopologicalSurfaceFilling.riemannian_two_pi_sq_div_three`: the same for surface fillings.

## Proof

* `lipschitzOnWith_extChartAt_symm`: around every point the inverse extended chart is
  Lipschitz on the convex set `ball ∩ range I`. This is Mathlib's segment argument
  (`eventually_riemannianEDist_le_edist_extChartAt`) run between two arbitrary points: pull
  the chart segment back to `M` and bound its length using the derivative bound.
* `LipParam S`: `S` is the Lipschitz image of a compact subset of `ℝ²`. It is closed under
  unions (`LipParam.union`): translate the second domain far away; on cross pairs the plane
  distance is `≥ 1` and the distance in `M` is `≤ diam M`.
* Compactness: finitely many chart half-balls cover `M`.
-/

open Set Metric Filter Manifold Bundle MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

@[expose] public section

noncomputable section

namespace RiemannianSurfaceFilling

/-! ### Gluing Lipschitz parametrizations -/

/-- The plane `ℝ²` (sup norm) used as parameter space by `LipschitzParamFilling`. -/
abbrev Plane : Type := Fin 2 → ℝ

/-- `S` is the image of a compact subset of the plane under a map Lipschitz on it. -/
def LipParam {M : Type*} [PseudoEMetricSpace M] (S : Set M) : Prop :=
  ∃ (D : Set Plane) (p : Plane → M) (K : ℝ≥0), IsCompact D ∧ LipschitzOnWith K p D ∧ p '' D = S

variable {M : Type*} [MetricSpace M] [CompactSpace M]

omit [CompactSpace M] in
theorem LipParam.empty [Nonempty M] : LipParam (∅ : Set M) :=
  ⟨∅, fun _ => Classical.arbitrary M, 0, isCompact_empty, fun _ h => h.elim, image_empty _⟩

theorem norm_const_plane {c : ℝ} (hc : 0 ≤ c) : ‖(fun _ => c : Plane)‖ = c := by
  rw [pi_norm_const c, Real.norm_of_nonneg hc]

/-- Points of `D₁` and of `D₂ + v` are at distance `≥ 1` when `‖v‖ = R₁ + R₂ + 1`. -/
theorem one_le_dist_translate {R₁ R₂ : ℝ} {z u v : Plane} (hz : ‖z‖ ≤ R₁) (hu : ‖u‖ ≤ R₂)
    (hv : ‖v‖ = R₁ + R₂ + 1) : 1 ≤ dist z (u + v) := by
  rw [dist_eq_norm]
  have h1 : ‖v‖ ≤ ‖z - (u + v)‖ + ‖z‖ + ‖u‖ := by
    have : v = -(z - (u + v)) + z - u := by abel
    calc ‖v‖ = ‖-(z - (u + v)) + z - u‖ := by rw [← this]
      _ ≤ ‖-(z - (u + v)) + z‖ + ‖u‖ := norm_sub_le _ _
      _ ≤ ‖-(z - (u + v))‖ + ‖z‖ + ‖u‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_neg]
  linarith

/-- **Gluing.** The union of two Lipschitz-parametrized sets is Lipschitz-parametrized. -/
theorem LipParam.union {S T : Set M} (hS : LipParam S) (hT : LipParam T) :
    LipParam (S ∪ T) := by
  classical
  obtain ⟨D₁, p₁, K₁, hD₁, hp₁, rfl⟩ := hS
  obtain ⟨D₂, p₂, K₂, hD₂, hp₂, rfl⟩ := hT
  obtain ⟨R₁, hR₁⟩ := hD₁.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hD₂.isBounded.subset_closedBall 0
  set A := max R₁ 0
  set B := max R₂ 0
  have hA : ∀ z ∈ D₁, ‖z‖ ≤ A := fun z hz =>
    (mem_closedBall_zero_iff.1 (hR₁ hz)).trans (le_max_left _ _)
  have hB : ∀ z ∈ D₂, ‖z‖ ≤ B := fun z hz =>
    (mem_closedBall_zero_iff.1 (hR₂ hz)).trans (le_max_left _ _)
  set v : Plane := fun _ => A + B + 1
  have hv : ‖v‖ = A + B + 1 := norm_const_plane (by positivity)
  have hsep : ∀ z ∈ D₁, ∀ u ∈ D₂, 1 ≤ dist z (u + v) := fun z hz u hu =>
    one_le_dist_translate (hA z hz) (hB u hu) hv
  have hnot : ∀ u ∈ D₂, u + v ∉ D₁ := fun u hu h => by
    have := hsep _ h u hu
    rw [dist_self] at this
    linarith
  set p : Plane → M := fun z => if z ∈ D₁ then p₁ z else p₂ (z - v)
  have hp1 : ∀ z ∈ D₁, p z = p₁ z := fun z hz => by simp [p, hz]
  have hp2 : ∀ u ∈ D₂, p (u + v) = p₂ u := fun u hu => by
    simp [p, hnot u hu]
  set d := diam (univ : Set M)
  have hd : ∀ a b : M, dist a b ≤ d := fun a b =>
    dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ a) (mem_univ b)
  refine ⟨D₁ ∪ (· + v) '' D₂, p, max (max K₁ K₂) d.toNNReal,
    hD₁.union (hD₂.image (continuous_id.add continuous_const)), ?_, ?_⟩
  · have hK1 : (K₁ : ℝ) ≤ (max (max K₁ K₂) d.toNNReal : ℝ≥0) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
    have hK2 : (K₂ : ℝ) ≤ (max (max K₁ K₂) d.toNNReal : ℝ≥0) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
    have hKd : d ≤ (max (max K₁ K₂) d.toNNReal : ℝ≥0) := by
      calc d ≤ d.toNNReal := Real.le_coe_toNNReal d
        _ ≤ _ := by exact_mod_cast le_max_right _ _
    have cross : ∀ z ∈ D₁, ∀ u ∈ D₂, dist (p z) (p (u + v)) ≤
        (max (max K₁ K₂) d.toNNReal : ℝ≥0) * dist z (u + v) := fun z hz u hu => by
      have h1 := hsep z hz u hu
      calc dist (p z) (p (u + v)) ≤ d := hd _ _
        _ ≤ (max (max K₁ K₂) d.toNNReal : ℝ≥0) * 1 := by rw [mul_one]; exact hKd
        _ ≤ _ := by gcongr
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
    rcases hz with hz | ⟨u, hu, rfl⟩ <;> rcases hw with hw | ⟨u', hu', rfl⟩
    · rw [hp1 z hz, hp1 w hw]
      exact (hp₁.dist_le_mul z hz w hw).trans (by gcongr)
    · exact cross z hz u' hu'
    · rw [dist_comm, dist_comm (u + v)]
      exact cross w hw u hu
    · rw [hp2 u hu, hp2 u' hu', dist_add_right]
      exact (hp₂.dist_le_mul u hu u' hu').trans (by gcongr)
  · rw [image_union, ← image_comp]
    congr 1
    · exact image_congr hp1
    · exact image_congr fun u hu => hp2 u hu

theorem lipParam_biUnion [Nonempty M] {ι : Type*} (S : ι → Set M) (hS : ∀ i, LipParam (S i))
    (t : Finset ι) : LipParam (⋃ i ∈ t, S i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using LipParam.empty
  | insert a s _ ih => rw [Finset.set_biUnion_insert]; exact (hS a).union ih

/-- **Local-to-global.** If every point has a Lipschitz-parametrized neighborhood, then the
compact space `M` is Lipschitz-parametrized. -/
theorem lipParam_univ_of_local [Nonempty M] (h : ∀ x : M, ∃ S ∈ 𝓝 x, LipParam S) :
    LipParam (univ : Set M) := by
  choose S hS hP using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover S fun x _ => hS x
  have := lipParam_biUnion S hP t
  rwa [show (⋃ i ∈ t, S i) = univ from eq_univ_of_univ_subset ht.2] at this

/-! ### Riemannian charts are locally Lipschitz -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [EMetricSpace N] [ChartedSpace H N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)] [IsManifold I 1 N]
  [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x)]
  [IsRiemannianManifold I N]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable (I) in
set_option backward.isDefEq.respectTransparency false in
/-- **Riemannian charts are Lipschitz.** Around every point, the inverse extended chart is
Lipschitz on a convex set `ball ∩ range I` contained in the chart target. -/
theorem lipschitzOnWith_extChartAt_symm (x : N) :
    ∃ r > 0, ∃ C : ℝ≥0, ball (extChartAt I x x) r ∩ range I ⊆ (extChartAt I x).target ∧
      LipschitzOnWith C (extChartAt I x).symm (ball (extChartAt I x x) r ∩ range I) := by
  rcases eventually_eNorm_mfderivWithin_symm_extChartAt_lt I x with ⟨C, -, hC⟩
  obtain ⟨r, r_pos, hr⟩ : ∃ r > 0,
      ball (extChartAt I x x) r ∩ range I ⊆ (extChartAt I x).target ∩
        {y | ‖mfderiv[range I] (extChartAt I x).symm y‖ₑ < C} :=
    mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin x) hC)
  refine ⟨r, r_pos, C, fun y hy => (hr hy).1, fun a ha b hb => ?_⟩
  rw [IsRiemannianManifold.out (I := I)]
  let η := ContinuousAffineMap.lineMap (R := ℝ) a b
  set γ := (extChartAt I x).symm ∘ η
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' ((extChartAt I x).target ∩
        {y | ‖mfderiv[range I] (extChartAt I x).symm y‖ₑ < C}) := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
     ← segment_eq_image_lineMap, η]
    exact Subset.trans (((convex_ball _ _).inter I.convex_range).segment_subset ha hb) hr
  simp only [preimage_inter, subset_inter_iff] at hη
  have η_smooth : CMDiff[Icc 0 1] 1 η := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have : riemannianEDist I ((extChartAt I x).symm a) ((extChartAt I x).symm b) ≤
      pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp η_smooth hη.1
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  apply this.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  have : mfderiv[Icc 0 1] γ t =
      (mfderiv[range I] (extChartAt I x).symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hη.1 ht)
    · exact η_smooth.mdifferentiableOn one_ne_zero t ht
    · exact hη.1.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have : mfderiv[Icc 0 1] γ t 1 =
      (mfderiv[range I] (extChartAt I x).symm (η t)) (mfderiv[Icc 0 1] η t 1) := congr($this 1)
  rw [this]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact (hη.2 ht).le
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

variable (I) in
include I in
/-- Every point of a Riemannian manifold modelled on a proper space `E ≃L ℝ²` has a
Lipschitz-parametrized neighborhood: the chart image of a closed half-ball. -/
theorem exists_lipParam_nhds [ProperSpace E] (L : E ≃L[ℝ] Plane) (x : N) :
    ∃ S ∈ 𝓝 x, LipParam S := by
  obtain ⟨r, r_pos, C, -, hC⟩ := lipschitzOnWith_extChartAt_symm I x
  set D := closedBall (extChartAt I x x) (r / 2) ∩ range I
  have hDsub : D ⊆ ball (extChartAt I x x) r ∩ range I :=
    inter_subset_inter_left _ (closedBall_subset_ball (half_lt_self r_pos))
  have hD : IsCompact D := (isCompact_closedBall _ _).inter_right I.isClosed_range
  refine ⟨(extChartAt I x).symm '' D, ?_, L '' D, (extChartAt I x).symm ∘ L.symm,
    C * ‖(L.symm : Plane →L[ℝ] E)‖₊, hD.image L.continuous, ?_, ?_⟩
  · have A : (extChartAt I x) ⁻¹' (ball (extChartAt I x x) (r / 2) ∩ range I) ∈ 𝓝 x := by
      apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (I := I) (x := x) (by simp)
      rw [inter_comm]
      exact inter_mem_nhdsWithin _ (ball_mem_nhds _ (half_pos r_pos))
    refine mem_of_superset (inter_mem A (extChartAt_source_mem_nhds (I := I) x)) ?_
    rintro y ⟨hy, hs⟩
    exact ⟨extChartAt I x y, ⟨ball_subset_closedBall hy.1, hy.2⟩, (extChartAt I x).left_inv hs⟩
  · refine (hC.mono hDsub).comp (L.symm : Plane →L[ℝ] E).lipschitzWith.lipschitzOnWith ?_
    rintro _ ⟨z, hz, rfl⟩
    simpa using hz
  · rw [image_image]
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]

end Chart

/-! ### The bridge -/

variable [MeasurableSpace M] [BorelSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] [IsManifold (𝓡∂ 2) 1 M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- A compact `C¹` Riemannian surface with boundary is a Lipschitz image of a compact subset
of `ℝ²`. -/
theorem lipParam_univ [Nonempty M] : LipParam (univ : Set M) :=
  lipParam_univ_of_local
    (exists_lipParam_nhds (𝓡∂ 2) (EuclideanSpace.equiv (Fin 2) ℝ))

/-- **The bridge.** An isometric filling of the circle by a compact Riemannian surface with
boundary is a `LipschitzParamFilling`. -/
def toLipschitzParamFilling (F : IsometricFilling M) : LipschitzParamFilling M :=
  haveI : Nonempty M := ⟨F.ι 0⟩
  let h := lipParam_univ (M := M)
  { F with
    param_dom := h.choose
    isCompact_param_dom := h.choose_spec.choose_spec.choose_spec.1
    param := h.choose_spec.choose
    lipschitz_param := ⟨_, h.choose_spec.choose_spec.choose_spec.2.1⟩
    param_surj := h.choose_spec.choose_spec.choose_spec.2.2 }

@[simp] theorem toLipschitzParamFilling_toIsometricFilling (F : IsometricFilling M) :
    (toLipschitzParamFilling F).toIsometricFilling = F := rfl

/-- **`2π²/3` for Riemannian fillings.** Every isometric filling of the circle of length `2π`
by a compact `C¹` Riemannian surface with boundary has `μH[2](M) ≥ 2π²/3`. -/
theorem gromov_two_pi_sq_div_three (F : IsometricFilling M) :
    ENNReal.ofReal (2 * Real.pi ^ 2 / 3) ≤ Measure.hausdorffMeasure 2 (univ : Set M) :=
  NAnchor.gromov_lipschitz_two_pi_sq_div_three (toLipschitzParamFilling F)

end RiemannianSurfaceFilling

namespace TopologicalSurfaceFilling

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] [IsManifold (𝓡∂ 2) 1 M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

/-- A Riemannian surface filling (no retraction hypothesis) as a `LipschitzParamFilling`. -/
def toLipschitzParamFilling (F : TopologicalSurfaceFilling M) : LipschitzParamFilling M :=
  RiemannianSurfaceFilling.toLipschitzParamFilling F.toIsometricFilling

/-- **`2π²/3` for Riemannian surface fillings.** -/
theorem riemannian_two_pi_sq_div_three (F : TopologicalSurfaceFilling M) :
    ENNReal.ofReal (2 * Real.pi ^ 2 / 3) ≤ Measure.hausdorffMeasure 2 (univ : Set M) :=
  RiemannianSurfaceFilling.gromov_two_pi_sq_div_three F.toIsometricFilling

end TopologicalSurfaceFilling
