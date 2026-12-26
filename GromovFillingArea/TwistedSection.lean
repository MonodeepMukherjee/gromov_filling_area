/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.TwistedStokes
public import Mathlib.Algebra.Polynomial.Roots

/-!
# A generic twisted function

On a compact surface with a `StokesCover` we construct twisted functions `sect D i a`,
depending on a real parameter `a`. For `0 < a` they are positive multiples of the boundary
orientation on the boundary (`sign_mul_sect`). At each point only finitely many `a` give the
value `0`, so by Fubini the zero set has measure zero in a given chart for almost every `a`
(`ae_null_zeros`).

If the zero set has measure zero and `G` is Lipschitz, then for almost every value `c` almost every
line parallel to a coordinate axis of the chart misses the points of the zero set with `G = c`
(`ae_lines`). This replaces Sard's theorem.
-/

@[expose] public section

namespace TwistedSection

open Set Filter Topology MeasureTheory TorusForm TorusCalib TorusAnchors BoundaryEdge ChartStokes
  RiemannArea RiemannGrad SurfaceOrientation ChartChange GluingTools GlobalStokes TwistedStokes
  Bundle Manifold
open scoped NNReal ENNReal

variable {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  {ι : Circle2Pi → M} (D : StokesCover ι) (i : M → ℕ)

/-- The twisted function with parameter `a`. -/
noncomputable def sect (a : ℝ) (z y : M) : ℝ :=
  ∑ k ∈ D.t, D.s k * D.ρ k y * sg k z y * a ^ i k

omit [CompactSpace M] in
theorem sign_ne_zero (k : M) : D.s k ≠ 0 := by
  rcases D.sign k with h | h <;> rw [h] <;> norm_num

omit [CompactSpace M] in
theorem sign_mul_self (k : M) : D.s k * D.s k = 1 := by
  rcases D.sign k with h | h <;> rw [h] <;> norm_num

variable {i}

omit [CompactSpace M] in
/-- At each point only finitely many parameters give the value `0`. -/
theorem finite_zeros (hi : InjOn i D.t) (z y : M) : {a | sect D i a z y = 0}.Finite := by
  set p : Polynomial ℝ :=
    ∑ k ∈ D.t, Polynomial.monomial (i k) (D.s k * D.ρ k y * sg k z y) with hp
  have hpe : ∀ a, p.eval a = sect D i a z y := fun a => by
    simp [hp, sect, Polynomial.eval_finsetSum]
  have hp0 : p ≠ 0 := by
    obtain ⟨k, hk, hk0⟩ : ∃ k ∈ D.t, D.ρ k y ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := D.sum_eq y
      rw [Finset.sum_eq_zero h] at h1
      exact zero_ne_one h1
    intro h0
    have h1 := congrArg (fun q : Polynomial ℝ => q.coeff (i k)) h0
    simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
      Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single_of_mem k hk fun m hm hmk => ite_eq_right fun h =>
      hmk (hi hm hk h), ite_eq_left rfl] at h1
    refine mul_ne_zero (mul_ne_zero (sign_ne_zero D k) hk0) ?_ h1
    exact left_ne_zero_of_mul (sg_mul_self k z y ▸ one_ne_zero)
  refine (p.roots.toFinset.finite_toSet).subset fun a ha => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_roots hp0).2 ((hpe a).trans ha)

variable [IsManifold (𝓡∂ 2) 1 M]

/-- One summand is Lipschitz near every point of the chart. -/
theorem near_term (z : M) {y : M} (hy : y ∈ (extChartAt (𝓡∂ 2) z).source) (k : M) :
    LipNear (fun w => D.s k * D.ρ k w * sg k z w) y := by
  by_cases h : y ∈ D.V k
  · refine ⟨fun w => D.s k * D.ρ k w * sg k z y,
      ((lip_const _).mul (D.lip k)).mul (lip_const _), ?_⟩
    filter_upwards [sg_eventually (D.sub k h) hy] with w hw
    rw [hw]
  · refine ⟨_, lip_const 0, ?_⟩
    filter_upwards [D.eventually_zero h] with w hw
    rw [hw]
    ring

/-- `sect` is a twisted function. -/
theorem twisted_sect (a : ℝ) : Twisted (sect D i a) where
  change z z' y hz hz' := by
    unfold sect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : D.ρ k y = 0
    · rw [h]
      ring
    · rw [sg_trans (D.sub k (D.mem_V h)) hz hz']
      ring
  near z y hy := by
    choose h hL he using near_term D z hy
    refine ⟨fun w => ∑ k ∈ D.t, h k w * a ^ i k,
      lip_sum _ fun k _ => (hL k).mul (lip_const _), ?_⟩
    filter_upwards [(Finset.eventually_all D.t).2 fun k _ => he k] with w hw
    exact Finset.sum_congr rfl fun k hk => by rw [← hw k hk]

/-- On the boundary `sect` is a positive multiple of the boundary orientation. -/
theorem sign_mul_sect (hι : Isometry ι) {a : ℝ} (ha : 0 < a) (z : M) {u : ℝ}
    (hz : bpt ι u ∈ D.V z) : 0 < D.s z * sect D i a z (bpt ι u) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have h1 : D.s z * sect D i a z (bpt ι u) = ∑ k ∈ D.t, D.ρ k (bpt ι u) * a ^ i k := by
    unfold sect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : D.ρ k (bpt ι u) = 0
    · rw [h]
      ring
    · have h2 := D.sign_boundary hι (D.mem_V h) hz
      have h3 := sign_mul_self D z
      linear_combination (D.s z * D.ρ k (bpt ι u) * a ^ i k) * h2 +
        (D.ρ k (bpt ι u) * a ^ i k) * h3
  rw [h1]
  have h0 : ∀ k, 0 ≤ D.ρ k (bpt ι u) * a ^ i k := fun k =>
    mul_nonneg (D.nonneg k _) (pow_nonneg ha.le _)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => h0 k) fun h => ?_
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 k).1 h.symm
  have h5 := D.sum_eq (bpt ι u)
  rw [Finset.sum_eq_zero fun k hk =>
    (mul_eq_zero.1 (h4 k hk)).resolve_right (pow_pos ha _).ne'] at h5
  exact zero_ne_one h5

/-- **Generic zero sets are null.** -/
theorem ae_null_zeros (hi : InjOn i D.t) (z : M) : ∀ᵐ a : ℝ, ∀ᵐ x : Pl,
    ¬ (x ∈ dom z ∧ sect D i a z ((extChartAt (𝓡∂ 2) z).symm x) = 0) := by
  have hc : ∀ k, ContinuousOn (fun x => D.s k * D.ρ k ((extChartAt (𝓡∂ 2) z).symm x) *
      sg k z ((extChartAt (𝓡∂ 2) z).symm x)) (dom z) := by
    intro k x hx
    obtain ⟨h, hL, he⟩ := near_term D z ((extChartAt (𝓡∂ 2) z).map_target (interior_subset hx)) k
    exact ((hL.continuous.continuousAt.congr he.symm).comp
      (continuousAt_extChartAt_symm'' (interior_subset hx))).continuousWithinAt
  have hO : IsOpen ((univ : Set ℝ) ×ˢ dom z) := isOpen_univ.prod isOpen_interior
  have hs : ContinuousOn (fun q : ℝ × Pl => sect D i q.1 z ((extChartAt (𝓡∂ 2) z).symm q.2))
      (univ ×ˢ dom z) := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    exact ((hc k).comp (s := (univ : Set ℝ) ×ˢ dom z) continuousOn_snd fun q hq => hq.2).mul
      ((continuous_fst.pow (i k)).continuousOn)
  have hm : MeasurableSet {q : ℝ × Pl | ¬ (q.2 ∈ dom z ∧
      sect D i q.1 z ((extChartAt (𝓡∂ 2) z).symm q.2) = 0)} := by
    have h1 := (hs.isOpen_inter_preimage hO (isOpen_compl_singleton (x := (0 : ℝ))))
    have h2 := hO.measurableSet.compl.union h1.measurableSet
    convert h2 using 1
    ext q
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_prod, mem_univ, true_and,
      mem_inter_iff, mem_preimage, mem_singleton_iff]
    tauto
  refine (Measure.ae_ae_comm hm).2 (Eventually.of_forall fun x => ?_)
  filter_upwards [(finite_zeros D hi z ((extChartAt (𝓡∂ 2) z).symm x)).measure_zero volume
    |> measure_eq_zero_iff_ae_notMem.1] with a ha h
  exact ha h.2

omit [CompactSpace M] in
/-- **Generic values.** If `E` is a null set in the chart, then for almost every `c` almost
every coordinate line misses `E ∩ {G = c}`. -/
theorem ae_lines [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (z : M) {G : M → ℝ} (hG : Lip G) {E : Set Pl}
    (hEz : E ⊆ dom z) (hE : volume E = 0) (j : Fin 2) :
    ∀ᵐ c : ℝ, ∀ᵐ t : ℝ, ∀ x ∈ E, x j = t → G ((extChartAt (𝓡∂ 2) z).symm x) ≠ c := by
  obtain ⟨K, hK⟩ := hG
  set Φ : Pl → ℝ × ℝ := fun x => (G ((extChartAt (𝓡∂ 2) z).symm x), x j) with hΦ
  have hj : LipschitzWith 1 fun x : Pl => x j := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    exact PiLp.norm_apply_le (x - y) j
  have hloc : ∀ x ∈ E, ∃ B ∈ 𝓝 x, ∃ C : ℝ≥0, LipschitzOnWith C Φ (B ∩ E) := by
    intro x hx
    obtain ⟨ρ, hρ, C, -, hC⟩ := exists_lipschitzOnWith_symm z (interior_subset (hEz hx))
    refine ⟨_, Metric.ball_mem_nhds x hρ, max (K * C) 1, ?_⟩
    refine ((hK.comp_lipschitzOnWith hC).mono ?_).prodMk hj.lipschitzOnWith
    exact inter_subset_inter_right _
      (hEz.trans (interior_subset.trans (extChartAt_target_subset_range z)))
  choose! B hB C hC using hloc
  obtain ⟨T, hTE, hT, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := B) (s := E) fun x hx => mem_nhdsWithin_of_mem_nhds (hB x hx)
  have hnull : volume (Φ '' E) = 0 := by
    have h1 : Φ '' E ⊆ ⋃ x ∈ T, Φ '' (B x ∩ E) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
      exact mem_iUnion₂.2 ⟨x, hx, y, ⟨hyx, hy⟩, rfl⟩
    refine measure_mono_null h1 ((measure_biUnion_null_iff hT).2 fun x hx => ?_)
    rw [← hausdorffMeasure_prod_real]
    refine le_antisymm (((hC x (hTE hx)).hausdorffMeasure_image_le (d := 2)
      zero_le_two).trans_eq ?_) zero_le
    have h2 : μH[2] (B x ∩ E) = 0 := by
      rw [hausdorff_plane, measure_mono_null inter_subset_right hE, mul_zero]
    rw [h2, mul_zero]
  have h3 : ∀ᵐ q : ℝ × ℝ, q ∉ Φ '' E := measure_eq_zero_iff_ae_notMem.1 hnull
  rw [Measure.volume_eq_prod] at h3
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with c hc
  filter_upwards [hc] with t ht x hx hxt hxc
  exact ht ⟨x, hx, by rw [hΦ, ← hxc, ← hxt]⟩

end TwistedSection

end
