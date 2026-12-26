/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RiemannArea
public import GromovFillingArea.RiemannGrad

/-!
# The area density integral equals the Hausdorff area

Let `M` be a `C¹` surface, possibly with boundary, with a continuous Riemannian metric and its
Riemannian distance. For the inverse extended chart `ψ` at `x₀` and a measurable set `S` in the
chart target,

  `∫_S √(det Gram) dx = (π / 4) μH[2] (ψ S)`   (`lintegral_areaDens_eq`).

`RiemannArea.lintegral_areaDens_le` is the inequality `≤`. For `≥`, near a point the map `ψ`
increases distances by at most `√(1 + ε)` compared with the normalized coordinates
(`exists_nhds_edist_symm_le`).

If `M` is cut into countably many measurable pieces, each inside one chart, then the density
integrals over the pieces add up to `(π / 4) μH[2] M`, whatever the pieces and charts are
(`tsum_lintegral_areaDens`). For compact `M` finitely many pieces are enough
(`exists_chart_partition`).
-/

@[expose] public section

namespace RiemannAreaIntegral

open RiemannArea RiemannChart RiemannNormal RiemannDist RiemannLength RiemannGrad
  RiemannSharp Bundle Manifold Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-- If `f` expands distances at most `K` times as much as `g`, then `μH[2]` of the images compare
with the factor `K²`. -/
theorem muH_image_le_of_edist_le {X Y Z : Type*} [EMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [EMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {f : X → Y} {g : X → Z}
    {K : ℝ≥0} {s : Set X} (h : ∀ a ∈ s, ∀ b ∈ s, edist (f a) (f b) ≤ K * edist (g a) (g b)) :
    μH[2] (f '' s) ≤ (K : ℝ≥0∞) ^ 2 * μH[2] (g '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · simp
  have : Nonempty X := ⟨a₀⟩
  have hinv : ∀ a ∈ s, f (Function.invFunOn g s (g a)) = f a := fun a ha => by
    have hm := Function.invFunOn_mem (f := g) (s := s) ⟨a, ha, rfl⟩
    have he := Function.invFunOn_eq (f := g) (s := s) ⟨a, ha, rfl⟩
    have h1 := h _ hm a ha
    rw [he, edist_self, mul_zero] at h1
    exact edist_le_zero.1 h1
  have hL : LipschitzOnWith K (fun z => f (Function.invFunOn g s z)) (g '' s) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [hinv a ha, hinv b hb]
    exact h a ha b hb
  have h2 := hL.hausdorffMeasure_image_le (d := 2) zero_le_two
  rw [image_image, image_congr hinv, ENNReal.rpow_two] at h2
  exact h2

section Area

variable {M : Type*} [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

omit [IsManifold (𝓡∂ 2) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] in
theorem symm_mem_source {x₀ : M} {x : Pl} (hx : x ∈ (extChartAt (𝓡∂ 2) x₀).target) :
    (extChartAt (𝓡∂ 2) x₀).symm x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
  rw [← extChartAt_source (𝓡∂ 2)]
  exact (extChartAt (𝓡∂ 2) x₀).map_target hx

/-- **Local upper bound for distances.** Near `x` the inverse chart expands the normalized
coordinates `B₀ y` by at most `√(1 + ε)`. -/
theorem exists_nhds_edist_symm_le (x₀ : M) {x : Pl} (hx : x ∈ (extChartAt (𝓡∂ 2) x₀).target)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ y ∈ Metric.ball x ρ ∩ range (𝓡∂ 2), ∀ z ∈ Metric.ball x ρ ∩ range (𝓡∂ 2),
      edist ((extChartAt (𝓡∂ 2) x₀).symm y) ((extChartAt (𝓡∂ 2) x₀).symm z) ≤
        (Real.toNNReal (Real.sqrt (1 + ε)) : ℝ≥0∞) *
          edist (Cm (Bmat x₀ ((extChartAt (𝓡∂ 2) x₀).symm x)) y)
            (Cm (Bmat x₀ ((extChartAt (𝓡∂ 2) x₀).symm x)) z) := by
  set ψ := (extChartAt (𝓡∂ 2) x₀).symm with hψ
  have hsrc : ψ x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := symm_mem_source hx
  have h1 : ∀ᶠ z in 𝓝[range (𝓡∂ 2)] x, ∀ u : Fin 2 → ℝ,
      (1 - ε) * RiemannSharp.sq u ≤ quadForm (transf (A0 x₀ (ψ x)) (gram x₀ (ψ z))) u ∧
      quadForm (transf (A0 x₀ (ψ x)) (gram x₀ (ψ z))) u ≤ (1 + ε) * RiemannSharp.sq u :=
    (continuousAt_extChartAt_symm'' hx).continuousWithinAt.tendsto.eventually
      (chart_normalized x₀ hsrc hε)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem (extChartAt_target_mem_nhdsWithin_of_mem hx) h1)
  refine ⟨ρ, hρ, fun y hy z hz => ?_⟩
  have hconv : Convex ℝ (Metric.ball x ρ ∩ range (𝓡∂ 2)) :=
    (convex_ball _ _).inter (𝓡∂ 2).convex_range
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, y + s • (z - y) ∈ Metric.ball x ρ ∩ range (𝓡∂ 2) :=
    fun s hs => hconv.add_smul_sub_mem hy hz hs
  have hn : ‖Cm (Bmat x₀ (ψ x)) (z - y)‖ ^ 2 =
      RiemannSharp.sq (lin (Bmat x₀ (ψ x)) fun i => (z - y) i) := by
    rw [norm_Cm, Real.sq_sqrt (by unfold RiemannSharp.sq; positivity)]
  rw [IsRiemannianManifold.out (I := 𝓡∂ 2)]
  have h := riemannianEDist_symm_le x₀ (fun s hs => (hball (hmem s hs)).1)
    (R := Real.sqrt (1 + ε) * ‖Cm (Bmat x₀ (ψ x)) (z - y)‖) (by positivity) fun s hs => by
      have h2 := ((hball (hmem s hs)).2 (lin (Bmat x₀ (ψ x)) fun i => (z - y) i)).2
      rw [quadForm_transf, lin_A0_Bmat x₀ hsrc] at h2
      rw [mul_pow, Real.sq_sqrt (by linarith), hn]
      exact h2
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm, map_sub, ← eDist_eq_eNorm_sub,
    edist_comm]
  rfl

variable [MeasurableSpace M] [BorelSpace M]

theorem pi_div_four_mul : ENNReal.ofReal (Real.pi / 4) * ENNReal.ofReal (4 / Real.pi) = 1 := by
  rw [← ENNReal.ofReal_mul (by positivity), show Real.pi / 4 * (4 / Real.pi) = 1 by field_simp,
    ENNReal.ofReal_one]

/-- **Local upper bound for areas,** with the density inside the integral. -/
theorem exists_nhds_muH_le (x₀ : M) {x : Pl} (hx : x ∈ (extChartAt (𝓡∂ 2) x₀).target)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ O : Set Pl, IsOpen O ∧ x ∈ O ∧ ∀ T ⊆ (extChartAt (𝓡∂ 2) x₀).target ∩ O, MeasurableSet T →
      ENNReal.ofReal (1 - ε) *
        (ENNReal.ofReal (Real.pi / 4) * μH[2] ((extChartAt (𝓡∂ 2) x₀).symm '' T)) ≤
      ENNReal.ofReal (1 + ε) *
        ∫⁻ x in T, ENNReal.ofReal (areaDens x₀ ((extChartAt (𝓡∂ 2) x₀).symm x)) := by
  set ψ := (extChartAt (𝓡∂ 2) x₀).symm with hψ
  have hsrc : ψ x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := symm_mem_source hx
  have hpos := areaDens_pos x₀ hsrc
  obtain ⟨ρ, hρ, hdist⟩ := exists_nhds_edist_symm_le x₀ hx hε0
  have hev : ∀ᶠ z in 𝓝[range (𝓡∂ 2)] x, (1 - ε) * areaDens x₀ (ψ x) < areaDens x₀ (ψ z) :=
    ((continuousAt_areaDens x₀ hsrc).comp_continuousWithinAt
      (continuousAt_extChartAt_symm'' hx).continuousWithinAt).eventually_const_lt
        (by change _ < areaDens x₀ (ψ x); nlinarith)
  obtain ⟨O, hO, hxO, hOs⟩ := mem_nhdsWithin.1 hev
  refine ⟨O ∩ Metric.ball x ρ, hO.inter Metric.isOpen_ball, ⟨hxO, Metric.mem_ball_self hρ⟩,
    fun T hT hTm => ?_⟩
  have hTr : T ⊆ range (𝓡∂ 2) := fun z hz => extChartAt_target_subset_range x₀ (hT hz).1
  have h1 := muH_image_le_of_edist_le (f := ψ) (g := Cm (Bmat x₀ (ψ x))) (s := T)
    fun a ha b hb => hdist a ⟨(hT ha).2.2, hTr ha⟩ b ⟨(hT hb).2.2, hTr hb⟩
  have hK : ((Real.toNNReal (Real.sqrt (1 + ε)) : ℝ≥0) : ℝ≥0∞) ^ 2 = ENNReal.ofReal (1 + ε) := by
    change ENNReal.ofReal (Real.sqrt (1 + ε)) ^ 2 = _
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  rw [hK, hausdorff_plane, Measure.addHaar_image_continuousLinearMap, det_Cm_Bmat x₀ hsrc,
    abs_of_pos hpos] at h1
  have h2 : ENNReal.ofReal ((1 - ε) * areaDens x₀ (ψ x)) * volume T ≤
      ∫⁻ z in T, ENNReal.ofReal (areaDens x₀ (ψ z)) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hTm fun z hz =>
      ENNReal.ofReal_le_ofReal (hOs ⟨(hT hz).2.1, hTr hz⟩).le
  rw [ENNReal.ofReal_mul (by linarith)] at h2
  set P := ENNReal.ofReal (Real.pi / 4)
  set Q := ENNReal.ofReal (4 / Real.pi)
  set D := ENNReal.ofReal (areaDens x₀ (ψ x))
  calc _ ≤ ENNReal.ofReal (1 - ε) * (P * (ENNReal.ofReal (1 + ε) * (Q * (D * volume T)))) := by
        gcongr
    _ = P * Q * (ENNReal.ofReal (1 + ε) * (ENNReal.ofReal (1 - ε) * D * volume T)) := by ring
    _ ≤ _ := by
        rw [pi_div_four_mul, one_mul]
        gcongr

omit [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] in
/-- A local comparison of the two areas, up to constants, holds on the whole chart. -/
theorem muH_le_of_local (x₀ : M) {S : Set Pl} (hS : MeasurableSet S)
    (hST : S ⊆ (extChartAt (𝓡∂ 2) x₀).target) {a b : ℝ≥0∞}
    (hloc : ∀ x ∈ S, ∃ O : Set Pl, IsOpen O ∧ x ∈ O ∧
      ∀ T ⊆ (extChartAt (𝓡∂ 2) x₀).target ∩ O, MeasurableSet T →
        a * (ENNReal.ofReal (Real.pi / 4) * μH[2] ((extChartAt (𝓡∂ 2) x₀).symm '' T)) ≤
          b * ∫⁻ x in T, ENNReal.ofReal (areaDens x₀ ((extChartAt (𝓡∂ 2) x₀).symm x))) :
    a * (ENNReal.ofReal (Real.pi / 4) * μH[2] ((extChartAt (𝓡∂ 2) x₀).symm '' S)) ≤
      b * ∫⁻ x in S, ENNReal.ofReal (areaDens x₀ ((extChartAt (𝓡∂ 2) x₀).symm x)) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set ψ := (extChartAt (𝓡∂ 2) x₀).symm with hψ
  choose! O hOo hxO hOb using hloc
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
  have hTS : ∀ n, T n ⊆ (extChartAt (𝓡∂ 2) x₀).target := fun n => inter_subset_left.trans hST
  have hinj : InjOn ψ (extChartAt (𝓡∂ 2) x₀).target := (extChartAt (𝓡∂ 2) x₀).symm.injOn
  have himd : Pairwise (Function.onFun Disjoint fun n => ψ '' T n) := fun i j hij =>
    disjoint_image_image fun x hx y hy h =>
      (hTd hij).ne_of_mem hx hy (hinj (hTS i hx) (hTS j hy) h)
  have hL : ∫⁻ x in S, ENNReal.ofReal (areaDens x₀ (ψ x)) =
      ∑' n, ∫⁻ x in T n, ENNReal.ofReal (areaDens x₀ (ψ x)) := by
    conv_lhs => rw [← hTU]
    exact lintegral_iUnion hTm hTd _
  have hR : μH[2] (ψ '' S) = ∑' n, μH[2] (ψ '' T n) := by
    conv_lhs => rw [← hTU, image_iUnion]
    exact measure_iUnion himd fun n => measurableSet_symm_image x₀ (hTm n) (hTS n)
  rw [hL, hR, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => hOb (f n) (hfS n) (T n)
    (subset_inter (hTS n) (inter_subset_right.trans (disjointed_subset _ n))) (hTm n)

/-- **The area density integral.** For every measurable set in a chart, the integral of the
Riemannian density `√(det Gram)` is the Hausdorff area `(π / 4) μH[2]`. -/
theorem lintegral_areaDens_eq (x₀ : M) {S : Set Pl} (hS : MeasurableSet S)
    (hST : S ⊆ (extChartAt (𝓡∂ 2) x₀).target) :
    ∫⁻ x in S, ENNReal.ofReal (areaDens x₀ ((extChartAt (𝓡∂ 2) x₀).symm x)) =
      ENNReal.ofReal (Real.pi / 4) * μH[2] ((extChartAt (𝓡∂ 2) x₀).symm '' S) := by
  refine le_antisymm (lintegral_areaDens_le x₀ hS hST) ?_
  have hlim : ∀ {c : ℝ → ℝ} (_ : Continuous c) (_ : c 0 = 1) (A : ℝ≥0∞),
      Tendsto (fun ε => ENNReal.ofReal (c ε) * A) (𝓝[>] 0) (𝓝 A) := fun {c} hc h0 A => by
    have h1 := (ENNReal.continuous_ofReal.comp hc).tendsto 0
    simp only [Function.comp_apply, h0, ENNReal.ofReal_one] at h1
    simpa using ENNReal.Tendsto.mul_const (b := A) (h1.mono_left nhdsWithin_le_nhds)
      (Or.inl one_ne_zero)
  refine le_of_tendsto_of_tendsto (hlim (c := fun ε => 1 - ε) (by fun_prop) (by simp) _)
    (hlim (c := fun ε => 1 + ε) (by fun_prop) (by simp) _) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  exact muH_le_of_local x₀ hS hST fun x hx => exists_nhds_muH_le x₀ (hST hx) hε.1 hε.2

/-- The part of the chart at `z` that lies over `A`, boundary included. -/
noncomputable def reading (z : M) (A : Set M) : Set Pl :=
  (extChartAt (𝓡∂ 2) z).target ∩ (extChartAt (𝓡∂ 2) z).symm ⁻¹' A

omit [IsManifold (𝓡∂ 2) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] in
theorem measurableSet_reading (z : M) {A : Set M} (hA : MeasurableSet A) :
    MeasurableSet (reading z A) := by
  have ht : MeasurableSet (extChartAt (𝓡∂ 2) z).target := by
    rw [extChartAt_target]
    exact (((chartAt (EuclideanHalfSpace 2) z).open_target.preimage
      (𝓡∂ 2).continuous_symm).measurableSet).inter (𝓡∂ 2).isClosed_range.measurableSet
  have h := ht.subtype_image ((continuousOn_iff_continuous_domRestrict.1
    (continuousOn_extChartAt_symm (I := 𝓡∂ 2) z)).measurable hA)
  convert h using 1
  rw [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe]
  rfl

/-- The area density integral of a set `A ⊆ M` that lies in the chart at `z`. -/
theorem lintegral_reading (z : M) {A : Set M} (hA : MeasurableSet A)
    (hAz : A ⊆ (extChartAt (𝓡∂ 2) z).source) :
    ∫⁻ x in reading z A, ENNReal.ofReal (areaDens z ((extChartAt (𝓡∂ 2) z).symm x)) =
      ENNReal.ofReal (Real.pi / 4) * μH[2] A := by
  rw [lintegral_areaDens_eq z (measurableSet_reading z hA) inter_subset_left]
  congr 2
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · have h := (extChartAt (𝓡∂ 2) z).left_inv (hAz hy)
    exact ⟨_, ⟨(extChartAt (𝓡∂ 2) z).map_source (hAz hy), by rwa [mem_preimage, h]⟩, h⟩

/-- **The total area.** Cut `M` into countably many measurable pieces, each inside one chart. The
integrals of the area density add up to `(π / 4) μH[2] M`. So the sum does not depend on the
pieces or the charts. -/
theorem tsum_lintegral_areaDens {κ : Type*} [Countable κ] (z : κ → M) {A : κ → Set M}
    (hA : ∀ k, MeasurableSet (A k)) (hAz : ∀ k, A k ⊆ (extChartAt (𝓡∂ 2) (z k)).source)
    (hd : Pairwise (Function.onFun Disjoint A)) (hU : ⋃ k, A k = univ) :
    ∑' k, ∫⁻ x in reading (z k) (A k),
        ENNReal.ofReal (areaDens (z k) ((extChartAt (𝓡∂ 2) (z k)).symm x)) =
      ENNReal.ofReal (Real.pi / 4) * μH[2] (univ : Set M) := by
  rw [← hU, measure_iUnion hd hA, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun k => lintegral_reading (z k) (hA k) (hAz k)

omit [IsManifold (𝓡∂ 2) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] in
/-- A compact surface is cut into finitely many measurable pieces, each inside one chart. -/
theorem exists_chart_partition [CompactSpace M] :
    ∃ (n : ℕ) (z : Fin n → M) (A : Fin n → Set M), (∀ k, MeasurableSet (A k)) ∧
      (∀ k, A k ⊆ (extChartAt (𝓡∂ 2) (z k)).source) ∧
      Pairwise (Function.onFun Disjoint A) ∧ ⋃ k, A k = univ := by
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover
    (fun z : M => (extChartAt (𝓡∂ 2) z).source) fun z _ => extChartAt_source_mem_nhds z
  set z : Fin T.card → M := fun k => T.equivFin.symm k with hz
  set U : Fin T.card → Set M := fun k => (extChartAt (𝓡∂ 2) (z k)).source with hUdef
  have hUm : ∀ k, MeasurableSet (U k) := fun k => (isOpen_extChartAt_source (z k)).measurableSet
  refine ⟨T.card, z, fun k => U k \ ⋃ j : {j // j < k}, U j, fun k => ?_,
    fun k => sdiff_subset, fun i j hij => ?_, ?_⟩
  · exact (hUm k).diff (MeasurableSet.iUnion fun j => hUm j)
  · refine disjoint_left.2 fun y hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2 (mem_iUnion.2 ⟨⟨i, h⟩, hi.1⟩)
    · exact hi.2 (mem_iUnion.2 ⟨⟨j, h⟩, hj.1⟩)
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨w, hw, hy⟩ := mem_iUnion₂.1 (hT (mem_univ y))
    have hne : ∃ k, y ∈ U k := ⟨T.equivFin ⟨w, hw⟩, by simpa [hUdef, hz] using hy⟩
    obtain ⟨k, hk, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin T.card))
      {k | y ∈ U k} hne
    refine mem_iUnion.2 ⟨k, hk, fun h => ?_⟩
    obtain ⟨⟨j, hj⟩, hyj⟩ := mem_iUnion.1 h
    exact hmin j hyj hj

end Area

end RiemannAreaIntegral

end
