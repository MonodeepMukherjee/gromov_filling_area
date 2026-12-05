/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IsodiametricPlane

/-!
# The lower area formula for conformal parametrizations

Let `M` be a metric space, `U ⊆ ℂ` open, and `Φ : U → M` continuous and injective. Suppose `Φ` is
**locally co-Lipschitz with conformal factor `λ`**: for every `z ∈ U` and `ε > 0`, points
`w₁, w₂` close enough to `z` satisfy `dist (Φ w₁) (Φ w₂) ≥ (1 - ε) λ(z) |w₁ - w₂|`, with `λ`
continuous and positive. Then

`(4/π) ∫_U λ² ≤ μH[2] (Φ '' U)`

in Mathlib's unnormalized Hausdorff measure. This is the lower half of the area formula for the
metric `λ² |dz|²`; it needs no differentiability of `Φ` and no upper Lipschitz bound.

## Proof

Fix a compact `K ⊆ U` and `ε ∈ (0, 1)`. Around each `z ∈ K` choose a ball on which
`λ ≤ λ(z) / (1 - ε)` and the co-Lipschitz bound holds; let `η` be a Lebesgue number of this cover
of `K`. Since `Φ` is continuous and injective on the compact `K`, there is `r > 0` such that
`dist (Φ w₁) (Φ w₂) ≤ r` forces `|w₁ - w₂| < η`. For `s ⊆ M` of diameter `≤ r`, the preimage
`P = K ∩ Φ⁻¹(closure s)` therefore lies in one of the balls, so `diam P ≤ diam s / ((1-ε) λ(z))`
and, by the planar isodiametric inequality,
`∫_P λ² ≤ (λ(z)/(1-ε))² (π/4) diam(P)² ≤ (π/4) (1-ε)⁻⁴ diam(s)²`.
`Measure.le_mkMetric` turns this into `(4/π)(1-ε)⁴ Φ_*(λ² dz|_K) ≤ μH[2]`. Let `ε → 0` and exhaust
`U` by compacts.

## Main results

* `ofReal_mul_ediam_le`: a co-Lipschitz map scales diameters down by at most its constant.
* `exists_dist_lt_of_dist_image_le`: uniform continuity of the inverse on a compact set.
* `compact_area_bound`: the bound on a compact subset, with the loss `(1 - ε)⁴`.
* `area_lower_bound`: `(4/π) ∫_U λ² ≤ μH[2] (Φ '' U)`.
-/

open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal

@[expose] public section

noncomputable section

namespace ConformalAreaFormula

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- If `a · dist y₁ y₂ ≤ dist (Φ y₁) (Φ y₂)` on `P` and `Φ` maps `P` into `T`, then
`a · diam P ≤ diam T`. -/
theorem ofReal_mul_ediam_le {X : Type*} [PseudoMetricSpace X] {P : Set ℂ} {T : Set X}
    {Φ : ℂ → X} {a : ℝ} (hP : ∀ y ∈ P, Φ y ∈ T)
    (hlip : ∀ y₁ ∈ P, ∀ y₂ ∈ P, a * dist y₁ y₂ ≤ dist (Φ y₁) (Φ y₂)) :
    ENNReal.ofReal a * Metric.ediam P ≤ Metric.ediam T := by
  rcases le_or_gt a 0 with ha | ha
  · rw [ENNReal.ofReal_of_nonpos ha, zero_mul]
    exact bot_le
  have h0 : ENNReal.ofReal a ≠ 0 := by simpa using ha
  have hd : Metric.ediam P ≤ Metric.ediam T / ENNReal.ofReal a := by
    refine Metric.ediam_le fun y₁ hy₁ y₂ hy₂ => ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), edist_dist,
      ← ENNReal.ofReal_mul dist_nonneg, mul_comm]
    calc ENNReal.ofReal (a * dist y₁ y₂) ≤ ENNReal.ofReal (dist (Φ y₁) (Φ y₂)) :=
          ENNReal.ofReal_le_ofReal (hlip y₁ hy₁ y₂ hy₂)
      _ = edist (Φ y₁) (Φ y₂) := (edist_dist _ _).symm
      _ ≤ Metric.ediam T := Metric.edist_le_ediam_of_mem (hP y₁ hy₁) (hP y₂ hy₂)
  calc ENNReal.ofReal a * Metric.ediam P
      ≤ ENNReal.ofReal a * (Metric.ediam T / ENNReal.ofReal a) := by gcongr
    _ = Metric.ediam T := ENNReal.mul_div_cancel h0 ENNReal.ofReal_ne_top

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Uniform continuity of the inverse.** A continuous map, injective on a compact set `K`,
admits `r > 0` such that images at distance `≤ r` come from points at distance `< η`. -/
theorem exists_dist_lt_of_dist_image_le {K : Set ℂ} (hK : IsCompact K) {Φ : ℂ → M}
    (hΦc : ContinuousOn Φ K) (hΦi : InjOn Φ K) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ w₁ ∈ K, ∀ w₂ ∈ K, dist (Φ w₁) (Φ w₂) ≤ r → dist w₁ w₂ < η := by
  set S : Set (ℂ × ℂ) := (K ×ˢ K) ∩ {q | η ≤ dist q.1 q.2} with hS_def
  have hSc : IsCompact S :=
    (hK.prod hK).inter_right (isClosed_le continuous_const continuous_dist)
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · refine ⟨1, one_pos, fun w₁ hw₁ w₂ hw₂ _ => ?_⟩
    by_contra h
    have hmem : (w₁, w₂) ∈ S := ⟨⟨hw₁, hw₂⟩, not_lt.1 h⟩
    rw [hS0] at hmem
    exact hmem
  have hg : ContinuousOn (fun q : ℂ × ℂ => dist (Φ q.1) (Φ q.2)) S := by
    have h1 : ContinuousOn (fun q : ℂ × ℂ => Φ q.1) S :=
      hΦc.comp continuousOn_fst fun q hq => hq.1.1
    have h2 : ContinuousOn (fun q : ℂ × ℂ => Φ q.2) S :=
      hΦc.comp continuousOn_snd fun q hq => hq.1.2
    exact continuous_dist.comp_continuousOn (h1.prodMk h2)
  obtain ⟨q₀, hq₀S, hmin⟩ := hSc.exists_isMinOn hSne hg
  have hpos : 0 < dist (Φ q₀.1) (Φ q₀.2) := by
    refine dist_pos.2 fun heq => ?_
    have h12 := hΦi hq₀S.1.1 hq₀S.1.2 heq
    have h2 : η ≤ dist q₀.1 q₀.2 := hq₀S.2
    rw [h12, dist_self] at h2
    linarith
  refine ⟨dist (Φ q₀.1) (Φ q₀.2) / 2, by positivity, fun w₁ hw₁ w₂ hw₂ hle => ?_⟩
  by_contra h
  have hmem : (w₁, w₂) ∈ S := ⟨⟨hw₁, hw₂⟩, not_lt.1 h⟩
  have h3 := isMinOn_iff.1 hmin _ hmem
  simp only at h3
  linarith

omit [MeasurableSpace M] [BorelSpace M] in
/-- Local data at a point: a ball inside `U` on which `λ ≤ λ(z) / (1 - ε)` and the co-Lipschitz
bound with constant `(1 - ε) λ(z)` hold. -/
theorem exists_local_ball {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → M} {lam : ℂ → ℝ}
    (hlc : ContinuousOn lam U) (hlp : ∀ z ∈ U, 0 < lam z)
    (hco : ∀ z ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      (1 - ε) * lam z * ‖w₁ - w₂‖ ≤ dist (Φ w₁) (Φ w₂))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {z : ℂ} (hz : z ∈ U) :
    ∃ δ > 0, ball z δ ⊆ U ∧ (∀ w ∈ ball z δ, lam w ≤ lam z / (1 - ε)) ∧
      ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ, (1 - ε) * lam z * ‖w₁ - w₂‖ ≤ dist (Φ w₁) (Φ w₂) := by
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 hU z hz
  have hlz := hlp z hz
  have hlt : lam z < lam z / (1 - ε) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hev : ∀ᶠ w in 𝓝 z, lam w < lam z / (1 - ε) :=
    (hlc.continuousAt (hU.mem_nhds hz)).eventually (eventually_lt_nhds hlt)
  obtain ⟨δ₂, hδ₂, hδ₂b⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨δ₃, hδ₃, hco₃⟩ := hco z hz ε hε0
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_, ?_, ?_⟩
  · exact (ball_subset_ball (min_le_left _ _)).trans hball
  · intro w hw
    exact (hδ₂b w (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw)).le
  · intro w₁ hw₁ w₂ hw₂
    have hsub : ball z (min δ₁ (min δ₂ δ₃)) ⊆ ball z δ₃ :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
    exact hco₃ w₁ (hsub hw₁) w₂ (hsub hw₂)

/-- The constant bookkeeping `(4/π)(1-ε)⁴ · (λ/(1-ε))² · (π/4) = ((1-ε) λ)²`. -/
theorem const_identity {ε l : ℝ} (hε1 : ε < 1) (hl : 0 ≤ l) :
    ENNReal.ofReal (4 / π * (1 - ε) ^ 4) *
        (ENNReal.ofReal ((l / (1 - ε)) ^ 2) * ENNReal.ofReal (π / 4)) =
      ENNReal.ofReal ((1 - ε) * l) ^ 2 := by
  have h1 : (1 - ε) ≠ 0 := by linarith
  have h0 : 0 ≤ (1 - ε) * l := mul_nonneg (by linarith) hl
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow h0]
  congr 1
  field_simp

/-- **The area bound on a compact set**, with loss `(1 - ε)⁴`. -/
theorem compact_area_bound {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → M} {lam : ℂ → ℝ}
    (hΦc : ContinuousOn Φ U) (hΦi : InjOn Φ U) (hlc : ContinuousOn lam U)
    (hlp : ∀ z ∈ U, 0 < lam z)
    (hco : ∀ z ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      (1 - ε) * lam z * ‖w₁ - w₂‖ ≤ dist (Φ w₁) (Φ w₂))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ENNReal.ofReal (4 / π * (1 - ε) ^ 4) * ∫⁻ z in K, ENNReal.ofReal (lam z ^ 2) ≤
      μH[2] (Φ '' K) := by
  choose! δ hδpos hδU hδlam hδco using fun z (hz : z ∈ U) =>
    exists_local_ball hU hlc hlp hco hε0 hε1 hz
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun z : K => ball (z : ℂ) (δ z)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hδpos x (hKU hx))⟩)
  have hΦK : ContinuousOn Φ K := hΦc.mono hKU
  obtain ⟨r, hr, hinv⟩ := exists_dist_lt_of_dist_image_le hK hΦK (hΦi.mono hKU) hη
  set f : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (lam z ^ 2) with hf_def
  set ν : Measure ℂ := (volume.withDensity f).restrict K with hν_def
  have hΦm : AEMeasurable Φ ν := hΦK.aemeasurable hK.measurableSet
  set c : ℝ≥0∞ := ENNReal.ofReal (4 / π * (1 - ε) ^ 4) with hc_def
  have hPc : ∀ T : Set M, IsClosed T → IsClosed (K ∩ Φ ⁻¹' T) := fun T hT =>
    hΦK.preimage_isClosed_of_isClosed hK.isClosed hT
  have hνT : ∀ T : Set M, IsClosed T → (ν.map Φ) T = ∫⁻ z in K ∩ Φ ⁻¹' T, f z := by
    intro T hT
    rw [Measure.map_apply_of_aemeasurable hΦm hT.measurableSet, hν_def,
      Measure.restrict_apply' hK.measurableSet, inter_comm,
      withDensity_apply _ (hPc T hT).measurableSet]
  have key : c • ν.map Φ ≤ μH[2] := by
    unfold MeasureTheory.Measure.hausdorffMeasure
    refine Measure.le_mkMetric _ _ (ENNReal.ofReal r) (ENNReal.ofReal_pos.2 hr) fun s hs => ?_
    rw [smul_apply, smul_eq_mul, ENNReal.rpow_two]
    have hmap : (ν.map Φ) s ≤ ∫⁻ z in K ∩ Φ ⁻¹' closure s, f z := by
      rw [← hνT _ isClosed_closure]
      exact measure_mono subset_closure
    refine (mul_le_mul_right hmap c).trans ?_
    set P := K ∩ Φ ⁻¹' closure s with hP_def
    rcases P.eq_empty_or_nonempty with hP0 | ⟨x, hxK, hxs⟩
    · rw [hP0, Measure.restrict_empty, lintegral_zero_measure, mul_zero]
      exact bot_le
    obtain ⟨z, hz⟩ := hleb x hxK
    have hzU : (z : ℂ) ∈ U := hKU z.2
    have hPball : P ⊆ ball (z : ℂ) (δ z) := by
      intro y hy
      refine hz ?_
      have hed : edist (Φ x) (Φ y) ≤ ENNReal.ofReal r := by
        calc edist (Φ x) (Φ y) ≤ Metric.ediam (closure s) :=
              Metric.edist_le_ediam_of_mem hxs hy.2
          _ = Metric.ediam s := Metric.ediam_closure s
          _ ≤ ENNReal.ofReal r := hs
      have hd : dist (Φ x) (Φ y) ≤ r := by
        rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at hed
      rw [mem_ball, dist_comm]
      exact hinv x hxK y hy.1 hd
    set l := lam z with hl_def
    have hl : 0 < l := hlp z hzU
    have hint : ∫⁻ w in P, f w ≤ ENNReal.ofReal ((l / (1 - ε)) ^ 2) * volume P := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono measurable_const fun w hw => ?_
      have hwU : w ∈ U := hδU z hzU (hPball hw)
      refine ENNReal.ofReal_le_ofReal ?_
      exact pow_le_pow_left₀ (hlp w hwU).le (hδlam z hzU w (hPball hw)) 2
    have hdiam : ENNReal.ofReal ((1 - ε) * l) * Metric.ediam P ≤ Metric.ediam s := by
      rw [← Metric.ediam_closure s]
      refine ofReal_mul_ediam_le (fun y hy => hy.2) fun y₁ hy₁ y₂ hy₂ => ?_
      rw [dist_eq_norm y₁ y₂]
      exact hδco z hzU y₁ (hPball hy₁) y₂ (hPball hy₂)
    have hvol := IsodiametricPlane.volume_le_pi_div_four_mul_ediam_sq P
    calc c * ∫⁻ w in P, f w
        ≤ c * (ENNReal.ofReal ((l / (1 - ε)) ^ 2) *
            (ENNReal.ofReal (π / 4) * Metric.ediam P ^ 2)) := by
          gcongr
          exact hint.trans (mul_le_mul_right hvol _)
      _ = (ENNReal.ofReal ((1 - ε) * l) * Metric.ediam P) ^ 2 := by
          rw [mul_pow, ← const_identity hε1 hl.le]
          ring
      _ ≤ Metric.ediam s ^ 2 := by gcongr
  have hKc : IsClosed (Φ '' K) := (hK.image_of_continuousOn hΦK).isClosed
  calc c * ∫⁻ z in K, f z = (c • ν.map Φ) (Φ '' K) := by
        rw [smul_apply, smul_eq_mul, hνT _ hKc, inter_eq_left.2 (subset_preimage_image Φ K)]
    _ ≤ μH[2] (Φ '' K) := Measure.le_iff'.1 key _

/-- The bound on a compact set, with the loss `(1 - ε)⁴` removed. -/
theorem compact_area_bound' {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → M} {lam : ℂ → ℝ}
    (hΦc : ContinuousOn Φ U) (hΦi : InjOn Φ U) (hlc : ContinuousOn lam U)
    (hlp : ∀ z ∈ U, 0 < lam z)
    (hco : ∀ z ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      (1 - ε) * lam z * ‖w₁ - w₂‖ ≤ dist (Φ w₁) (Φ w₂))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ENNReal.ofReal (4 / π) * ∫⁻ z in K, ENNReal.ofReal (lam z ^ 2) ≤ μH[2] (Φ '' K) := by
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
  have hat : a ≠ ⊤ := ha.ne_top
  set t := a.toReal with ht_def
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have ht1 : t < 1 := by
    have h := (ENNReal.toReal_lt_toReal hat ENNReal.one_ne_top).2 ha
    simpa using h
  set ε := (1 - t) / 4 with hε_def
  have hε0 : 0 < ε := by rw [hε_def]; linarith
  have hε1 : ε < 1 := by rw [hε_def]; linarith
  have hbern : t ≤ (1 - ε) ^ 4 := by
    have h : (1 - ε) ^ 4 = 1 - 4 * ε + ε ^ 2 * ((ε - 2) ^ 2 + 2) := by ring
    rw [h]
    have : 0 ≤ ε ^ 2 * ((ε - 2) ^ 2 + 2) := by positivity
    rw [hε_def] at this ⊢
    linarith
  set I := ∫⁻ z in K, ENNReal.ofReal (lam z ^ 2)
  calc a * (ENNReal.ofReal (4 / π) * I) = ENNReal.ofReal t * ENNReal.ofReal (4 / π) * I := by
        rw [ht_def, ENNReal.ofReal_toReal hat, mul_assoc]
    _ ≤ ENNReal.ofReal ((1 - ε) ^ 4) * ENNReal.ofReal (4 / π) * I := by
        gcongr
    _ = ENNReal.ofReal (4 / π * (1 - ε) ^ 4) * I := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm ((1 - ε) ^ 4)]
    _ ≤ μH[2] (Φ '' K) := compact_area_bound hU hΦc hΦi hlc hlp hco hK hKU hε0 hε1

/-- **Lower area formula.** For `Φ` continuous, injective and locally co-Lipschitz with
conformal factor `λ > 0` on the open set `U ⊆ ℂ`, `(4/π) ∫_U λ² ≤ μH[2] (Φ '' U)`. -/
theorem area_lower_bound {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → M} {lam : ℂ → ℝ}
    (hΦc : ContinuousOn Φ U) (hΦi : InjOn Φ U) (hlc : ContinuousOn lam U)
    (hlp : ∀ z ∈ U, 0 < lam z)
    (hco : ∀ z ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      (1 - ε) * lam z * ‖w₁ - w₂‖ ≤ dist (Φ w₁) (Φ w₂)) :
    ENNReal.ofReal (4 / π) * ∫⁻ z in U, ENNReal.ofReal (lam z ^ 2) ≤ μH[2] (Φ '' U) := by
  obtain ⟨F, hFc, hFU, hFun, hFmono⟩ := hU.exists_iUnion_isClosed
  set K : ℕ → Set ℂ := fun n => F n ∩ closedBall 0 n with hK_def
  have hKc : ∀ n, IsCompact (K n) := fun n => (isCompact_closedBall 0 (n : ℝ)).inter_left (hFc n)
  have hKU : ∀ n, K n ⊆ U := fun n => inter_subset_left.trans (hFU n)
  have hKmono : Monotone K := fun m n hmn =>
    inter_subset_inter (hFmono hmn) (closedBall_subset_closedBall (by exact_mod_cast hmn))
  have hKun : ⋃ n, K n = U := by
    refine subset_antisymm (iUnion_subset hKU) fun x hx => ?_
    rw [← hFun] at hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.2 ⟨max m n, hFmono (le_max_left _ _) hm, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact hn.trans (by exact_mod_cast le_max_right m n)
  rw [← hKun, setLIntegral_iUnion_of_directed _ hKmono.directed_le, ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  refine (compact_area_bound' hU hΦc hΦi hlc hlp hco (hKc n) (hKU n)).trans ?_
  exact measure_mono (image_mono (subset_iUnion K n))

end ConformalAreaFormula
