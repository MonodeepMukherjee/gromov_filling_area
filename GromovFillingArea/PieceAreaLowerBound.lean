/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.LinearApproxPieces

/-!
# Hausdorff lower bound from nearly linear pieces

This is step (d) of `plans/sixteen_pi_sq_27.md`. Write `projSum X = Σ_k λ(π_{k+1,k+2} X)`.

* `projSum_le_hausdorff`: on a nondegenerate piece `P` (`η < S(A)`), every `T ⊆ g P` has
  `projSum T ≤ (9/4 + 60η) · μH[2](T)`. Given a cover `T ⊆ ⋃ tₙ`, pull back to
  `Bₙ = P ∩ g⁻¹ tₙ`, bound each `projSum (g Bₙ)` by `(9/4 + 60η) diam(tₙ)²`
  (`sum_volume_le_nondeg`), and take the infimum in `hausdorffMeasure_apply`. No restriction
  on the diameters is needed, so the bound even holds for the Hausdorff content.
* `projSum_image_le_eta`: for Lipschitz `g` and compact `K`,
  `projSum (g K) ≤ 5η · λ(K) + (9/4 + 60η) · μH[2](g K)`.

  Images of different pieces may overlap, so `μH[2]` is not additive over them directly.
  `g` is injective on each nondegenerate piece, so its image is Borel (Lusin–Souslin,
  `MeasurableSet.image_of_continuousOn_injOn`). Disjointing these images (`disjointed`) makes
  `μH[2]` additive. Degenerate pieces contribute at most `5η · λ(piece)`, and the Rademacher
  null set contributes nothing.
-/

open MeasureTheory Set LinearImageProjection
open scoped NNReal ENNReal

@[expose] public section

noncomputable section

namespace NearlyLinear

/-- `Σ_k λ(π_{k+1,k+2} X)`. -/
def projSum (X : Set (Fin 3 → ℝ)) : ℝ≥0∞ :=
  ∑ k : Fin 3, volume (pairCLM (k + 1) (k + 2) '' X)

theorem projSum_empty : projSum ∅ = 0 := by
  simp [projSum]

theorem projSum_mono {X Y : Set (Fin 3 → ℝ)} (h : X ⊆ Y) : projSum X ≤ projSum Y :=
  Finset.sum_le_sum fun _ _ => measure_mono (image_mono h)

theorem projSum_union_le (X Y : Set (Fin 3 → ℝ)) :
    projSum (X ∪ Y) ≤ projSum X + projSum Y := by
  rw [projSum, projSum, projSum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [image_union]
  exact measure_union_le _ _

theorem projSum_iUnion_le (X : ℕ → Set (Fin 3 → ℝ)) :
    projSum (⋃ n, X n) ≤ ∑' n, projSum (X n) := by
  have h : ∀ k : Fin 3, volume (pairCLM (k + 1) (k + 2) '' ⋃ n, X n) ≤
      ∑' n, volume (pairCLM (k + 1) (k + 2) '' X n) := fun k => by
    rw [image_iUnion]
    exact measure_iUnion_le _
  calc projSum (⋃ n, X n)
      ≤ ∑ k : Fin 3, ∑' n, volume (pairCLM (k + 1) (k + 2) '' X n) :=
        Finset.sum_le_sum fun k _ => h k
    _ = ∑' n, projSum (X n) := by
        simp only [projSum, Fin.sum_univ_three]
        rw [ENNReal.tsum_add, ENNReal.tsum_add]

/-! ### One nondegenerate piece -/

variable {g : (Fin 2 → ℝ) → Fin 3 → ℝ} {A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
  {P : Set (Fin 2 → ℝ)} {δ : ℝ≥0} {η : ℝ}

theorem ofReal_const_ne_zero (hη0 : 0 < η) : ENNReal.ofReal (9 / 4 + 60 * η) ≠ 0 :=
  (ENNReal.ofReal_pos.2 (by linarith)).ne'

/-- One cover element: `projSum (g (P ∩ g⁻¹ E)) ≤ (9/4 + 60η) · diam(E)²`. -/
theorem projSum_image_le_ediam (hgood : GoodScale η A δ) (h : ApproximatesLinearOn g A P δ)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hS : η < minorSum A) (E : Set (Fin 3 → ℝ)) :
    projSum (g '' (P ∩ g ⁻¹' E)) ≤
      ENNReal.ofReal (9 / 4 + 60 * η) * ⨆ _ : E.Nonempty, Metric.ediam E ^ (2 : ℝ) := by
  rcases (P ∩ g ⁻¹' E).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · rw [he, image_empty, projSum_empty]
    exact zero_le
  have hE : E.Nonempty := ⟨g x0, hx0.2⟩
  rw [iSup_pos hE]
  rcases eq_or_ne (Metric.ediam E) ⊤ with htop | hne
  · rw [htop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (ofReal_const_ne_zero hη0)]
    exact le_top
  have hB : ∀ x ∈ P ∩ g ⁻¹' E, ∀ y ∈ P ∩ g ⁻¹' E,
      dist (g x) (g y) ≤ (Metric.ediam E).toReal := fun x hx y hy => by
    rw [dist_edist]
    exact ENNReal.toReal_mono hne (Metric.edist_le_ediam_of_mem hx.2 hy.2)
  refine (sum_volume_le_nondeg hgood (h.mono_set inter_subset_left) hη0 hη1 hS
    ENNReal.toReal_nonneg hB).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hne, ENNReal.rpow_two]

/-- **Cover argument.** On a nondegenerate piece, `projSum T ≤ (9/4 + 60η) μH[2](T)` for
every `T ⊆ g P`. -/
theorem projSum_le_hausdorff (hgood : GoodScale η A δ) (h : ApproximatesLinearOn g A P δ)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hS : η < minorSum A) {T : Set (Fin 3 → ℝ)}
    (hT : T ⊆ g '' P) :
    projSum T ≤ ENNReal.ofReal (9 / 4 + 60 * η) * Measure.hausdorffMeasure 2 T := by
  set c := ENNReal.ofReal (9 / 4 + 60 * η)
  have hc0 : c ≠ 0 := ofReal_const_ne_zero hη0
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ∀ t : ℕ → Set (Fin 3 → ℝ), T ⊆ ⋃ n, t n →
      projSum T ≤ c * ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (2 : ℝ) := by
    intro t ht
    have hsub : T ⊆ ⋃ n, g '' (P ∩ g ⁻¹' t n) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hT hy
      obtain ⟨n, hn⟩ := mem_iUnion.1 (ht hy)
      exact mem_iUnion.2 ⟨n, x, ⟨hx, hn⟩, rfl⟩
    calc projSum T ≤ projSum (⋃ n, g '' (P ∩ g ⁻¹' t n)) := projSum_mono hsub
      _ ≤ ∑' n, projSum (g '' (P ∩ g ⁻¹' t n)) := projSum_iUnion_le _
      _ ≤ ∑' n, c * ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (2 : ℝ) :=
          ENNReal.tsum_le_tsum fun n => projSum_image_le_ediam hgood h hη0 hη1 hS (t n)
      _ = _ := ENNReal.tsum_mul_left
  have : c⁻¹ * projSum T ≤ Measure.hausdorffMeasure 2 T := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le 1 one_pos (le_iInf fun t => le_iInf fun ht => le_iInf fun _ => ?_)
    rw [ENNReal.inv_mul_le_iff hc0 hct]
    exact key t ht
  rwa [ENNReal.inv_mul_le_iff hc0 hct] at this

/-! ### Summing over pieces -/

/-- The degenerate pieces (`S(A n) ≤ η`). -/
def degPart (η : ℝ) (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (P : ℕ → Set (Fin 2 → ℝ))
    (n : ℕ) : Set (Fin 2 → ℝ) :=
  if η < minorSum (A n) then ∅ else P n

/-- The images of the nondegenerate pieces (`η < S(A n)`). -/
def ndegImage (g : (Fin 2 → ℝ) → Fin 3 → ℝ) (η : ℝ)
    (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (P : ℕ → Set (Fin 2 → ℝ)) (n : ℕ) :
    Set (Fin 3 → ℝ) :=
  if η < minorSum (A n) then g '' P n else ∅

theorem degPart_subset (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (P : ℕ → Set (Fin 2 → ℝ))
    (n : ℕ) : degPart η A P n ⊆ P n := by
  unfold degPart
  split_ifs
  · exact empty_subset _
  · exact subset_rfl

theorem ndegImage_subset (A : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (P : ℕ → Set (Fin 2 → ℝ))
    (n : ℕ) : ndegImage g η A P n ⊆ g '' P n := by
  unfold ndegImage
  split_ifs
  · exact subset_rfl
  · exact empty_subset _

/-- **Main estimate at tolerance `η`.** -/
theorem projSum_image_le_eta {C : ℝ≥0} (hg : LipschitzWith C g) {K : Set (Fin 2 → ℝ)}
    (hK : IsCompact K) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    projSum (g '' K) ≤ ENNReal.ofReal (5 * η) * volume K +
      ENNReal.ofReal (9 / 4 + 60 * η) * Measure.hausdorffMeasure 2 (g '' K) := by
  obtain ⟨P, A, δ, hdisj, hmeas, hPK, hnull, hδ, hgood, happrox⟩ := exists_pieces hg hK hη0
  set c := ENNReal.ofReal (9 / 4 + 60 * η)
  set Pd := degPart η A P
  set U := ndegImage g η A P
  set N := K \ ⋃ n, P n
  have hcover : g '' K ⊆ (g '' N ∪ ⋃ n, g '' Pd n) ∪ ⋃ n, disjointed U n := by
    rintro _ ⟨x, hxK, rfl⟩
    by_cases hx : x ∈ ⋃ n, P n
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      by_cases hD : η < minorSum (A n)
      · right
        rw [iUnion_disjointed]
        refine mem_iUnion.2 ⟨n, ?_⟩
        change g x ∈ ndegImage g η A P n
        rw [ndegImage, if_pos hD]
        exact mem_image_of_mem g hn
      · left
        right
        refine mem_iUnion.2 ⟨n, ?_⟩
        change g x ∈ g '' degPart η A P n
        rw [degPart, if_neg hD]
        exact mem_image_of_mem g hn
    · left
      left
      exact mem_image_of_mem g ⟨hxK, hx⟩
  -- the Rademacher null set
  have h0 : projSum (g '' N) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [image_image]
    exact volume_image_eq_zero ((lipschitzWith_pairCLM _ _).comp hg) hnull
  -- degenerate pieces
  have hdeg : ∀ n, projSum (g '' Pd n) ≤ ENNReal.ofReal (5 * η) * volume (Pd n) := by
    intro n
    change projSum (g '' degPart η A P n) ≤ _ * volume (degPart η A P n)
    by_cases hD : η < minorSum (A n)
    · rw [degPart, if_pos hD, image_empty, projSum_empty]
      exact zero_le
    · rw [degPart, if_neg hD]
      exact sum_volume_le_deg (hgood n) (happrox n) hη0.le (by linarith) (not_lt.1 hD)
  have hPd_meas : ∀ n, MeasurableSet (Pd n) := by
    intro n
    change MeasurableSet (degPart η A P n)
    unfold degPart
    split_ifs
    · exact MeasurableSet.empty
    · exact hmeas n
  have hPd_disj : Pairwise (Function.onFun Disjoint Pd) := fun m n hmn =>
    (hdisj hmn).mono (degPart_subset A P m) (degPart_subset A P n)
  have hdeg_sum : ∑' n, projSum (g '' Pd n) ≤ ENNReal.ofReal (5 * η) * volume K := by
    calc ∑' n, projSum (g '' Pd n) ≤ ∑' n, ENNReal.ofReal (5 * η) * volume (Pd n) :=
          ENNReal.tsum_le_tsum hdeg
      _ = ENNReal.ofReal (5 * η) * volume (⋃ n, Pd n) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion hPd_disj hPd_meas]
      _ ≤ ENNReal.ofReal (5 * η) * volume K := by
          gcongr
          exact iUnion_subset fun n => (degPart_subset A P n).trans (hPK n)
  -- nondegenerate pieces
  have hU_meas : ∀ n, MeasurableSet (U n) := by
    intro n
    change MeasurableSet (ndegImage g η A P n)
    by_cases hD : η < minorSum (A n)
    · rw [ndegImage, if_pos hD]
      exact (hmeas n).image_of_continuousOn_injOn hg.continuous.continuousOn
        (injOn_of_goodScale (hδ n) (by linarith) ((hgood n).2 hD) (happrox n))
    · rw [ndegImage, if_neg hD]
      exact MeasurableSet.empty
  have hW : ∀ n, projSum (disjointed U n) ≤ c * Measure.hausdorffMeasure 2 (disjointed U n) := by
    intro n
    by_cases hD : η < minorSum (A n)
    · refine projSum_le_hausdorff (hgood n) (happrox n) hη0 hη1 hD ?_
      exact (disjointed_subset U n).trans (ndegImage_subset A P n)
    · have he : disjointed U n = ∅ := by
        refine subset_empty_iff.1 ((disjointed_subset U n).trans ?_)
        change ndegImage g η A P n ⊆ ∅
        rw [ndegImage, if_neg hD]
      rw [he, projSum_empty]
      exact zero_le
  have hndeg_sum : ∑' n, projSum (disjointed U n) ≤ c * Measure.hausdorffMeasure 2 (g '' K) := by
    calc ∑' n, projSum (disjointed U n)
        ≤ ∑' n, c * Measure.hausdorffMeasure 2 (disjointed U n) := ENNReal.tsum_le_tsum hW
      _ = c * Measure.hausdorffMeasure 2 (⋃ n, disjointed U n) := by
          rw [ENNReal.tsum_mul_left,
            measure_iUnion (disjoint_disjointed U) (MeasurableSet.disjointed hU_meas)]
      _ ≤ c * Measure.hausdorffMeasure 2 (g '' K) := by
          gcongr
          rw [iUnion_disjointed]
          exact iUnion_subset fun n =>
            (ndegImage_subset A P n).trans (image_mono (hPK n))
  calc projSum (g '' K)
      ≤ projSum ((g '' N ∪ ⋃ n, g '' Pd n) ∪ ⋃ n, disjointed U n) := projSum_mono hcover
    _ ≤ projSum (g '' N) + projSum (⋃ n, g '' Pd n) + projSum (⋃ n, disjointed U n) :=
        (projSum_union_le _ _).trans (add_le_add_left (projSum_union_le _ _) _)
    _ ≤ 0 + ∑' n, projSum (g '' Pd n) + ∑' n, projSum (disjointed U n) := by
        rw [h0]
        gcongr
        · exact projSum_iUnion_le _
        · exact projSum_iUnion_le _
    _ ≤ ENNReal.ofReal (5 * η) * volume K + c * Measure.hausdorffMeasure 2 (g '' K) := by
        rw [zero_add]
        gcongr

end NearlyLinear
