/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.HausdorffNormalization

/-!
# The upper planar normalization `μH[2] ≤ (4/π) · volume` on `ℂ`

Roadmap statements for the reverse planar normalization, in the form used elsewhere: a disjoint
disk cover of open sets, the exact contribution `d² = (4/π) · area` of one disk, and the
equality `μH[2] s = (4/π) · volume s` for Borel sets. The analytic proof (Besicovitch cover,
`δ`-level Hausdorff outer measures, absolute continuity, outer regularity) is in
`HausdorffNormalization`. This module states its ingredients as reusable lemmas.

## Main results

* `exists_disjoint_closedBall_cover`: an open `U ⊆ ℂ` is covered, up to a Lebesgue-null set, by
  countably many disjoint closed disks inside `U`, each of diameter `≤ δ`
  (`Besicovitch.exists_disjoint_closedBall_covering_ae`).
* `ediam_closedBall_eq`, `ediam_closedBall_sq_eq`: a closed disk of radius `r ≥ 0` has diameter
  exactly `2r`, so its contribution to every `δ`-premeasure with `δ ≥ 2r` is
  `(2r)² = 4r² = (4/π) · volume (closedBall z r)`.
* `pre_closedBall_le`: that contribution bounds the `δ`-level Hausdorff outer measure of the
  disk.
* `hausdorffMeasure_le`: `μH[2] s ≤ (4/π) · volume s` for every `s ⊆ ℂ`.
* `hausdorffMeasure_eq`: **`μH[2] s = (4/π) · volume s` for Borel sets** (in fact for all
  sets). The lower bound is `IsodiametricPlane.volume_le_pi_div_four_mul_ediam_sq`.
-/

open MeasureTheory Set Real Metric
open scoped ENNReal

@[expose] public section

noncomputable section

namespace PlanarHausdorffUpper

/-! ### Disjoint disk covers -/

/-- **Disjoint disk cover of an open set.** Every open `U ⊆ ℂ` is covered up to a Lebesgue-null
set by countably many disjoint closed disks contained in `U`, of radius `r` with `2r ≤ δ`. -/
theorem exists_disjoint_closedBall_cover {U : Set ℂ} (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t : Set ℂ) (r : ℂ → ℝ), t.Countable ∧ t ⊆ U ∧
      (∀ z ∈ t, 0 < r z ∧ 2 * r z ≤ δ ∧ closedBall z (r z) ⊆ U) ∧
      volume (U \ ⋃ z ∈ t, closedBall z (r z)) = 0 ∧
      t.PairwiseDisjoint fun z => closedBall z (r z) := by
  set f : ℂ → Set ℝ := fun x => {ρ | closedBall x ρ ⊆ U ∧ 2 * ρ ≤ δ}
  have hf : ∀ x ∈ U, ∀ ε > 0, (f x ∩ Ioo 0 ε).Nonempty := by
    intro x hx ε hε
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hU x hx
    refine ⟨min (η / 2) (min (ε / 2) (δ / 2)), ⟨?_, ?_⟩, by positivity, ?_⟩
    · exact (closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))).trans hball
    · linarith [min_le_right (η / 2) (min (ε / 2) (δ / 2)), min_le_right (ε / 2) (δ / 2)]
    · exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  obtain ⟨t, r, ht, htU, hr, hnull, hdisj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae volume f U hf (fun _ => 1)
      fun _ _ => one_pos
  exact ⟨t, r, ht, htU, fun z hz => ⟨(hr z hz).2.1, (hr z hz).1.2, (hr z hz).1.1⟩, hnull,
    hdisj⟩

/-! ### The contribution of one disk -/

/-- A closed disk of radius `r ≥ 0` in `ℂ` has diameter exactly `2r`. -/
theorem ediam_closedBall_eq (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ediam (closedBall z r) = ENNReal.ofReal (2 * r) := by
  rw [← Metric.diam_closedBall_eq z hr, Metric.diam,
    ENNReal.ofReal_toReal (isBounded_closedBall.ediam_ne_top)]

/-- **One disk contributes `d² = 4r² = (4/π) · area`.** -/
theorem ediam_closedBall_sq_eq (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ediam (closedBall z r) ^ (2 : ℝ) = ENNReal.ofReal (4 / π) * volume (closedBall z r) := by
  have hpi : ((NNReal.pi : NNReal) : ℝ≥0∞) = ENNReal.ofReal π := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  rw [ediam_closedBall_eq z hr, Complex.volume_closedBall, ENNReal.rpow_two, hpi,
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity [pi_pos])]
  congr 1
  field_simp
  ring

/-- The `δ`-level Hausdorff outer measure of a disk of diameter `2r ≤ δ` is at most
`(4/π) · area`. -/
theorem pre_closedBall_le (z : ℂ) {r : ℝ} (hr : 0 ≤ r) {δ : ℝ≥0∞}
    (hδ : ENNReal.ofReal (2 * r) ≤ δ) :
    HausdorffNormalization.pre δ (closedBall z r) ≤
      ENNReal.ofReal (4 / π) * volume (closedBall z r) := by
  rw [← ediam_closedBall_sq_eq z hr]
  exact OuterMeasure.mkMetric'.pre_le ((ediam_closedBall_eq z hr).trans_le hδ)

/-! ### The normalization -/

/-- **`μH[2] s ≤ (4/π) · volume s` on `ℂ`**, for every set. -/
theorem hausdorffMeasure_le (s : Set ℂ) :
    MeasureTheory.Measure.hausdorffMeasure 2 s ≤ ENNReal.ofReal (4 / π) * volume s :=
  HausdorffNormalization.muH_le_four_div_pi_mul_volume s

/-- The lower bound, from the planar isodiametric inequality. -/
theorem le_hausdorffMeasure (s : Set ℂ) :
    ENNReal.ofReal (4 / π) * volume s ≤ MeasureTheory.Measure.hausdorffMeasure 2 s :=
  IsodiametricPlane.planarIsodiametricInequality s

/-- **`μH[2] s = (4/π) · volume s` for Borel sets `s ⊆ ℂ`.** -/
theorem hausdorffMeasure_eq {s : Set ℂ} (_hs : MeasurableSet s) :
    MeasureTheory.Measure.hausdorffMeasure 2 s = ENNReal.ofReal (4 / π) * volume s :=
  le_antisymm (hausdorffMeasure_le s) (le_hausdorffMeasure s)

end PlanarHausdorffUpper
