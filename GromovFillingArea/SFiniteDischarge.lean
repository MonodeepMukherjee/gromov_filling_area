/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CapExcessSymmetric

/-!
# Discharging `SFinite μH[2]` from the cap-excess route

Every theorem of `AngularCapExcess`, `CapExcessThreshold` and `CapExcessSymmetric` carries the
instance hypothesis `[SFinite (μH[2] : Measure M)]`. On a compact metric space this is not
provable outright (`μH[2]` can be infinite and non-σ-finite), but it is never needed for the
inequality `8 ≤ μH[2] univ`: if `μH[2] univ = ⊤` the bound is trivial, and otherwise `μH[2]` is
a finite measure, hence s-finite.

* `isFiniteMeasure_hausdorffMeasure_of_ne_top`: `μH[2] univ ≠ ⊤` makes `μH[2]` finite.
* `eight_le_of_mean_ball_ge_four'`: `4 ≤ mean boundary half-ball` forces `8 ≤ μH[2] univ`,
  with no `SFinite` hypothesis.
* `gromov_eight_iff_mean_ball_add_deficit_ge_four'` and
  `gromov_eight_iff_mean_ball_ge_four_of_symmetric'`: the exact equivalences,
  assuming only `μH[2] univ ≠ ⊤`.
-/

open MeasureTheory Metric Set AddCircle

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] in
/-- A finite total Hausdorff measure makes `μH[2]` a finite measure. -/
theorem isFiniteMeasure_hausdorffMeasure_of_ne_top
    (h : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    IsFiniteMeasure (MeasureTheory.Measure.hausdorffMeasure 2 : Measure M) :=
  ⟨lt_top_iff_ne_top.2 h⟩

/-- A finite total Hausdorff measure makes `μH[2]` s-finite. -/
theorem sFinite_hausdorffMeasure_of_ne_top
    (h : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    SFinite (MeasureTheory.Measure.hausdorffMeasure 2 : Measure M) :=
  haveI := isFiniteMeasure_hausdorffMeasure_of_ne_top h
  inferInstance

/-- **`8 ≤ μH[2]` from a mean boundary half-ball of area `≥ 4`, with no `SFinite`
hypothesis.** -/
theorem eight_le_of_mean_ball_ge_four' (F : IsometricFilling M)
    (h : 4 ≤ ∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂haarAddCircle) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  by_cases h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) = ⊤
  · rw [h_fin]; exact le_top
  have := sFinite_hausdorffMeasure_of_ne_top h_fin
  exact eight_le_of_mean_ball_ge_four F h

/-- **Exact equivalence** `8 ≤ μH[2]` iff mean half-ball plus deficit `≥ 4`, assuming only
`μH[2] univ ≠ ⊤`. -/
theorem gromov_eight_iff_mean_ball_add_deficit_ge_four' (F : IsometricFilling M)
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ↔
      4 ≤ (∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂haarAddCircle) +
        totalCapDeficit F :=
  haveI := sFinite_hausdorffMeasure_of_ne_top h_fin
  gromov_eight_iff_mean_ball_add_deficit_ge_four F h_fin

/-- **Symmetric fillings:** `8 ≤ μH[2]` iff the mean half-ball is `≥ 4`, assuming only
`μH[2] univ ≠ ⊤`. -/
theorem gromov_eight_iff_mean_ball_ge_four_of_symmetric'
    {F : IsometricFilling M} (hF : IsAntipodallySymmetric F)
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ↔
      4 ≤ ∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂haarAddCircle :=
  haveI := sFinite_hausdorffMeasure_of_ne_top h_fin
  gromov_eight_iff_mean_ball_ge_four_of_symmetric hF h_fin

end

end
