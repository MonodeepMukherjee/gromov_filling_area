/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.LipschitzParamFilling
public import GromovFillingArea.SFiniteDischarge

/-!
# `μH[2]` is finite for Lipschitz-parametrized fillings

For a `LipschitzParamFilling M` the surface `M` is a Lipschitz image of a compact `K ⊆ ℝ²`,
so `μH[2](M) ≤ C² · μH[2](K) = C² · λ(K) < ⊤`. Hence `μH[2]` is a finite, in particular
s-finite, measure, and the cap-excess route needs no extra measure-theoretic hypothesis.

* `LipschitzParamFilling.hausdorffMeasure_univ_lt_top`
* `LipschitzParamFilling.isFiniteMeasure_hausdorffMeasure`
* `LipschitzParamFilling.sFinite_hausdorffMeasure`
* `LipschitzParamFilling.gromov_eight_iff_mean_ball_add_deficit_ge_four`: the exact equivalence
  with no `SFinite` and no finiteness hypothesis.
-/

open MeasureTheory Set AddCircle
open scoped ENNReal

@[expose] public section

noncomputable section

namespace LipschitzParamFilling

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- `μH[2]` on `ℝ²` (sup metric) is Lebesgue measure. -/
theorem volume_fin_two_eq_hausdorff :
    (volume : Measure (Fin 2 → ℝ)) = MeasureTheory.Measure.hausdorffMeasure 2 := by
  rw [← hausdorffMeasure_pi_real]
  norm_num

/-- The total Hausdorff `2`-measure of a Lipschitz-parametrized filling is finite. -/
theorem hausdorffMeasure_univ_lt_top (F : LipschitzParamFilling M) :
    MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) < ⊤ := by
  obtain ⟨C, hC⟩ := F.lipschitz_param
  have h := hC.hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [F.param_surj] at h
  have hK : MeasureTheory.Measure.hausdorffMeasure 2 F.param_dom < ⊤ := by
    rw [← volume_fin_two_eq_hausdorff]
    exact F.isCompact_param_dom.measure_lt_top
  exact lt_of_le_of_lt h (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top) hK)

/-- `μH[2]` is a finite measure on a Lipschitz-parametrized filling. -/
theorem isFiniteMeasure_hausdorffMeasure (F : LipschitzParamFilling M) :
    IsFiniteMeasure (MeasureTheory.Measure.hausdorffMeasure 2 : Measure M) :=
  ⟨F.hausdorffMeasure_univ_lt_top⟩

/-- `μH[2]` is s-finite on a Lipschitz-parametrized filling. -/
theorem sFinite_hausdorffMeasure (F : LipschitzParamFilling M) :
    SFinite (MeasureTheory.Measure.hausdorffMeasure 2 : Measure M) :=
  haveI := F.isFiniteMeasure_hausdorffMeasure
  inferInstance

/-- **Gromov `8` equivalence, unconditionally** for Lipschitz-parametrized fillings: no
`SFinite` and no finiteness hypothesis. -/
theorem gromov_eight_iff_mean_ball_add_deficit_ge_four (F : LipschitzParamFilling M) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ↔
      4 ≤ (∫ θ : Circle2Pi, boundaryBallMeasureReal F.toIsometricFilling θ ∂haarAddCircle) +
        totalCapDeficit F.toIsometricFilling :=
  haveI := F.sFinite_hausdorffMeasure
  _root_.gromov_eight_iff_mean_ball_add_deficit_ge_four F.toIsometricFilling
    F.hausdorffMeasure_univ_lt_top.ne

end LipschitzParamFilling

end

end
