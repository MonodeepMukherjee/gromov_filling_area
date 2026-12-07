/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CapExcessThreshold

/-!
# Symmetric fillings: the cap-deficit law collapses to the mean boundary ball

Consequences of the exact law `(μH univ).toReal = 2 * mean_ball + 2 * totalCapDeficit`
(`hausdorffMeasure_toReal_eq_two_mul_add_deficit`).

* `totalCapDeficit_nonneg`: the deficit is nonnegative.
* `two_mul_mean_ball_le`: `2 * mean_ball ≤ (μH univ).toReal` (finite area).
* `eight_le_of_mean_ball_ge_four`: `4 ≤ mean_ball` implies `8 ≤ μH univ`.
* `IsAntipodallySymmetric F`: `μH`-a.e. point sees a boundary cap of Haar measure exactly `1/2`.
  Then `totalCapDeficit F = 0` (`totalCapDeficit_eq_zero_of_symmetric`) and
  `μH univ = 2 * mean_ball` (`toReal_eq_two_mul_mean_ball_of_symmetric`), so
  `8 ≤ μH univ ↔ 4 ≤ mean_ball` (`gromov_eight_iff_mean_ball_ge_four_of_symmetric`).
  For symmetric fillings the conjecture is thus exactly a bound on the mean boundary half-ball.
-/

open MeasureTheory Metric Set AddCircle

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem totalCapDeficit_nonneg (F : IsometricFilling M) : 0 ≤ totalCapDeficit F :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

/-- `2 * mean_ball ≤ μH univ`. -/
theorem two_mul_mean_ball_le (F : IsometricFilling M)
    [SFinite (MeasureTheory.Measure.hausdorffMeasure 2 : Measure M)]
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    2 * (∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂haarAddCircle) ≤
      (MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M)).toReal := by
  rw [hausdorffMeasure_toReal_eq_two_mul_add_deficit F h_fin]
  linarith [totalCapDeficit_nonneg F]

/-- A mean boundary half-ball of area `≥ 4` forces `8 ≤ μH univ`. -/
theorem eight_le_of_mean_ball_ge_four (F : IsometricFilling M)
    [SFinite (MeasureTheory.Measure.hausdorffMeasure 2 : Measure M)]
    (h : 4 ≤ ∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂haarAddCircle) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  by_cases h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) = ⊤
  · rw [h_fin]; exact le_top
  rw [gromov_eight_iff_mean_ball_add_deficit_ge_four F h_fin]
  linarith [totalCapDeficit_nonneg F]

/-- Every `μH`-a.e. point sees a boundary cap of Haar measure exactly `1/2`. -/
def IsAntipodallySymmetric (F : IsometricFilling M) : Prop :=
  ∀ᵐ x ∂(MeasureTheory.Measure.hausdorffMeasure 2 : Measure M),
    haarAddCircle (angularCap F x) = 1 / 2

theorem totalCapDeficit_eq_zero_of_symmetric {F : IsometricFilling M}
    (hF : IsAntipodallySymmetric F) : totalCapDeficit F = 0 := by
  unfold totalCapDeficit
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hF] with x hx
  simp [hx]

theorem toReal_eq_two_mul_mean_ball_of_symmetric {F : IsometricFilling M}
    [SFinite (MeasureTheory.Measure.hausdorffMeasure 2 : Measure M)]
    (hF : IsAntipodallySymmetric F)
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    (MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M)).toReal =
      2 * ∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂haarAddCircle := by
  rw [hausdorffMeasure_toReal_eq_two_mul_add_deficit F h_fin,
    totalCapDeficit_eq_zero_of_symmetric hF, mul_zero, add_zero]

/-- **For symmetric fillings, `8 ≤ μH univ` iff the mean boundary half-ball is `≥ 4`.** -/
theorem gromov_eight_iff_mean_ball_ge_four_of_symmetric {F : IsometricFilling M}
    [SFinite (MeasureTheory.Measure.hausdorffMeasure 2 : Measure M)]
    (hF : IsAntipodallySymmetric F)
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ↔
      4 ≤ ∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂haarAddCircle := by
  rw [gromov_eight_iff_mean_ball_add_deficit_ge_four F h_fin,
    totalCapDeficit_eq_zero_of_symmetric hF, add_zero]

end

end
