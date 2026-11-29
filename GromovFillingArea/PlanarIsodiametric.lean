/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ConformalEightBound
public import GromovFillingArea.CapExcessThreshold
public import GromovFillingArea.DiamondAreaBound
public import GromovFillingArea.MultiBandAreaBound

/-!
# Isodiametric Normalization on Disks & the `π²/4` Conservation Bound

1. `planarisodiametric_for_sublevel_disk`: for a Euclidean disk of radius `R`,
   `(4/π) · volume (closedBall 0 R) = 4R²`. This is the Lebesgue area of the sup-norm square
   `[-R, R]²` of the same diameter `2R` (`volume_supNorm_closedBall`). So
   `PlanarIsodiametricInequality` holds with equality on round disks *at the level of the
   normalizing constant*. It does not prove `4R² ≤ μH[2] (closedBall 0 R)`.
2. `diamond_sublevel_breaks_four_div_pi`: combining the unconditional `π²/2 ≤ μH[2] univ`
   (`DiamondAreaBound`) with the real conservation law of `CapExcessThreshold` gives
   `π²/4 ≤ mean ball + totalCapDeficit` for every finite-area `SFinite` filling. The
   conjecture is equivalent to the same inequality with `4` in place of `π²/4 ≈ 2.467`.
-/

open MeasureTheory Metric Set AddCircle

@[expose] public section

noncomputable section

/-- `(4/π) · π R² = 4R²`. -/
theorem four_div_pi_mul_pi_mul_sq (R : ℝ) :
    4 / Real.pi * (Real.pi * R ^ 2) = 4 * R ^ 2 := by
  rw [← mul_assoc, div_mul_cancel₀ 4 Real.pi_ne_zero]

/-- **Theorem 1 (Disk normalization):** `(4/π) · volume (closedBall (0 : ℂ) R) = 4R²`. -/
theorem planarisodiametric_for_sublevel_disk {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (4 / Real.pi) * volume (Metric.closedBall (0 : ℂ) R) =
      ENNReal.ofReal (4 * R ^ 2) := by
  have hπ := Real.pi_pos
  rw [volume_closedBall_zero_complex hR.le, ← ENNReal.ofReal_mul (by positivity),
    four_div_pi_mul_pi_mul_sq]

/-- The sup-norm square `[-R, R]²` (diameter `2R`) has Lebesgue area `4R²`. -/
theorem volume_supNorm_closedBall {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : Fin 2 → ℝ) R) = ENNReal.ofReal (4 * R ^ 2) := by
  rw [Real.volume_pi_closedBall 0 hR, Fintype.card_fin]
  congr 1
  ring

/-- The disk normalization agrees with the area of the sup-norm square of equal diameter. -/
theorem disk_normalization_eq_supNorm_square {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (4 / Real.pi) * volume (Metric.closedBall (0 : ℂ) R) =
      volume (Metric.closedBall (0 : Fin 2 → ℝ) R) := by
  rw [planarisodiametric_for_sublevel_disk hR, volume_supNorm_closedBall hR.le]

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- `π²/2 ≤ (μH[2] univ).toReal` for every finite-area isometric filling. -/
theorem pi_sq_div_two_le_toReal (F : IsometricFilling M)
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    Real.pi ^ 2 / 2 ≤ (MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M)).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h_fin).mp (gromov_universal_pi_sq_div_two_bound F)

/-- **Theorem 2 (Unconditional `π²/4` conservation bound):** for every finite-area `SFinite`
isometric filling, `π²/4 ≤ ∫ μH[2](B(ι θ, π/2)) dθ + totalCapDeficit F`. -/
theorem diamond_sublevel_breaks_four_div_pi (F : IsometricFilling M)
    [SFinite (MeasureTheory.Measure.hausdorffMeasure 2 : Measure M)]
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    Real.pi ^ 2 / 4 ≤
      (∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂haarAddCircle) + totalCapDeficit F := by
  have h1 := pi_sq_div_two_le_toReal F h_fin
  have h2 := hausdorffMeasure_toReal_eq_two_mul_add_deficit F h_fin
  linarith

end

end
