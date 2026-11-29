/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ConformalChartArea

/-!
# Disk Isodiametric Scaling & Hypothesis-Free `8 ≤ μH[2]` from Large Charts

This file records three facts that avoid `PlanarIsodiametricInequality`.

1. `planar_isodiametric_scale_closedBall`: for every closed Euclidean disk,
   `(4 / π) · volume (closedBall z R) = 4 R²`, the area of the sup-norm square of the
   same diameter.
2. `gromov_eight_of_lipschitz_area_eight_disk`: a `1`-Lipschitz chart `ψ : M → ℂ` whose
   image contains the Euclidean disk of Lebesgue area `8` (radius `2 √(2 / π)`) forces
   `8 ≤ μH[2] univ`. It uses only `volume ≤ μH[2]` on `ℂ`.
3. `gromov_eight_of_sup_square_chart`: a `1`-Lipschitz chart `φ : M → (Fin 2 → ℝ)` (sup
   metric) whose image contains the sup-ball of radius `√2` (a square of area `8`) forces
   `8 ≤ μH[2] univ`, because `μH[2] = volume` on the sup-norm plane.

Neither covering hypothesis follows from Riemannian area `2π`. A `1`-Lipschitz image of a
filling of area `2π` need not contain a set of Lebesgue area `8`.
-/

open MeasureTheory Metric Set

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Theorem 1 (Disk isodiametric scaling):** for every `z : ℂ` and `0 ≤ R`,
`ENNReal.ofReal (4 / π) * volume (closedBall z R) = ENNReal.ofReal (4 * R ^ 2)`. -/
theorem planar_isodiametric_scale_closedBall (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ENNReal.ofReal (4 / Real.pi) * volume (Metric.closedBall z R) =
      ENNReal.ofReal (4 * R ^ 2) := by
  have hπ := Real.pi_pos
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The Euclidean disk of radius `2 √(2 / π)` has Lebesgue area `8` (helper). -/
theorem volume_closedBall_area_eight (z : ℂ) :
    volume (Metric.closedBall z (2 * Real.sqrt (2 / Real.pi))) = 8 := by
  have hπ := Real.pi_pos
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    mul_pow, Real.sq_sqrt (by positivity)]
  rw [show 2 ^ 2 * (2 / Real.pi) * Real.pi = (8 : ℝ) by field_simp; ring]
  exact ENNReal.ofReal_ofNat 8

/-- The sup-norm ball of radius `√2` in `Fin 2 → ℝ` has Lebesgue area `8` (helper). -/
theorem volume_supBall_sqrt_two :
    volume (Metric.closedBall (0 : Fin 2 → ℝ) (Real.sqrt 2)) = 8 := by
  rw [Real.volume_pi_closedBall _ (Real.sqrt_nonneg 2), Fintype.card_fin, mul_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- **Theorem 2 (Hypothesis-free `8` from an area-`8` Euclidean disk chart):** if
`ψ : M → ℂ` is `1`-Lipschitz and its image contains `closedBall 0 (2 √(2 / π))`, then
`8 ≤ μH[2] univ`. No isodiametric hypothesis is used. -/
theorem gromov_eight_of_lipschitz_area_eight_disk (ψ : M → ℂ) (hψ : LipschitzWith 1 ψ)
    (h_cover : Metric.closedBall (0 : ℂ) (2 * Real.sqrt (2 / Real.pi)) ⊆ range ψ) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  calc (8 : ENNReal)
      = volume (Metric.closedBall (0 : ℂ) (2 * Real.sqrt (2 / Real.pi))) :=
        (volume_closedBall_area_eight 0).symm
    _ ≤ volume (range ψ) := measure_mono h_cover
    _ ≤ MeasureTheory.Measure.hausdorffMeasure 2 (range ψ) :=
        volume_le_hausdorffMeasure_two_complex _
    _ ≤ _ := hausdorffMeasure_range_le_of_lipschitz ψ hψ

/-- **Theorem 3 (Hypothesis-free `8` from an area-`8` sup-square chart):** if
`φ : M → (Fin 2 → ℝ)` is `1`-Lipschitz for the sup metric and its image contains the
sup-ball `closedBall 0 √2` (the square `[-√2, √2]²`), then `8 ≤ μH[2] univ`. -/
theorem gromov_eight_of_sup_square_chart (φ : M → (Fin 2 → ℝ)) (hφ : LipschitzWith 1 φ)
    (h_cover : Metric.closedBall (0 : Fin 2 → ℝ) (Real.sqrt 2) ⊆ range φ) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  have h : (volume : Measure (Fin 2 → ℝ)) = MeasureTheory.Measure.hausdorffMeasure 2 := by
    rw [← hausdorffMeasure_pi_real]
    norm_num
  calc (8 : ENNReal)
      = volume (Metric.closedBall (0 : Fin 2 → ℝ) (Real.sqrt 2)) :=
        volume_supBall_sqrt_two.symm
    _ ≤ volume (range φ) := measure_mono h_cover
    _ = MeasureTheory.Measure.hausdorffMeasure 2 (range φ) := by rw [h]
    _ ≤ _ := hausdorffMeasure_range_le_of_lipschitz φ hφ

end

end
