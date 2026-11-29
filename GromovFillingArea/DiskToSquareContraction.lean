/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RadialIsodiametric

/-!
# Circumscribed Sup-Square Volume & the `4 / π` Disk-to-Square Ratio

`volume_le_hausdorffMeasure_two_complex` compares Euclidean `ℂ` with the sup plane
through the coordinate map `z ↦ (re z, im z)`. That map sends `closedBall 0 R` onto the
inscribed disk of the square `[-R, R]²`, so it loses the factor
`λ(square) / λ(disk) = 4 / π`.

* `circumscribed_square_volume_eq_four_div_pi`: the sup-ball `closedBall 0 R` in
  `Fin 2 → ℝ` has volume `ofReal (4 R²) = ofReal (4 / π) · volume (closedBall (0 : ℂ) R)`.
* `gromov_eight_of_radial_to_square_lipschitz`: a `1`-Lipschitz `Φ : M → (Fin 2 → ℝ)`
  whose image contains the square circumscribing the radius-`√2` disk (Euclidean area `2π`,
  square area `8`) forces `8 ≤ μH[2] univ`.

The `4 / π` factor is not removed. It moves into the covering hypothesis, which asks for
the whole circumscribed square, of area `8`, and not just the disk of area `2π`. Whether a
filling of area `2π` admits such a `1`-Lipschitz map is not addressed here.
-/

open MeasureTheory Metric Set

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The sup-ball `closedBall 0 R` in `Fin 2 → ℝ` (the square `[-R, R]²`) has volume
`ofReal (4 R²)` (helper). -/
theorem volume_supBall_eq (hR : (0 : ℝ) ≤ R) :
    volume (Metric.closedBall (0 : Fin 2 → ℝ) R) = ENNReal.ofReal (4 * R ^ 2) := by
  rw [Real.volume_pi_closedBall _ hR, Fintype.card_fin]
  congr 1
  ring

/-- **Theorem 1 (Circumscribed square volume):** for `0 ≤ R`, the square `[-R, R]²`
circumscribing `closedBall (0 : ℂ) R` has volume
`ofReal (4 R²) = ofReal (4 / π) · volume (closedBall (0 : ℂ) R)`. -/
theorem circumscribed_square_volume_eq_four_div_pi (hR : (0 : ℝ) ≤ R) :
    volume (Metric.closedBall (0 : Fin 2 → ℝ) R) = ENNReal.ofReal (4 * R ^ 2) ∧
      ENNReal.ofReal (4 * R ^ 2) =
        ENNReal.ofReal (4 / Real.pi) * volume (Metric.closedBall (0 : ℂ) R) :=
  ⟨volume_supBall_eq hR, (planar_isodiametric_scale_closedBall 0 hR).symm⟩

/-- The disk `closedBall (0 : ℂ) √2` has Euclidean area `2π` (helper). -/
theorem volume_closedBall_sqrt_two :
    volume (Metric.closedBall (0 : ℂ) (Real.sqrt 2)) = ENNReal.ofReal (2 * Real.pi) := by
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity),
    Real.sq_sqrt (by norm_num)]

/-- **Theorem 2 (`8` from a `1`-Lipschitz map onto the circumscribed square):** if
`Φ : M → (Fin 2 → ℝ)` is `1`-Lipschitz for the sup metric and its image contains the
square `closedBall 0 √2`, then `8 ≤ μH[2] univ`. The square's volume is computed as
`(4 / π) · λ(closedBall (0 : ℂ) √2) = (4 / π) · 2π = 8`. -/
theorem gromov_eight_of_radial_to_square_lipschitz (Φ : M → (Fin 2 → ℝ))
    (hΦ : LipschitzWith 1 Φ)
    (h_cover : Metric.closedBall (0 : Fin 2 → ℝ) (Real.sqrt 2) ⊆ range Φ) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  have h : (volume : Measure (Fin 2 → ℝ)) = MeasureTheory.Measure.hausdorffMeasure 2 := by
    rw [← hausdorffMeasure_pi_real]
    norm_num
  obtain ⟨h1, h2⟩ := circumscribed_square_volume_eq_four_div_pi (Real.sqrt_nonneg 2)
  calc (8 : ENNReal)
      = ENNReal.ofReal (4 / Real.pi) * ENNReal.ofReal (2 * Real.pi) :=
        eight_eq_four_div_pi_mul_two_pi
    _ = volume (Metric.closedBall (0 : Fin 2 → ℝ) (Real.sqrt 2)) := by
        rw [h1, h2, volume_closedBall_sqrt_two]
    _ ≤ volume (range Φ) := measure_mono h_cover
    _ = MeasureTheory.Measure.hausdorffMeasure 2 (range Φ) := by rw [h]
    _ ≤ _ := hausdorffMeasure_range_le_of_lipschitz Φ hΦ

end

end
