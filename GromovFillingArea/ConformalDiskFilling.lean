/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.TopologicalDiskFilling
public import GromovFillingArea.ConformalEightBound

/-!
# End-to-End Genus-0 Conformal Disk Filling Lower Bound (`8 ≤ μH univ`)

This file bridges the conformal radial shell inradius theorem
(`conformal_disk_two_pi_of_tail_inradius` from `PuFullDiskBound`) directly to
Mathlib's `2`-dimensional Hausdorff measure `hausdorffMeasure 2 (univ : Set M)`,
proving that any filling `M` admitting a conformal disk chart whose Hausdorff
measure dominates `(4 / π) * Area(lam)` and whose radial shell distances
satisfy `π / 2 - 2 * arctan r ≤ ∫ s in r..1, angularMean (lam s)` achieves
the full conjectured Gromov bound `(8 : ENNReal) ≤ hausdorffMeasure 2 (univ : Set M)`.
-/

open MeasureTheory Metric Set AddCircle

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] in
/-- **Theorem 1 (End-to-End `8 ≤ μH univ` for Conformal Disk Fillings):**
If `M` admits a jointly continuous conformal disk parameterization `lam : ℝ → ℝ → ℝ`
whose radial shell inradius satisfies
`Real.pi / 2 - 2 * Real.arctan r ≤ ∫ s in r..1, angularMean (lam s)` on `[0, 1]`
and whose `2`-dimensional Hausdorff measure satisfies the conformal area pairing
`ENNReal.ofReal ((4 / Real.pi) * (2 * Real.pi * ∫ r in 0..1, r * mean_θ (lam r θ) ^ 2))`
`≤ μH univ`,
then `(8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M)`. -/
theorem gromov_conjecture_for_conformal_disk (lam : ℝ → ℝ → ℝ)
    (hlam_cont : Continuous (Function.uncurry lam))
    (h_tail : ∀ r ∈ Icc (0 : ℝ) 1,
      Real.pi / 2 - 2 * Real.arctan r ≤ ∫ s in r..(1 : ℝ), angularMean (lam s))
    (h_area : ENNReal.ofReal
        ((4 / Real.pi) *
          (2 * Real.pi *
            (∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean (fun θ => (lam r θ) ^ 2)))) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M)) :
    (8 : ENNReal) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  le_trans (conformal_disk_muH_ge_eight lam hlam_cont h_tail) h_area

/-- **Theorem 2 (Sufficient Radial Ray-Tail Condition):**
If `lam : ℝ → ℝ → ℝ` is jointly continuous and every ray `θ ∈ [0, 2π]` has radial
tail length `Real.pi / 2 - 2 * Real.arctan r ≤ ∫ s in r..1, lam s θ`, then the
angularly averaged shell hypothesis `h_tail` holds automatically. -/
theorem angularMean_tail_of_pointwise_ray_tail (lam : ℝ → ℝ → ℝ)
    (hlam_cont : Continuous (Function.uncurry lam))
    (h_ray : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      Real.pi / 2 - 2 * Real.arctan r ≤ ∫ s in r..(1 : ℝ), lam s θ) :
    ∀ r ∈ Icc (0 : ℝ) 1,
      Real.pi / 2 - 2 * Real.arctan r ≤ ∫ s in r..(1 : ℝ), angularMean (lam s) := by
  intro r hr
  have hπ := Real.pi_pos
  have h_on : IntegrableOn (Function.uncurry lam)
      (uIoc r 1 ×ˢ uIoc (0 : ℝ) (2 * Real.pi)) :=
    (hlam_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have h_swap : (∫ s in r..(1 : ℝ), angularMean (lam s)) =
      angularMean (fun θ => ∫ s in r..(1 : ℝ), lam s θ) := by
    simp only [angularMean, intervalIntegral.integral_const_mul]
    rw [intervalIntegral_intervalIntegral_swap h_on]
  have h_cont : Continuous (fun θ => ∫ s in r..(1 : ℝ), lam s θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ s => lam s θ) (hlam_cont.comp continuous_swap) r 1
  have hmono : (∫ _ in (0 : ℝ)..(2 * Real.pi), (Real.pi / 2 - 2 * Real.arctan r)) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in r..(1 : ℝ), lam s θ :=
    intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
      (h_cont.intervalIntegrable _ _) (fun θ hθ => h_ray r hr θ hθ)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  rw [h_swap, angularMean, le_inv_mul_iff₀ (by positivity)]
  linarith

end

end
