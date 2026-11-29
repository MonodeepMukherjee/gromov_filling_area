/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ConformalDiskFilling

/-!
# Discharging `h_area` via 1-Lipschitz Uniformization & Planar Isodiametric Inequality

This file shows how the `h_area` hypothesis in `gromov_conjecture_for_conformal_disk`
follows from:
1. A `1`-Lipschitz uniformization map `ψ : M → ℂ` whose image has Euclidean
   Lebesgue area `ENNReal.ofReal (Area(lam)) ≤ volume (range ψ)`, and
2. `PlanarIsodiametricInequality` (`ENNReal.ofReal (4 / Real.pi) * volume S ≤ μH S`).
Combining both gives a complete, end-to-end derivation of `(8 : ENNReal) ≤ μH univ`
for conformal disk fillings.
-/

open MeasureTheory Metric Set AddCircle

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] in
/-- **Theorem 1 (Discharging `h_area` from a 1-Lipschitz Chart + Isodiametric Inequality):**
If `ψ : M → ℂ` is `1`-Lipschitz (`LipschitzWith 1 ψ`), `PlanarIsodiametricInequality` holds,
and `ENNReal.ofReal (Area(lam)) ≤ volume (range ψ)`, then `h_area` holds automatically. -/
theorem conformal_h_area_of_lipschitz_chart (lam : ℝ → ℝ → ℝ)
    (h_iso : PlanarIsodiametricInequality)
    (ψ : M → ℂ) (hψ : LipschitzWith 1 ψ)
    (h_vol : ENNReal.ofReal
        (2 * Real.pi *
          (∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean (fun θ => (lam r θ) ^ 2))) ≤
      volume (range ψ)) :
    ENNReal.ofReal
        ((4 / Real.pi) *
          (2 * Real.pi *
            (∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean (fun θ => (lam r θ) ^ 2)))) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  have hπ := Real.pi_pos
  rw [ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal (4 / Real.pi) *
        ENNReal.ofReal
          (2 * Real.pi *
            (∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean (fun θ => (lam r θ) ^ 2)))
      ≤ ENNReal.ofReal (4 / Real.pi) * volume (range ψ) := by gcongr
    _ ≤ MeasureTheory.Measure.hausdorffMeasure 2 (range ψ) := h_iso _
    _ ≤ _ := hausdorffMeasure_range_le_of_lipschitz ψ hψ

omit [CompactSpace M] in
/-- **Theorem 2 (Complete Genus-0 Conformal Uniformization Theorem):**
For any compact metric space `M` satisfying `PlanarIsodiametricInequality` and
admitting a `1`-Lipschitz conformal uniformization map `ψ : M → ℂ` with radial
ray tail lengths `π / 2 - 2 * arctan r ≤ ∫ s in r..1, lam s θ`, Gromov's full
conjectured lower bound `(8 : ENNReal) ≤ hausdorffMeasure 2 (univ : Set M)` holds. -/
theorem gromov_eight_of_uniformized_conformal_disk (lam : ℝ → ℝ → ℝ)
    (hlam_cont : Continuous (Function.uncurry lam))
    (h_iso : PlanarIsodiametricInequality)
    (ψ : M → ℂ) (hψ : LipschitzWith 1 ψ)
    (h_vol : ENNReal.ofReal
        (2 * Real.pi *
          (∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean (fun θ => (lam r θ) ^ 2))) ≤
      volume (range ψ))
    (h_ray : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      Real.pi / 2 - 2 * Real.arctan r ≤ ∫ s in r..(1 : ℝ), lam s θ) :
    (8 : ENNReal) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  gromov_conjecture_for_conformal_disk lam hlam_cont
    (angularMean_tail_of_pointwise_ray_tail lam hlam_cont h_ray)
    (conformal_h_area_of_lipschitz_chart lam h_iso ψ hψ h_vol)

end

end
