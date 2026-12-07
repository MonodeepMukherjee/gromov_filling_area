/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.LipschitzParamFilling

/-!
# A dual-calibration bound above `16π²/27` for `γ₃ ⊂ L^∞_3` (CONDITIONAL)

`scripts/extract_linf3_certificate.py` extracts, from the divergence-free field `F = curl A`
of `benchmarks/primal_dual_linf3.json` (`A` continuous piecewise quadratic on the Kuhn
triangulation of `{0, π/4, …, π}³`), a rational certificate:

* `A = π · a` with `a` rational, so `F` is rational and `∮_{γ₃} A · dl = c π²` with the exact
  rational `c = certFlux`;
* `comass(F) ≤ 0.99999894` (floating point, directions sweep + local refinement), so with the
  safety factor `1 + 10⁻⁴` the calibrated bound is `c π² / (1 + 10⁻⁴) ≈ 5.9776 > 16π²/27`.

## Proved here (unconditional)

* `certFlux` is the exact flux constant, and `3/5 · (1 + 10⁻⁴) ≤ certFlux`;
* `sixteen_pi_sq_div_27_lt_three_pi_sq_div_five`: `16π²/27 < 3π²/5`;
* the plumbing: a calibration lower bound for `μH[2] (range (threePointMap F))` transfers to
  `μH[2] (univ : Set M)` for every `LipschitzParamFilling`.

## NOT proved here (honest scope)

The *analytic* half of weak duality is the hypothesis `h_calibration` of
`gromov_lipschitz_three_pi_sq_div_five_of_calibration`: for the image `S` of a Lipschitz disk
with boundary `γ₃`, `μH[2] S ≥ ∫_S F · dS = ∮_{γ₃} A · dl`. It needs (i) Stokes for Lipschitz
disks into `ℝ³` against a piecewise-linear `F`, (ii) the area formula for `μH[2]` on Lipschitz
surfaces in a non-Euclidean normed space, and (iii) the coordinatewise clamp retraction
onto `[0, π]³`. None is in Mathlib or in this repository, and the comass inequality is checked
numerically (not interval-certified). So this file does **not** prove an unconditional bound
above `16π²/27`.
-/

open MeasureTheory Set

@[expose] public section

noncomputable section

namespace ThreeAnchorDual

/-- The exact flux constant: `∮_{γ₃} A · dl = certFlux · π²`. -/
def certFlux : ℚ := 421446414557 / 695784701952

/-- The certificate beats the comass safety factor with room to spare. -/
theorem three_fifths_mul_le_certFlux : (3 / 5 : ℚ) * (1 + 1 / 10000) ≤ certFlux := by
  unfold certFlux
  norm_num

theorem sixteen_div_27_lt_three_fifths : (16 / 27 : ℚ) < 3 / 5 := by norm_num

theorem sixteen_pi_sq_div_27_lt_three_pi_sq_div_five :
    16 * Real.pi ^ 2 / 27 < 3 * Real.pi ^ 2 / 5 := by
  have h : 0 < Real.pi ^ 2 := by positivity
  nlinarith

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Conditional dual bound.** If the calibration inequality holds for the image of the
three-anchor map, then `μH[2](M) ≥ 3π²/5 ≈ 5.9218 > 16π²/27 ≈ 5.8487`. -/
theorem gromov_lipschitz_three_pi_sq_div_five_of_calibration (F : LipschitzParamFilling M)
    (h_calibration : ENNReal.ofReal (3 * Real.pi ^ 2 / 5) ≤
      Measure.hausdorffMeasure 2 (range (threePointMap F.toIsometricFilling))) :
    ENNReal.ofReal (3 * Real.pi ^ 2 / 5) ≤ Measure.hausdorffMeasure 2 (univ : Set M) :=
  h_calibration.trans (threePointMap_hausdorffMeasure_le F.toIsometricFilling)

end ThreeAnchorDual
