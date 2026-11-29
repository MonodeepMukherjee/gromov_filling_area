/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.HarmonicTorusArea
public import GromovFillingArea.DiamondAreaBound

/-!
# Topological Filling Structure & Exact Gap Decomposition Toward `8`

This file packages the no-retraction boundary condition directly into a reusable
typeclass `IsTopologicalFilling F`, proves the unconditional `4 / π` lower bound
on `hausdorffMeasure 2 (univ : Set M)` directly from `IsTopologicalFilling F`,
and establishes the exact `ENNReal` decomposition separating the proved `π² / 2`
planar projection bound from Gromov's full conjectured bound `(8 : ENNReal)`.
-/

open MeasureTheory Metric Set AddCircle

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Concrete topological filling condition: `M` admits no continuous retraction
onto its isometric boundary circle `F.ι : Circle2Pi → M`. -/
class IsTopologicalFilling (F : IsometricFilling M) : Prop where
  no_retraction : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ : Circle2Pi, r (F.ι θ) = θ

/-- **Theorem 1 (Unconditional `4 / π` Area Lower Bound for Topological Fillings):**
Every `F : IsometricFilling M` carrying `[IsTopologicalFilling F]` satisfies
`ENNReal.ofReal (4 / Real.pi) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M)`. -/
theorem topological_filling_area_ge_four_div_pi (F : IsometricFilling M)
    [_hF : IsTopologicalFilling F] :
    ENNReal.ofReal (4 / Real.pi) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  gromov_universal_four_div_pi_bound F

omit [CompactSpace M] in
/-- **Theorem 2 (Exact Residual Gap Decomposition Below `8`):**
Because `π ^ 2 / 2 < 8` (`Real.pi < 4`), the conjectured Gromov bound
`(8 : ENNReal) ≤ μH (univ : Set M)` is equivalent to proving that `μH (univ : Set M)`
exceeds the already-proved `ENNReal.ofReal (Real.pi ^ 2 / 2)` bound by at least
`ENNReal.ofReal (8 - Real.pi ^ 2 / 2)`. -/
theorem gromov_eight_iff_residual_surplus :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ↔
      ENNReal.ofReal (Real.pi ^ 2 / 2) + ENNReal.ofReal (8 - Real.pi ^ 2 / 2) ≤
        MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  have hpi : Real.pi ^ 2 / 2 ≤ 8 := by
    have h4 := Real.pi_le_four
    have h0 := Real.pi_pos
    nlinarith
  have h1 : (0 : ℝ) ≤ Real.pi ^ 2 / 2 := by positivity
  have h2 : (0 : ℝ) ≤ 8 - Real.pi ^ 2 / 2 := by linarith
  rw [← ENNReal.ofReal_add h1 h2,
    show Real.pi ^ 2 / 2 + (8 - Real.pi ^ 2 / 2) = 8 by ring, ENNReal.ofReal_ofNat]

end

end
