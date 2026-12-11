/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ConformalHausdorffBridge
public import GromovFillingArea.AntipodalQuotientRP2

/-!
# Uniformized `RP²` fillings: `8 ≤ μH[2]` without an antipodal hypothesis

`ConformalHausdorffBridge.eight_le_muH_of_conformal_antipodal` proves `8 ≤ μH[2] univ` for a
metric space conformally parametrized by the closed disk `D̄`, *assuming* that antipodal
boundary points of `D̄` land `≥ π` apart (`hanti`). Gromov's model of `RP²` is `D̄` with
antipodal boundary points identified, and `AntipodalQuotientRP2` glues an isometric filling
along exactly this identification.

This module bundles, for an isometric filling `F : IsometricFilling M`, a conformal disk chart
`Φ : ℂ → M` whose boundary circle runs along `F.ι` (`ConformalRP2QuotientFilling`). Under this
alignment the antipodal condition is no longer a hypothesis: it is `dist_ι_halfTurn`, the
isometry of the boundary. Consequently every projective line of the gnomonic chart has
conformal length `≥ π`, and `8 ≤ μH[2]` holds for `M` and for its antipodal quotient `M / ~`
(`hausdorffMeasure_quotient_eq`).

## What is and is not assumed

The chart itself is data of the structure (no `axiom`): existence of such a chart for an
arbitrary filling is uniformization of metric disks, which is not in Mathlib. What is
discharged is the antipodal alignment `hanti` of `ConformalHausdorffBridge`.

## Main results

* `ConformalRP2QuotientFilling`: a filling with a boundary-aligned conformal disk chart.
* `ConformalRP2QuotientFilling.antipodal`: antipodal boundary points of `D̄` are `π` apart.
* `ConformalRP2QuotientFilling.pi_le_lineLength`: every projective line has length `≥ π`.
* `ConformalRP2QuotientFilling.eight_le_muH`: `8 ≤ μH[2] (univ : Set M)`.
* `ConformalRP2QuotientFilling.eight_le_muH_quotient`: the same for `M / ~`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace UniformizedRP2Filling

open AntipodalQuotientRP2 ConformalHausdorffBridge PuCrofton StereographicPu

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- A filling `F` together with a conformal chart `Φ : D̄ → M` with continuous positive factor
`λ` on the open disk, whose boundary circle is the boundary curve `F.ι`. Composed with
`proj F`, `Φ` is a disk chart of Gromov's `RP²` quotient `M / ~`, with antipodal boundary points
of `D̄` glued. -/
structure ConformalRP2QuotientFilling (F : IsometricFilling M) where
  /-- The disk chart. -/
  Φ : ℂ → M
  /-- The conformal factor. -/
  lam : ℂ → ℝ
  continuousOn_Φ : ContinuousOn Φ (closedBall 0 1)
  injOn_Φ : InjOn Φ (ball 0 1)
  continuousOn_lam : ContinuousOn lam (ball 0 1)
  lam_pos : ∀ w ∈ ball (0 : ℂ) 1, 0 < lam w
  conformal : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
    |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖
  /-- The boundary circle of `D̄` is the boundary curve of the filling. -/
  boundary : ∀ ψ : ℝ, Φ (Circle.exp ψ) = F.ι (ψ : Circle2Pi)

namespace ConformalRP2QuotientFilling

variable {F : IsometricFilling M} (C : ConformalRP2QuotientFilling F)

/-- Boundary parameters `π` apart differ by the half turn of `Circle2Pi`. -/
theorem coe_add_pi (φ : ℝ) :
    ((φ + Real.pi / 2 : ℝ) : Circle2Pi) = ((φ - Real.pi / 2 : ℝ) : Circle2Pi) + halfTurn := by
  rw [halfTurn, ← AddCircle.coe_add]
  congr 1
  ring

/-- **The antipodal condition, discharged.** Antipodal boundary points of `D̄` are mapped to
antipodal points of the boundary curve, which are exactly `π` apart. -/
theorem antipodal (φ : ℝ) :
    Real.pi ≤ dist (C.Φ (Circle.exp (φ - Real.pi / 2))) (C.Φ (Circle.exp (φ + Real.pi / 2))) := by
  rw [C.boundary, C.boundary, coe_add_pi, dist_ι_halfTurn]

/-- The antipodal boundary points of `D̄` become one point of the quotient `M / ~`. -/
theorem proj_antipodal (φ : ℝ) :
    proj F (C.Φ (Circle.exp (φ - Real.pi / 2))) = proj F (C.Φ (Circle.exp (φ + Real.pi / 2))) := by
  rw [C.boundary, C.boundary, coe_add_pi]
  exact proj_ι_eq F _

/-- **Systolic bound in the chart.** Every projective line of the gnomonic chart has conformal
length `≥ π`. -/
theorem pi_le_lineLength (p φ : ℝ) :
    ENNReal.ofReal Real.pi ≤ lineLength (gnomonicFactor C.lam) p φ :=
  lineLength_ge_of_antipodal C.continuousOn_Φ C.continuousOn_lam C.lam_pos C.conformal
    C.antipodal p φ

/-- **`8 ≤ μH[2]` for every filling with a boundary-aligned conformal chart.** -/
theorem eight_le_muH (C : ConformalRP2QuotientFilling F) : (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  eight_le_muH_of_conformal_antipodal C.Φ C.lam C.continuousOn_Φ C.injOn_Φ C.continuousOn_lam
    C.lam_pos C.conformal C.antipodal

/-- **`8 ≤ μH[2]` for Gromov's `RP²` quotient `M / ~`.** -/
theorem eight_le_muH_quotient (C : ConformalRP2QuotientFilling F) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set (AntipodalQuotient F)) := by
  rw [hausdorffMeasure_quotient_eq]
  exact C.eight_le_muH

end ConformalRP2QuotientFilling

end UniformizedRP2Filling
