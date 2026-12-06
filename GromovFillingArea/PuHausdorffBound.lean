/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ConformalMetricHausdorff
public import GromovFillingArea.ConformalHemisphereFilling

/-!
# `8 ≤ μH[2]` from Pu's inequality: the capstone for conformal disk parametrizations

This module packages the pieces that turn `PuCrofton`'s sharp conformal bound `2π` into a
Hausdorff-measure bound on a metric space `M`:

1. **Chart equivalence.** The unit disk is the stereographic chart of the hemisphere and `ℂ` its
   gnomonic (affine `RP²`) chart (`StereographicPu.toDisk`). A disk factor `λ` becomes
   `ρ = gnomonicFactor λ` in the affine chart, and `conformalArea ρ = ∫_𝔻 λ²`.
   Antipodal boundary distance `≥ π` implies `∀ p φ, π ≤ lineLength ρ p φ`
   (`ConformalHausdorffBridge.lineLength_ge_of_antipodal`, restated as
   `lineLength_ge_pi_of_param`).
2. **Local lower distance bound and area formula.** Local conformality of the chart gives
   co-Lipschitz bounds on small balls, and `ConformalAreaFormula.area_lower_bound` (a grid cover
   plus `IsodiametricPlane.volume_le_pi_div_four_mul_ediam_sq`) gives
   `(4/π) ∫_𝔻 λ² ≤ μH[2] (Φ '' 𝔻)`.
3. **Chain.** `ConformalMetricHausdorff.eight_le_muH_of_conformal_antipodal'` combines both with
   `PuCrofton.conformal_hemisphere_area_ge_two_pi`.

The metric `ρ² g_round` in the affine chart is *not* Euclidean-conformal (the gnomonic chart
is not conformal), so the area formula is applied in the disk chart where `λ` is the Euclidean
factor.

## Main results

* `ConformalDiskParam`: a bundled conformal parametrization of `M` by the closed unit disk.
* `ConformalDiskParam.eight_le_muH`: antipodal boundary distance `≥ π` gives `8 ≤ μH[2] univ`.
* `eight_le_muH_of_isometricFilling`: the same for an `IsometricFilling M` whose boundary map is
  the boundary trace of a `ConformalDiskParam`.
-/

open MeasureTheory Set Real Filter Metric
open scoped ENNReal

@[expose] public section

noncomputable section

namespace PuHausdorffBound

open PuCrofton StereographicPu

/-- A conformal parametrization of a metric space `M` by the closed unit disk: continuous on the
closed disk, injective on the open disk, with continuous positive conformal factor `lam` on the
open disk whose distance is locally `lam z * |w₁ - w₂|` up to `ε |w₁ - w₂|`. -/
structure ConformalDiskParam (M : Type*) [MetricSpace M] where
  /-- The parametrization. -/
  Φ : ℂ → M
  /-- The conformal factor. -/
  lam : ℂ → ℝ
  continuousOn_Φ : ContinuousOn Φ (closedBall 0 1)
  injOn_Φ : InjOn Φ (ball 0 1)
  continuousOn_lam : ContinuousOn lam (ball 0 1)
  lam_pos : ∀ w ∈ ball (0 : ℂ) 1, 0 < lam w
  conformal : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0,
    ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
    |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖

namespace ConformalDiskParam

variable {M : Type*} [MetricSpace M] (P : ConformalDiskParam M)

/-- Antipodal boundary condition: opposite points of the unit circle are `≥ π` apart. -/
def Antipodal : Prop :=
  ∀ φ : ℝ, π ≤ dist (P.Φ (Circle.exp (φ - π / 2))) (P.Φ (Circle.exp (φ + π / 2)))

/-- **Chart equivalence.** The antipodal boundary condition in the disk chart is exactly Pu's
projective line-length hypothesis for `ρ = gnomonicFactor λ` in the affine chart. -/
theorem lineLength_ge_pi_of_param (hanti : P.Antipodal) (p φ : ℝ) :
    ENNReal.ofReal π ≤ lineLength (gnomonicFactor P.lam) p φ :=
  ConformalHausdorffBridge.lineLength_ge_of_antipodal P.continuousOn_Φ P.continuousOn_lam
    P.lam_pos P.conformal hanti p φ

/-- The conformal area in the affine chart is the disk area `∫_𝔻 λ²`. -/
theorem conformalArea_eq :
    conformalArea (gnomonicFactor P.lam) =
      ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.lam w ^ 2) :=
  StereographicPu.conformalArea_gnomonicFactor P.lam fun w hw => (P.lam_pos w hw).le

/-- **Pu's `2π`, chain to Hausdorff measure.** -/
theorem two_pi_le_area (hanti : P.Antipodal) :
    ENNReal.ofReal (2 * π) ≤ ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.lam w ^ 2) := by
  rw [← P.conformalArea_eq]
  exact conformal_hemisphere_area_ge_two_pi _
    (ConformalHemisphereFilling.measurable_gnomonicFactor P.continuousOn_lam)
    (P.lineLength_ge_pi_of_param hanti)

end ConformalDiskParam

section Measurable

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **`8 ≤ μH[2]` for a conformal disk parametrization with antipodal boundary condition.** -/
theorem ConformalDiskParam.eight_le_muH (P : ConformalDiskParam M) (hanti : P.Antipodal) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  ConformalMetricHausdorff.eight_le_muH_of_conformal_antipodal' P.Φ P.lam P.continuousOn_Φ
    P.injOn_Φ P.continuousOn_lam P.lam_pos P.conformal hanti

/-- **`8 ≤ μH[2]` for an `IsometricFilling` with a conformal disk parametrization** whose
boundary trace is the filling's boundary map. -/
theorem eight_le_muH_of_isometricFilling [CompactSpace M] (F : IsometricFilling M)
    (P : ConformalDiskParam M)
    (hbdry : ∀ θ : ℝ, P.Φ (Circle.exp θ) = F.ι (θ : Circle2Pi)) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  refine P.eight_le_muH fun φ => ?_
  rw [hbdry, hbdry]
  exact (ConformalHemisphereFilling.dist_ι_antipodal F φ).ge

end Measurable

end PuHausdorffBound
