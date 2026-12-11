/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.SFiniteDischarge
public import GromovFillingArea.ConformalHemisphereFilling

/-!
# `4 ≤ mean_ball + totalCapDeficit` for conformal and rotationally symmetric disk fillings

By `gromov_eight_iff_mean_ball_add_deficit_ge_four'`, the inequality
`4 ≤ mean_ball + totalCapDeficit` is *equivalent* (for finite area) to `8 ≤ μH[2] univ`. So
proving it on any class of fillings is the same as proving Gromov's bound on that class. The
cap-deficit identity alone cannot do it. Here we feed in the one class where the bound is
already proved: fillings conformally parametrized by the closed unit disk
(`ConformalHemisphereFilling.eight_le_muH_of_conformal_hemisphere`, via Pu's inequality).

A rotationally symmetric Riemannian disk `dr² + f(r)² dφ²` is, in isothermal coordinates, a
conformal disk whose factor `λ(w) = g(‖w‖)` is radial. `IsConformalDiskFilling` packages the
conformal data, and `IsRadialConformalDiskFilling` adds radiality.

* `mean_ball_add_deficit_ge_four_of_conformal`: `4 ≤ mean_ball + totalCapDeficit` when finite.
* `mean_ball_add_deficit_ge_four_of_radial`: the same for rotationally symmetric (radial) disks.
* `mean_ball_ge_four_of_conformal_of_symmetric`: with antipodal symmetry the deficit vanishes,
  giving the hypothesis `4 ≤ mean_ball` of `eight_le_of_mean_ball_ge_four'`.
-/

open MeasureTheory Metric Set AddCircle

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- `F` is parametrized by the closed unit disk through a map that is continuous on the
closed disk, injective and conformal with a continuous positive factor on the open disk, and
equal to `F.ι` on the unit circle. -/
def IsConformalDiskFilling (F : IsometricFilling M) : Prop :=
  ∃ (Φ : ℂ → M) (lam : ℂ → ℝ),
    ContinuousOn Φ (closedBall 0 1) ∧ InjOn Φ (ball 0 1) ∧
    ContinuousOn lam (ball 0 1) ∧ (∀ w ∈ ball (0 : ℂ) 1, 0 < lam w) ∧
    (∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖) ∧
    ∀ θ : ℝ, Φ (Circle.exp θ) = F.ι (θ : Circle2Pi)

/-- A rotationally symmetric conformal disk filling: the conformal factor is radial,
`lam w = g ‖w‖`. -/
def IsRadialConformalDiskFilling (F : IsometricFilling M) : Prop :=
  ∃ (Φ : ℂ → M) (g : ℝ → ℝ),
    ContinuousOn Φ (closedBall 0 1) ∧ InjOn Φ (ball 0 1) ∧
    ContinuousOn (fun w : ℂ => g ‖w‖) (ball 0 1) ∧ (∀ w ∈ ball (0 : ℂ) 1, 0 < g ‖w‖) ∧
    (∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - g ‖z‖ * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖) ∧
    ∀ θ : ℝ, Φ (Circle.exp θ) = F.ι (θ : Circle2Pi)

/-- A radial conformal disk filling is a conformal disk filling. -/
theorem IsRadialConformalDiskFilling.isConformalDiskFilling {F : IsometricFilling M}
    (hF : IsRadialConformalDiskFilling F) : IsConformalDiskFilling F := by
  obtain ⟨Φ, g, h1, h2, h3, h4, h5, h6⟩ := hF
  exact ⟨Φ, fun w => g ‖w‖, h1, h2, h3, h4, h5, h6⟩

/-- `8 ≤ μH[2] univ` for conformal disk fillings. -/
theorem eight_le_of_conformalDiskFilling {F : IsometricFilling M}
    (hF : IsConformalDiskFilling F) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  obtain ⟨Φ, lam, h1, h2, h3, h4, h5, h6⟩ := hF
  exact ConformalHemisphereFilling.eight_le_muH_of_conformal_hemisphere F Φ lam
    h1 h2 h3 h4 h5 h6

/-- **`4 ≤ mean_ball + totalCapDeficit` for conformal disk fillings** of finite area. -/
theorem mean_ball_add_deficit_ge_four_of_conformal {F : IsometricFilling M}
    (hF : IsConformalDiskFilling F)
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    4 ≤ (∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂haarAddCircle) +
      totalCapDeficit F :=
  (gromov_eight_iff_mean_ball_add_deficit_ge_four' F h_fin).1
    (eight_le_of_conformalDiskFilling hF)

/-- **`4 ≤ mean_ball + totalCapDeficit` for rotationally symmetric disk fillings** of finite
area. -/
theorem mean_ball_add_deficit_ge_four_of_radial {F : IsometricFilling M}
    (hF : IsRadialConformalDiskFilling F)
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    4 ≤ (∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂haarAddCircle) +
      totalCapDeficit F :=
  mean_ball_add_deficit_ge_four_of_conformal hF.isConformalDiskFilling h_fin

/-- With antipodal symmetry the deficit vanishes: `4 ≤ mean_ball`, the hypothesis of
`eight_le_of_mean_ball_ge_four'`. -/
theorem mean_ball_ge_four_of_conformal_of_symmetric {F : IsometricFilling M}
    (hF : IsConformalDiskFilling F) (hS : IsAntipodallySymmetric F)
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    4 ≤ ∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂haarAddCircle := by
  have h := mean_ball_add_deficit_ge_four_of_conformal hF h_fin
  rwa [totalCapDeficit_eq_zero_of_symmetric hS, add_zero] at h

/-- `eight_le_of_mean_ball_ge_four'` discharged on symmetric conformal disk fillings. -/
theorem eight_le_of_conformal_of_symmetric {F : IsometricFilling M}
    (hF : IsConformalDiskFilling F) (hS : IsAntipodallySymmetric F)
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  eight_le_of_mean_ball_ge_four' F (mean_ball_ge_four_of_conformal_of_symmetric hF hS h_fin)

end

end
