module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Exterior Calculus Comass Calibration Bounds
Stokes-comass calibration, hemispherical 1-Lipschitz pullback, and Hodge-Dirichlet bounds.
-/

@[expose] public section

namespace GromovFillingArea.ExteriorCalculus

structure CalibrationForm2D where
  boundaryCirculation : ℝ
  comassNorm : ℝ
  surfaceArea : ℝ
  comass_nonneg : 0 ≤ comassNorm
  comass_bound : comassNorm ≤ 1
  stokes_domination : boundaryCirculation ≤ comassNorm * surfaceArea

theorem area_ge_two_pi_of_calibration (c : CalibrationForm2D)
    (h_circ : c.boundaryCirculation = 2 * Real.pi) : 2 * Real.pi ≤ c.surfaceArea := by
  have hpi : Real.pi > 0 := Real.pi_pos
  have h1 : 2 * Real.pi ≤ c.comassNorm * c.surfaceArea := by
    rw [← h_circ]; exact c.stokes_domination
  have h_area_nonneg : 0 ≤ c.surfaceArea := by
    by_contra h_neg; push Not at h_neg
    have h_prod : c.comassNorm * c.surfaceArea ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos c.comass_nonneg (le_of_lt h_neg)
    linarith
  have h2 : c.comassNorm * c.surfaceArea ≤ 1 * c.surfaceArea :=
    mul_le_mul_of_nonneg_right c.comass_bound h_area_nonneg
  linarith

structure HemispherePullback where
  surfaceArea : ℝ
  lipschitzConst : ℝ
  boundaryDegree : ℝ
  lip_nonneg : 0 ≤ lipschitzConst
  lip_le_one : lipschitzConst ≤ 1
  degree_ge_one : 1 ≤ boundaryDegree
  area_nonneg : 0 ≤ surfaceArea
  pullback_area_ineq : 2 * Real.pi * boundaryDegree ≤ (lipschitzConst ^ 2) * surfaceArea

theorem area_ge_two_pi_of_hemisphere_pullback (p : HemispherePullback) :
    2 * Real.pi ≤ p.surfaceArea := by
  have hpi : Real.pi > 0 := Real.pi_pos
  have h_deg : 2 * Real.pi ≤ 2 * Real.pi * p.boundaryDegree := by nlinarith [p.degree_ge_one]
  have h_lip_sq : p.lipschitzConst ^ 2 ≤ 1 := by nlinarith [p.lip_nonneg, p.lip_le_one]
  have h_rhs : (p.lipschitzConst ^ 2) * p.surfaceArea ≤ 1 * p.surfaceArea :=
    mul_le_mul_of_nonneg_right h_lip_sq p.area_nonneg
  linarith [p.pullback_area_ineq]

theorem dirichlet_hodge_area_bound (area hodgeEnergy flux : ℝ)
    (h_flux : flux = 2 * Real.pi)
    (h_cs : flux ^ 2 ≤ 2 * Real.pi * hodgeEnergy)
    (h_conf : hodgeEnergy ≤ area) : 2 * Real.pi ≤ area := by
  have hpi : Real.pi > 0 := Real.pi_pos
  rw [h_flux] at h_cs
  have h_energy : 2 * Real.pi ≤ hodgeEnergy := by nlinarith
  linarith

end GromovFillingArea.ExteriorCalculus
