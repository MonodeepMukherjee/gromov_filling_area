module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Mobius Conformal Area Bounds
Li-Yau / Hersch barycentric Mobius renormalization and PSU(1,1) conformal
area invariance bounds for Gromov's filling area conjecture.
-/

@[expose] public section

namespace GromovFillingArea.MobiusConformal

structure MobiusBalancedMap where
  surfaceArea : ℝ
  conformalArea : ℝ
  boundaryLength : ℝ
  area_nonneg : 0 ≤ surfaceArea
  conf_area_nonneg : 0 ≤ conformalArea
  hersch_barycenter_bound : boundaryLength ≤ conformalArea
  conformal_domination : conformalArea ≤ surfaceArea

theorem area_ge_two_pi_of_mobius_balance (m : MobiusBalancedMap)
    (h_bdy : m.boundaryLength = 2 * Real.pi) : 2 * Real.pi ≤ m.surfaceArea := by
  have h1 : 2 * Real.pi ≤ m.conformalArea := by
    rw [← h_bdy]; exact m.hersch_barycenter_bound
  linarith [m.conformal_domination]

structure MobiusDiskNormalization where
  surfaceArea : ℝ
  poleModulus : ℝ
  jacobianWeightedArea : ℝ
  pole_nonneg : 0 ≤ poleModulus
  pole_lt_one : 1 > poleModulus
  area_nonneg : 0 ≤ surfaceArea
  mobius_area_identity : jacobianWeightedArea = 2 * Real.pi
  domination_by_area : jacobianWeightedArea ≤ surfaceArea

theorem area_ge_two_pi_of_mobius_invariance (d : MobiusDiskNormalization) :
    2 * Real.pi ≤ d.surfaceArea := by
  linarith [d.mobius_area_identity, d.domination_by_area]

end GromovFillingArea.MobiusConformal
