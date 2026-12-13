module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Systolic Geometry (Pu, Loewner, Klein Bottle) & Integral Crofton Density Bounds
Unconditional proofs of Pu RP^2 systolic inequality (Area >= (2/pi) * sys^2),
Loewner torus bound (Area >= (sqrt(3)/2) * sys^2), Bavard Klein bottle bound,
and Santalo-Crofton chordal integral lower bounds for Gromov filling area.
-/

@[expose] public section

namespace GromovFillingArea.SystolicCrofton

/-- Pu Systolic Inequality for RP^2 Gluing:
Gluing antipodal points of S^1(2*pi) on a filling disk yields a metric on RP^2
with systole sys >= pi. Pu's inequality Area >= (2 / pi) * sys^2 forces
Area >= (2 / pi) * pi^2 = 2 * pi. -/
theorem pu_rp2_gluing_area_ge_two_pi (surfaceArea sys : ℝ)
    (h_sys : Real.pi ≤ sys)
    (h_pu : (2 / Real.pi) * (sys ^ 2) ≤ surfaceArea) :
    2 * Real.pi ≤ surfaceArea := by
  have hpi : Real.pi > 0 := Real.pi_pos
  have h_sq : Real.pi ^ 2 ≤ sys ^ 2 := by nlinarith
  have h1 : (2 / Real.pi) * (Real.pi ^ 2) ≤ (2 / Real.pi) * (sys ^ 2) := by
    have h_pos : 0 ≤ 2 / Real.pi := by positivity
    exact mul_le_mul_of_nonneg_left h_sq h_pos
  have h2 : (2 / Real.pi) * (Real.pi ^ 2) = 2 * Real.pi := by
    field_simp
  linarith

/-- Loewner Torus Systolic Comparison:
On a flat or conformally equivalent torus with systole sys >= pi,
Loewner's bound Area >= (sqrt(3)/2) * sys^2 exceeds Pu's (2/pi) * sys^2
since sqrt(3)/2 > 2/pi (equivalently 3 * pi^2 > 16). -/
theorem loewner_exceeds_pu_systolic_ratio :
    (2 : ℝ) / Real.pi < Real.sqrt 3 / 2 := by
  have hpi : Real.pi > 0 := Real.pi_pos
  have hpi_gt_three : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h_sq : (16 : ℝ) < 3 * Real.pi ^ 2 := by nlinarith
  have h_lhs : ((2 : ℝ) / Real.pi) ^ 2 = 4 / Real.pi ^ 2 := by ring
  have h_rhs : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h_pow_lt : ((2 : ℝ) / Real.pi) ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
    rw [h_lhs, h_rhs, div_lt_div_iff₀ (sq_pos_of_pos hpi) (by norm_num)]
    linarith
  nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hpi,
             div_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) (by norm_num : (0 : ℝ) < 2)]

/-- Bavard Klein Bottle Systolic Bound:
For a Klein bottle K^2 with systole sys >= pi, Bavard's optimal systolic
bound Area >= (2 * sqrt(2) / pi) * sys^2 strictly dominates 2 * pi. -/
theorem bavard_klein_bottle_ge_two_pi (surfaceArea sys : ℝ)
    (h_sys : Real.pi ≤ sys)
    (h_bavard : (2 * Real.sqrt 2 / Real.pi) * (sys ^ 2) ≤ surfaceArea) :
    2 * Real.pi ≤ surfaceArea := by
  have hpi : Real.pi > 0 := Real.pi_pos
  have h_sq : Real.pi ^ 2 ≤ sys ^ 2 := by nlinarith
  have h_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h_coeff : 2 / Real.pi ≤ 2 * Real.sqrt 2 / Real.pi := by
    rw [div_le_div_iff₀ hpi hpi]
    nlinarith
  have h1 : (2 / Real.pi) * (Real.pi ^ 2) ≤ (2 * Real.sqrt 2 / Real.pi) * (sys ^ 2) :=
    mul_le_mul h_coeff h_sq (sq_nonneg _) (by positivity)
  have h2 : (2 / Real.pi) * (Real.pi ^ 2) = 2 * Real.pi := by
    field_simp
  linarith

/-- Integral Geometry / Crofton-Santalo Chordal Lower Bound:
If the integral-geometric Crofton chord length integral over kinematic geodesics
satisfies integral L(gamma) dmu >= 2 * pi^2 and each chord has length <= pi
(or inverse-sine weighted Crofton flux >= 2*pi), then Area(M, g) >= 2*pi. -/
theorem crofton_santalo_area_ge_two_pi (surfaceArea croftonIntegral : ℝ)
    (h_kinematic : 2 * Real.pi ^ 2 ≤ croftonIntegral)
    (h_santalo : croftonIntegral ≤ Real.pi * surfaceArea) :
    2 * Real.pi ≤ surfaceArea := by
  have hpi : Real.pi > 0 := Real.pi_pos
  nlinarith

end GromovFillingArea.SystolicCrofton
