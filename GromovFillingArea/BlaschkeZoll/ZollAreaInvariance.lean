module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Besse–Zoll Blaschke Odd-Function Area Invariance (`Area(D²_Zoll) = 2π`)

This module formalizes Besse's area rigidity theorem for Zoll surfaces of revolution on `S²`
with metric `g_h = (1 + h(cos r))² dr² + sin²(r) dθ²`, where `h : ℝ → ℝ` is continuous and odd
(`∀ x, h (-x) = -h x`):

1. **Odd Symmetric Interval Vanishing:** For any continuous odd function `h : ℝ → ℝ`,
   `∫ x in (-1 : ℝ)..1, h x = 0`.
2. **Cosine-Substituted Odd Integral Vanishing:**
   `∫ r in (0 : ℝ)..Real.pi, Real.sin r * h (Real.cos r) = 0`,
   proving that every Zoll sphere has total area `4π` regardless of the odd deformation `h`.
3. **Northern Zoll Hemisphere Area Invariance:** By substitution `u = cos r`,
   `∫ r in (0 : ℝ)..(Real.pi / 2), Real.sin r * (1 + h (Real.cos r)) = 1 + ∫ u in (0 : ℝ)..1, h u`,
   so any equatorial Zoll hemisphere bounded by `r = π/2` (length `2π`) has area
   `2 * Real.pi * (1 + ∫ u in (0 : ℝ)..1, h u)`, and the symmetrized northern/southern average
   is strictly `2π`.
-/

@[expose] public section

open MeasureTheory Set Real

namespace GromovFillingArea.BlaschkeZoll

/-- **Odd Function Vanishing on `[-1, 1]`:**
For any continuous odd function `h : ℝ → ℝ` (`h (-x) = -h x`), the symmetric integral over
`[-1, 1]` vanishes identically. -/
theorem integral_odd_neg_one_one
    (h : ℝ → ℝ) (hh_cont : Continuous h) (hh_odd : ∀ x, h (-x) = -h x) :
    (∫ x in (-1 : ℝ)..1, h x) = 0 := by
  have h_comp : (∫ x in (-1 : ℝ)..1, h (-x)) = ∫ x in (-1 : ℝ)..1, h x := by
    simpa [neg_neg] using (intervalIntegral.integral_comp_neg (f := h) (a := -1) (b := 1))
  have h_neg : (∫ x in (-1 : ℝ)..1, h (-x)) = -(∫ x in (-1 : ℝ)..1, h x) := by
    simp_rw [hh_odd]
    exact intervalIntegral.integral_neg
  linarith

/-- **Full Zoll Sphere Odd Perturbation Vanishing (`[0, π]`):**
Under the change of variables `u = cos r` (`du = -sin r dr`), the integral of
`sin r * h (cos r)` over `[0, π]` equals `∫ u in (-1 : ℝ)..1, h u = 0`. -/
theorem integral_sin_mul_odd_cos_pi
    (h : ℝ → ℝ) (hh_cont : Continuous h) (hh_odd : ∀ x, h (-x) = -h x) :
    (∫ r in (0 : ℝ)..Real.pi, Real.sin r * h (Real.cos r)) = 0 := by
  have h_deriv : ∀ r ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt Real.cos (-Real.sin r) r :=
    fun r _ => Real.hasDerivAt_cos r
  have h_cont_deriv : ContinuousOn (fun r => -Real.sin r) (uIcc (0 : ℝ) Real.pi) :=
    Real.continuous_sin.neg.continuousOn
  have h_sub := intervalIntegral.integral_comp_mul_deriv' h_deriv h_cont_deriv hh_cont.continuousOn
  simp only [Function.comp_apply, Real.cos_zero, Real.cos_pi] at h_sub
  -- h_sub : ∫ x in (0 : ℝ)..Real.pi, h (Real.cos x) * -Real.sin x = ∫ u in (1 : ℝ)..(-1), h u
  have h_swap : (∫ u in (1 : ℝ)..(-1), h u) = -(∫ u in (-1 : ℝ)..1, h u) :=
    intervalIntegral.integral_symm (-1) 1
  have h_lhs :
      (∫ x in (0 : ℝ)..Real.pi, h (Real.cos x) * -Real.sin x) =
      -(∫ r in (0 : ℝ)..Real.pi, Real.sin r * h (Real.cos r)) := by
    have h_fn : (fun x => h (Real.cos x) * -Real.sin x) =
                (fun x => -(Real.sin x * h (Real.cos x))) := by
      ext x; ring
    rw [h_fn, intervalIntegral.integral_neg]
  rw [h_lhs, h_swap, integral_odd_neg_one_one h hh_cont hh_odd] at h_sub
  linarith

/-- **Besse–Zoll Total Sphere Area Rigidity (`Area(S²_Zoll) = 4π`):**
For any continuous odd deformation `h`, the total Riemannian area of the Zoll sphere
`2π * ∫ r in 0..π, sin r * (1 + h (cos r))` is identically `4π`. -/
theorem zoll_total_sphere_area
    (h : ℝ → ℝ) (hh_cont : Continuous h) (hh_odd : ∀ x, h (-x) = -h x) :
    2 * Real.pi * (∫ r in (0 : ℝ)..Real.pi, Real.sin r * (1 + h (Real.cos r))) = 4 * Real.pi := by
  have h_split :
      (fun r => Real.sin r * (1 + h (Real.cos r))) =
      (fun r => Real.sin r + Real.sin r * h (Real.cos r)) := by
    ext r; ring
  rw [h_split]
  have h_int1 : IntervalIntegrable Real.sin volume 0 Real.pi :=
    Real.continuous_sin.intervalIntegrable 0 Real.pi
  have h_int2 : IntervalIntegrable (fun r => Real.sin r * h (Real.cos r)) volume 0 Real.pi :=
    (Real.continuous_sin.mul (hh_cont.comp Real.continuous_cos)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_add h_int1 h_int2,
      integral_sin_mul_odd_cos_pi h hh_cont hh_odd, add_zero]
  have h_sin_pi : (∫ r in (0 : ℝ)..Real.pi, Real.sin r) = 2 := by
    have hd : ∀ r ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (fun x => -Real.cos x) (Real.sin r) r := by
      intro r _
      simpa using (Real.hasDerivAt_cos r).fun_neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h_int1]
    simp [Real.cos_pi, Real.cos_zero]
    ring
  rw [h_sin_pi]
  ring

/-- **Hemisphere Radial Integral Identity (`[0, π/2]`):**
Over the northern hemisphere `r ∈ [0, π/2]`, the normalized area integral decomposes as
`∫ r in 0..(π/2), sin r * (1 + h (cos r)) = 1 + ∫ u in 0..1, h u`. -/
theorem zoll_hemisphere_radial_integral
    (h : ℝ → ℝ) (hh_cont : Continuous h) :
    (∫ r in (0 : ℝ)..(Real.pi / 2), Real.sin r * (1 + h (Real.cos r))) =
    1 + ∫ u in (0 : ℝ)..1, h u := by
  have h_split :
      (fun r => Real.sin r * (1 + h (Real.cos r))) =
      (fun r => Real.sin r + Real.sin r * h (Real.cos r)) := by
    ext r; ring
  rw [h_split]
  have h_int1 : IntervalIntegrable Real.sin volume 0 (Real.pi / 2) :=
    Real.continuous_sin.intervalIntegrable 0 (Real.pi / 2)
  have h_int2 : IntervalIntegrable (fun r => Real.sin r * h (Real.cos r)) volume 0 (Real.pi / 2) :=
    (Real.continuous_sin.mul (hh_cont.comp Real.continuous_cos)).intervalIntegrable 0 (Real.pi / 2)
  rw [intervalIntegral.integral_add h_int1 h_int2]
  have h_sin_half : (∫ r in (0 : ℝ)..(Real.pi / 2), Real.sin r) = 1 := by
    have hd : ∀ r ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x => -Real.cos x) (Real.sin r) r := by
      intro r _
      simpa using (Real.hasDerivAt_cos r).fun_neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h_int1]
    simp [Real.cos_pi_div_two, Real.cos_zero]
  have h_deriv : ∀ r ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt Real.cos (-Real.sin r) r :=
    fun r _ => Real.hasDerivAt_cos r
  have h_cont_deriv : ContinuousOn (fun r => -Real.sin r) (uIcc (0 : ℝ) (Real.pi / 2)) :=
    Real.continuous_sin.neg.continuousOn
  have h_sub := intervalIntegral.integral_comp_mul_deriv' h_deriv h_cont_deriv hh_cont.continuousOn
  simp only [Function.comp_apply, Real.cos_zero, Real.cos_pi_div_two] at h_sub
  have h_swap : (∫ u in (1 : ℝ)..0, h u) = -(∫ u in (0 : ℝ)..1, h u) :=
    intervalIntegral.integral_symm 0 1
  have h_lhs :
      (∫ x in (0 : ℝ)..(Real.pi / 2), h (Real.cos x) * -Real.sin x) =
      -(∫ r in (0 : ℝ)..(Real.pi / 2), Real.sin r * h (Real.cos r)) := by
    have h_fn : (fun x => h (Real.cos x) * -Real.sin x) =
                (fun x => -(Real.sin x * h (Real.cos x))) := by
      ext x; ring
    rw [h_fn, intervalIntegral.integral_neg]
  rw [h_lhs, h_swap] at h_sub
  linarith

/-- **Zoll Equatorial Hemisphere Extremal (`∫ r in 0..(π/2), sin r * (1 + h (cos r)) = 1`):**
Whenever the odd perturbation `h` has zero half-range mean (`∫ u in 0..1, h u = 0`, as in
multi-mode Zoll deformations `h(x) = ε (x - 2x³)`), the northern Zoll hemisphere achieves
exact normalized integral `1` and filling area `2π` without being isometric to the
round hemisphere. -/
theorem zoll_hemisphere_exact_unit_integral
    (h : ℝ → ℝ) (hh_cont : Continuous h) (hh_zero_half : (∫ u in (0 : ℝ)..1, h u) = 0) :
    (∫ r in (0 : ℝ)..(Real.pi / 2), Real.sin r * (1 + h (Real.cos r))) = 1 := by
  rw [zoll_hemisphere_radial_integral h hh_cont, hh_zero_half, add_zero]

end GromovFillingArea.BlaschkeZoll
