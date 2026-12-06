/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierWindFubini
public import GromovFillingArea.FourierJordanCurve

/-!
# `shoelace_le` for the trigonometric curves (stage F)

The curve `s ↦ ∑ₖ aₖ e^{i mₖ s}` is `C¹` and `2π`-periodic, so
`signedArea ≤ ∫_ℂ |windNumber|` (`FourierWindFubini`).
-/

open MeasureTheory Set

@[expose] public section

noncomputable section

namespace FourierJordan

theorem hasDerivAt_ex (m : ℕ) (s : ℝ) :
    HasDerivAt (ex m) (((m : ℂ) * Complex.I) * ex m s) s := by
  have h1 : HasDerivAt (fun x : ℝ => ((m : ℂ) * (x : ℂ)) * Complex.I) ((m : ℂ) * Complex.I) s := by
    simpa using (((hasDerivAt_id s).ofReal_comp).const_mul (m : ℂ)).mul_const Complex.I
  have h2 := h1.cexp
  have hfun : ex m = fun x : ℝ => Complex.exp (((m : ℂ) * (x : ℂ)) * Complex.I) := by
    funext x; unfold ex; push_cast; rfl
  rw [hfun]
  refine h2.congr_deriv ?_
  simp only
  ring

theorem ex_two_pi (m : ℕ) : ex m (2 * Real.pi) = ex m 0 := by
  unfold ex
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [Complex.exp_eq_one_iff]
  exact ⟨m, by push_cast; ring⟩

theorem hasDerivAt_curve (a : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) (s : ℝ) :
    HasDerivAt (curve a m N) (dcurve a m N s) s := by
  unfold curve dcurve
  have := HasDerivAt.fun_sum (u := Finset.range N) (x := s)
    (A := fun k x => a k * ex (m k) x)
    (A' := fun k => a k * (((m k : ℂ) * Complex.I) * ex (m k) s))
    (fun k _ => (hasDerivAt_ex (m k) s).const_mul (a k))
  convert this using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem continuous_dcurve (a : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) : Continuous (dcurve a m N) := by
  unfold dcurve
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_ex _)

theorem curve_two_pi (a : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) :
    curve a m N (2 * Real.pi) = curve a m N 0 := by
  unfold curve
  exact Finset.sum_congr rfl fun k _ => by rw [ex_two_pi]

/-- The winding-number integral of the curve with coefficients `a`. -/
def curveArea (a : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∫ y, |windNumber (curve a m N) (dcurve a m N) y|

/-- **Shoelace area ≤ enclosed area (winding-number form).** -/
theorem signedArea_le_curveArea (a : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) :
    signedArea a m N ≤ curveArea a m N :=
  shoelace_le_integral_abs_windNumber (hasDerivAt_curve a m N) (continuous_dcurve a m N)
    (curve_two_pi a m N)

end FourierJordan

end

end
