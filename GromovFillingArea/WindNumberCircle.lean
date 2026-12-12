/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierCurveWinding
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Winding number of a round circle

For `a₀ ≠ 0` and `‖x‖ ≠ 1`, the circle `s ↦ a₀ e^{is}` winds once around `a₀ x` if `‖x‖ < 1`
and zero times if `‖x‖ > 1`.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace FourierJordan

theorem hasDerivAt_circle (a0 : ℂ) (s : ℝ) :
    HasDerivAt (fun s => a0 * ex 1 s) (a0 * (Complex.I * ex 1 s)) s := by
  have := (hasDerivAt_ex 1 s).const_mul a0
  simpa using this

theorem ex_one_eq_circleMap (s : ℝ) : ex 1 s = circleMap 0 1 s := by
  simp [ex, circleMap_zero]

theorem windNumber_circle_lt {a0 x : ℂ} (ha : a0 ≠ 0) (hx : ‖x‖ < 1) :
    windNumber (fun s => a0 * ex 1 s) (fun s => a0 * (Complex.I * ex 1 s)) (a0 * x) = 1 := by
  have hint : (∫ s in (0 : ℝ)..2 * Real.pi, a0 * (Complex.I * ex 1 s) / (a0 * ex 1 s - a0 * x))
      = ∮ z in C(0, 1), (z - x)⁻¹ := by
    unfold circleIntegral
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [deriv_circleMap, ← ex_one_eq_circleMap, smul_eq_mul]
    have hne : ex 1 s - x ≠ 0 := by
      intro h
      have : ‖ex 1 s‖ = ‖x‖ := by rw [sub_eq_zero.1 h]
      rw [norm_ex] at this
      linarith
    rw [show a0 * ex 1 s - a0 * x = a0 * (ex 1 s - x) by ring]
    field_simp
  unfold windNumber
  rw [hint, circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hx)]
  simp

theorem windNumber_circle_gt {a0 x : ℂ} (ha : a0 ≠ 0) (hx : 1 < ‖x‖) :
    windNumber (fun s => a0 * ex 1 s) (fun s => a0 * (Complex.I * ex 1 s)) (a0 * x) = 0 := by
  unfold windNumber
  rw [windInt_eq_zero (hasDerivAt_circle a0) (by unfold ex; fun_prop)
    (by simp only [ex_two_pi])]
  · simp
  · intro s _
    rw [norm_mul, norm_mul, norm_ex, mul_one]
    exact lt_mul_of_one_lt_right (norm_pos_iff.2 ha) hx

theorem abs_windNumber_circle_le {a0 x : ℂ} (ha : a0 ≠ 0) (hx : ‖x‖ ≠ 1) :
    |windNumber (fun s => a0 * ex 1 s) (fun s => a0 * (Complex.I * ex 1 s)) (a0 * x)| ≤ 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [windNumber_circle_lt ha h]; simp
  · rw [windNumber_circle_gt ha h]; simp

end FourierJordan
