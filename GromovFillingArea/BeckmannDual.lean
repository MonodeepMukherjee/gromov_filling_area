module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Beckmann Optimal Transport Dual & Cross-Flow Congestion Theorem
Formalizes the genus-independent Beckmann dual lower bound `π² / M_K ≤ area` and the
curl-locked hemisphere corollary `2 * π ≤ area` when `M_K ≤ π / 2`.
-/

@[expose] public section

namespace GromovFillingArea.BeckmannDual

theorem beckmann_dual_area_lower_bound (piVal pairedIntegral M_K area : ℝ)
    (hM : 0 < M_K) (h_num : piVal ^ 2 ≤ pairedIntegral) (h_dual : pairedIntegral ≤ M_K * area) :
    piVal ^ 2 / M_K ≤ area := by
  rw [div_le_iff₀ hM]
  linarith [mul_comm M_K area]

theorem hemisphere_locking_two_pi (piVal pairedIntegral M_K area : ℝ)
    (hpi : 0 < piVal) (hM_pos : 0 < M_K) (hM_lock : M_K ≤ piVal / 2)
    (h_num : piVal ^ 2 ≤ pairedIntegral) (h_dual : pairedIntegral ≤ M_K * area) :
    2 * piVal ≤ area := by
  have h1 := beckmann_dual_area_lower_bound piVal pairedIntegral M_K area hM_pos h_num h_dual
  have h2 : piVal ^ 2 / (piVal / 2) ≤ piVal ^ 2 / M_K :=
    div_le_div_of_nonneg_left (sq_nonneg piVal) hM_pos hM_lock
  have hid : piVal ^ 2 / (piVal / 2) = 2 * piVal := by
    have hne : piVal ≠ 0 := ne_of_gt hpi
    field_simp [hne]
  linarith

end GromovFillingArea.BeckmannDual
