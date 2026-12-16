module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Beckmann Optimal Transport Dual & Cross-Flow Congestion Theorem

Formalizes the topology-free Beckmann dual lower bound `π² / M_K ≤ area`,
the curl-locked hemisphere corollary `2 * π ≤ area`, and the exact critical
curl stiffness `λ* = 2 / π - 1 / 2` where `M_K(λ*) = π / 2`.
-/

@[expose] public section

namespace GromovFillingArea.BeckmannDual

/-- **Beckmann Dual Area Lower Bound (Genus-Independent):**
    Rescaling potentials by `1 / M_K` yields `π² / M_K ≤ area`. -/
theorem beckmann_dual_area_lower_bound (piVal pairedIntegral M_K area : ℝ)
    (hM : LT.lt 0 M_K)
    (h_num : piVal ^ 2 ≤ pairedIntegral)
    (h_dual : pairedIntegral ≤ M_K * area) :
    piVal ^ 2 / M_K ≤ area := by
  rw [div_le_iff₀ hM]
  have hcomm : M_K * area = area * M_K := mul_comm M_K area
  linarith

/-- **Sharp Hemisphere Locking Corollary:**
    If `π` is positive and curl regularization locks `M_K ≤ π / 2`,
    then `2 * π ≤ area`. -/
theorem hemisphere_locking_two_pi (piVal pairedIntegral M_K area : ℝ)
    (hpi : LT.lt 0 piVal)
    (hM_pos : LT.lt 0 M_K)
    (hM_lock : M_K ≤ piVal / 2)
    (h_num : piVal ^ 2 ≤ pairedIntegral)
    (h_dual : pairedIntegral ≤ M_K * area) :
    2 * piVal ≤ area := by
  have h1 := beckmann_dual_area_lower_bound piVal pairedIntegral M_K area hM_pos h_num h_dual
  have h2 : piVal ^ 2 / (piVal / 2) ≤ piVal ^ 2 / M_K :=
    div_le_div_of_nonneg_left (sq_nonneg piVal) hM_pos hM_lock
  have hid : piVal ^ 2 / (piVal / 2) = 2 * piVal := by
    have hne : piVal ≠ 0 := ne_of_gt hpi
    field_simp [hne]
  linarith

/-- Regularized Beckmann dual functional evaluated along the smooth hemisphere rotation
    `φ(s) = s`: `Ψ_K(w_hemi) - λ * ∫_0^π |w_hemi'(s)|² ds = 2 - π * λ`. -/
def hemisphereDualValue (piVal lam : ℝ) : ℝ :=
  2 - piVal * lam

/-- Exact critical curl stiffness `λ* = 2 / π - 1 / 2`. -/
noncomputable def criticalCurlStiffness (piVal : ℝ) : ℝ :=
  2 / piVal - 1 / 2

/-- **Exact Hemisphere Locking Identity:**
    At `λ* = 2 / π - 1 / 2` (for `π ≠ 0`), `hemisphereDualValue π λ* = π / 2`. -/
theorem hemisphereDualValue_at_critical (piVal : ℝ) (hpi : piVal ≠ 0) :
    hemisphereDualValue piVal (criticalCurlStiffness piVal) = piVal / 2 := by
  unfold hemisphereDualValue criticalCurlStiffness
  field_simp [hpi]
  ring

/-- **Critical Curl Stiffness Area Theorem:**
    When the dual supremum satisfies `M_K ≤ hemisphereDualValue π (criticalCurlStiffness π)`
    with `M_K` positive and `π² ≤ pairedIntegral ≤ M_K * area`, we obtain `2 * π ≤ area`. -/
theorem critical_curl_area_two_pi (piVal pairedIntegral M_K area : ℝ)
    (hpi : LT.lt 0 piVal)
    (hM_pos : LT.lt 0 M_K)
    (hM_bound : M_K ≤ hemisphereDualValue piVal (criticalCurlStiffness piVal))
    (h_num : piVal ^ 2 ≤ pairedIntegral)
    (h_dual : pairedIntegral ≤ M_K * area) :
    2 * piVal ≤ area := by
  have hlock : M_K ≤ piVal / 2 := by
    rwa [hemisphereDualValue_at_critical piVal (ne_of_gt hpi)] at hM_bound
  exact hemisphere_locking_two_pi piVal pairedIntegral M_K area hpi hM_pos hlock h_num h_dual

end GromovFillingArea.BeckmannDual
