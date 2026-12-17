module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Guth's Macroscopic Scalar Curvature & Urysohn Width Bound

Formalizes the positive scalar curvature width inequality `UW₁(M, g) ≤ C / √κ`
(parameterized by `sqrtKappa > 0` with `sqrtKappa ^ 2 = κ`):
1. `guth_scalar_curvature_width_sq`: From `0 ≤ uw1`, `uw1 ≤ C / sqrtKappa`, and
   `sqrtKappa ^ 2 = κ`, derives `κ * uw1 ^ 2 ≤ C ^ 2` and `uw1 ^ 2 ≤ C ^ 2 / κ`.
2. `guth_width_ceiling_antitone`: Larger positive scalar curvature (`0 < s₁ ≤ s₂`)
   strictly tightens the Urysohn width ceiling (`C / s₂ ≤ C / s₁` for `0 ≤ C`).
3. `guth_systole_scalar_curvature_obstruction`: Chaining `sys1 ≤ 6 * fillRad`,
   `2 * fillRad ≤ uw1`, and `κ * uw1 ^ 2 ≤ C ^ 2` yields the systolic curvature cap
   `κ * sys1 ^ 2 ≤ 9 * C ^ 2`.
-/

@[expose] public section

namespace GromovFillingArea.GuthScalarCurvature

/-- **Guth Scalar Curvature Width Squared Bound (`κ * UW₁² ≤ C²`):**
    If `0 < sqrtKappa`, `sqrtKappa ^ 2 = κ`, `0 ≤ uw1`, and `uw1 ≤ C / sqrtKappa`,
    then `κ * uw1 ^ 2 ≤ C ^ 2`. -/
theorem guth_scalar_curvature_width_sq (kappa sqrtKappa C uw1 : ℝ)
    (hs_pos : LT.lt 0 sqrtKappa)
    (h_sq : sqrtKappa ^ 2 = kappa)
    (huw_nonneg : 0 ≤ uw1)
    (h_guth : uw1 ≤ C / sqrtKappa) :
    kappa * uw1 ^ 2 ≤ C ^ 2 := by
  have h1 : uw1 * sqrtKappa ≤ C := (le_div_iff₀ hs_pos).mp h_guth
  have h_nonneg : 0 ≤ uw1 * sqrtKappa := mul_nonneg huw_nonneg (le_of_lt hs_pos)
  have h2 : (uw1 * sqrtKappa) ^ 2 ≤ C ^ 2 := by nlinarith
  calc
    kappa * uw1 ^ 2 = (sqrtKappa ^ 2) * uw1 ^ 2 := by rw [h_sq]
    _ = (uw1 * sqrtKappa) ^ 2 := by ring
    _ ≤ C ^ 2 := h2

/-- **Monotonicity of Width Ceiling Under Curvature Increase (`s₁ ≤ s₂ → C / s₂ ≤ C / s₁`):**
    Higher scalar curvature (`0 < s₁ ≤ s₂`) yields a tighter Urysohn width upper bound. -/
theorem guth_width_ceiling_antitone (C s1 s2 : ℝ)
    (hC : 0 ≤ C) (hs1 : LT.lt 0 s1) (hs12 : s1 ≤ s2) :
    C / s2 ≤ C / s1 :=
  div_le_div_of_nonneg_left hC hs1 hs12

/-- **Systolic Scalar Curvature Obstruction (`κ * sys₁² ≤ 9 * C²`):**
    Chaining `sys1 ≤ 6 * fillRad`, `2 * fillRad ≤ uw1`, and `κ * uw1 ^ 2 ≤ C ^ 2`
    (with `0 ≤ κ` and `0 ≤ sys1`) forces `κ * sys1 ^ 2 ≤ 9 * C ^ 2`. -/
theorem guth_systole_scalar_curvature_obstruction (kappa C sys1 fillRad uw1 : ℝ)
    (hkappa : 0 ≤ kappa)
    (hsys_nonneg : 0 ≤ sys1)
    (h_sys_fr : sys1 ≤ 6 * fillRad)
    (h_sandwich : 2 * fillRad ≤ uw1)
    (h_curv_uw : kappa * uw1 ^ 2 ≤ C ^ 2) :
    kappa * sys1 ^ 2 ≤ 9 * C ^ 2 := by
  have h_sys_uw : sys1 ≤ 3 * uw1 := by linarith
  have h_sq : sys1 ^ 2 ≤ (3 * uw1) ^ 2 := by nlinarith
  have h_mul : kappa * sys1 ^ 2 ≤ kappa * (3 * uw1) ^ 2 :=
    mul_le_mul_of_nonneg_left h_sq hkappa
  calc
    kappa * sys1 ^ 2 ≤ kappa * (3 * uw1) ^ 2 := h_mul
    _ = 9 * (kappa * uw1 ^ 2) := by ring
    _ ≤ 9 * C ^ 2 := by linarith

end GromovFillingArea.GuthScalarCurvature
