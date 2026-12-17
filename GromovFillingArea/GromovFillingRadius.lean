module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gromov's Filling Radius Bound & Essential Systole Inequality

Formalizes Gromov's filling radius volume bound `FillRad(M, g)^n ≤ c_n^n * Vol(M, g)`
and its fundamental link to the 1-systole `sys₁(M, g) ≤ 6 * FillRad(M, g)`:
1. `gromov_fillrad_pow_n_le_vol`: From `0 ≤ FillRad` and `FillRad ≤ c_n * volRoot`
   (where `volRoot ^ n = vol`), derives `FillRad ^ n ≤ c_n ^ n * vol`.
2. `gromov_systole_le_six_fillrad_vol_2d`: In dimension `n = 2`, combining
   `0 ≤ sys1`, `sys1 ≤ 6 * FillRad`, and `FillRad ^ 2 ≤ c_2 ^ 2 * area` yields
   `sys1 ^ 2 ≤ 36 * c_2 ^ 2 * area`.
3. `gromov_essential_area_lower_bound_2d`: Rearranges the chained 2D bound into the
   explicit area floor `(1 / (36 * c_2 ^ 2)) * sys1 ^ 2 ≤ area`.
4. `gromov_systole_le_six_fillrad_vol_nd`: General `n`-dimensional chained inequality
   `sys1 ^ n ≤ (6 * c_n) ^ n * vol`.
-/

@[expose] public section

namespace GromovFillingArea.GromovFillingRadius

/-- **Gromov's `n`-Dimensional Filling Radius Volume Bound (`FillRad^n ≤ c_n^n * Vol`):**
    If `0 ≤ fillRad`, `fillRad ≤ c_n * volRoot`, and `volRoot ^ n = vol`,
    then `fillRad ^ n ≤ c_n ^ n * vol`. -/
theorem gromov_fillrad_pow_n_le_vol (fillRad c_n volRoot vol : ℝ) (n : ℕ)
    (h_fr_nonneg : 0 ≤ fillRad)
    (h_gromov : fillRad ≤ c_n * volRoot)
    (h_root : volRoot ^ n = vol) :
    fillRad ^ n ≤ c_n ^ n * vol := by
  have h_pow : fillRad ^ n ≤ (c_n * volRoot) ^ n :=
    pow_le_pow_left₀ h_fr_nonneg h_gromov n
  rw [mul_pow, h_root] at h_pow
  exact h_pow

/-- **2D Systole-to-Filling-Radius Chained Bound (`sys₁² ≤ 36 * c₂² * Area`):**
    Combines Gromov's essential manifold inequality `sys₁ ≤ 6 * FillRad` with
    `FillRad² ≤ c₂² * Area` to yield `sys₁² ≤ 36 * c₂² * Area`. -/
theorem gromov_systole_sq_le_36_c2_sq_area (sys1 fillRad c2 area : ℝ)
    (h_sys_nonneg : 0 ≤ sys1)
    (h_sys_fr : sys1 ≤ 6 * fillRad)
    (h_fr_area : fillRad ^ 2 ≤ c2 ^ 2 * area) :
    sys1 ^ 2 ≤ 36 * c2 ^ 2 * area := by
  have h1 : sys1 ^ 2 ≤ (6 * fillRad) ^ 2 := by nlinarith
  have h2 : (6 * fillRad) ^ 2 = 36 * fillRad ^ 2 := by ring
  linarith

/-- **Explicit 2D Area Lower Bound from Filling Radius (`(1 / (36 * c₂²)) * sys₁² ≤ Area`):**
    Whenever `0 < c2`, `0 ≤ sys1`, `sys1 ≤ 6 * fillRad`, and `fillRad² ≤ c2² * area`,
    we obtain `(1 / (36 * c2 ^ 2)) * sys1 ^ 2 ≤ area`. -/
theorem gromov_essential_area_lower_bound_2d (sys1 fillRad c2 area : ℝ)
    (hc2 : LT.lt 0 c2)
    (h_sys_nonneg : 0 ≤ sys1)
    (h_sys_fr : sys1 ≤ 6 * fillRad)
    (h_fr_area : fillRad ^ 2 ≤ c2 ^ 2 * area) :
    (1 / (36 * c2 ^ 2)) * sys1 ^ 2 ≤ area := by
  have h_chain := gromov_systole_sq_le_36_c2_sq_area sys1 fillRad c2 area h_sys_nonneg h_sys_fr h_fr_area
  have h_den_pos : LT.lt 0 (36 * c2 ^ 2) := by positivity
  have h_coeff_pos : LT.lt 0 (1 / (36 * c2 ^ 2)) := div_pos zero_lt_one h_den_pos
  have h_mul :
      (1 / (36 * c2 ^ 2)) * sys1 ^ 2 ≤
        (1 / (36 * c2 ^ 2)) * (36 * c2 ^ 2 * area) :=
    mul_le_mul_of_nonneg_left h_chain (le_of_lt h_coeff_pos)
  have h_ne : 36 * c2 ^ 2 ≠ 0 := ne_of_gt h_den_pos
  have hid : (1 / (36 * c2 ^ 2)) * (36 * c2 ^ 2 * area) = area := by
    field_simp [h_ne]
  linarith

/-- **General `n`-Dimensional Chained Systole-Volume Bound (`sys₁^n ≤ (6 * c_n)^n * Vol`):**
    If `0 ≤ sys1`, `sys1 ≤ 6 * fillRad`, `fillRad ≤ c_n * volRoot`, and `volRoot ^ n = vol`,
    then `sys1 ^ n ≤ (6 * c_n) ^ n * vol`. -/
theorem gromov_systole_pow_n_le_vol (sys1 fillRad c_n volRoot vol : ℝ) (n : ℕ)
    (h_sys_nonneg : 0 ≤ sys1)
    (h_sys_fr : sys1 ≤ 6 * fillRad)
    (h_gromov : fillRad ≤ c_n * volRoot)
    (h_root : volRoot ^ n = vol) :
    sys1 ^ n ≤ (6 * c_n) ^ n * vol := by
  have h_chain : sys1 ≤ (6 * c_n) * volRoot := by linarith
  have h_pow : sys1 ^ n ≤ ((6 * c_n) * volRoot) ^ n :=
    pow_le_pow_left₀ h_sys_nonneg h_chain n
  rw [mul_pow, h_root] at h_pow
  exact h_pow

end GromovFillingArea.GromovFillingRadius
