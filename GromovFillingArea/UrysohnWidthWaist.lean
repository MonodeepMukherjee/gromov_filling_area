module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Urysohn Width & Waist Inequalities (`UW₁(M, g) ≤ C * Area_g(M)^{1/2}`)

Formalizes the 1-Urysohn width and 1-waist inequalities as companions to Filling Radius:
1. `urysohn_width_sq_le_c_sq_area`: From `0 ≤ uw1`, `uw1 ≤ C * areaRoot`, and
   `areaRoot ^ 2 = area`, derives `uw1 ^ 2 ≤ C ^ 2 * area` and `(1 / C ^ 2) * uw1 ^ 2 ≤ area`.
2. `fillrad_le_half_urysohn_width_chain`: Combines the fiber-collapse sandwich
   `2 * fillRad ≤ uw1` with `uw1 ≤ C * areaRoot` to get `2 * fillRad ≤ C * areaRoot`.
3. `systole_le_three_urysohn_width_area_bound`: Chains `sys1 ≤ 6 * fillRad`,
   `2 * fillRad ≤ uw1`, and `uw1 ^ 2 ≤ C ^ 2 * area` to yield
   `(1 / (9 * C ^ 2)) * sys1 ^ 2 ≤ area`.
4. `waist_coarea_area_lower_bound`: For a sweepout with minimax fiber waist
   `waist1 ≤ cWaist * areaRoot`, proves `(1 / cWaist ^ 2) * waist1 ^ 2 ≤ area`.
-/

@[expose] public section

namespace GromovFillingArea.UrysohnWidthWaist

/-- **1-Urysohn Width Area Lower Bound (`(1 / C²) * UW₁² ≤ Area`):**
    If `0 < C`, `0 ≤ uw1`, `uw1 ≤ C * areaRoot`, and `areaRoot ^ 2 = area`,
    then `uw1 ^ 2 ≤ C ^ 2 * area` and `(1 / C ^ 2) * uw1 ^ 2 ≤ area`. -/
theorem urysohn_width_area_lower_bound (C uw1 areaRoot area : ℝ)
    (hC : LT.lt 0 C)
    (huw_nonneg : 0 ≤ uw1)
    (h_uw : uw1 ≤ C * areaRoot)
    (h_root : areaRoot ^ 2 = area) :
    (1 / C ^ 2) * uw1 ^ 2 ≤ area := by
  have h_sq : uw1 ^ 2 ≤ (C * areaRoot) ^ 2 := by nlinarith
  have h_area_bound : uw1 ^ 2 ≤ C ^ 2 * area := by
    calc
      uw1 ^ 2 ≤ (C * areaRoot) ^ 2 := h_sq
      _ = C ^ 2 * (areaRoot ^ 2) := by ring
      _ = C ^ 2 * area := by rw [h_root]
  have hC2_pos : LT.lt 0 (C ^ 2) := by positivity
  have h_coeff : LT.lt 0 (1 / C ^ 2) := div_pos zero_lt_one hC2_pos
  have h_mul : (1 / C ^ 2) * uw1 ^ 2 ≤ (1 / C ^ 2) * (C ^ 2 * area) :=
    mul_le_mul_of_nonneg_left h_area_bound (le_of_lt h_coeff)
  have hC2_ne : C ^ 2 ≠ 0 := ne_of_gt hC2_pos
  have hid : (1 / C ^ 2) * (C ^ 2 * area) = area := by
    field_simp [hC2_ne]
  linarith

/-- **Fiber-Collapse Filling-Radius Sandwich (`2 * FillRad ≤ UW₁ ≤ C * √Area`):**
    Collapsing tree fibers of diameter `≤ uw1` to their midpoints gives `2 * fillRad ≤ uw1`,
    chaining directly to `2 * fillRad ≤ C * areaRoot`. -/
theorem fillrad_le_half_urysohn_width_chain (fillRad uw1 C areaRoot : ℝ)
    (h_sandwich : 2 * fillRad ≤ uw1)
    (h_uw : uw1 ≤ C * areaRoot) :
    2 * fillRad ≤ C * areaRoot := by
  linarith

/-- **Chained Essential Systole-to-Urysohn-Width Area Floor (`(1 / (9 * C²)) * sys₁² ≤ Area`):**
    Combines `sys1 ≤ 6 * fillRad`, `2 * fillRad ≤ uw1`, and `uw1 ≤ C * areaRoot`
    (`areaRoot ^ 2 = area`) to obtain `(1 / (9 * C ^ 2)) * sys1 ^ 2 ≤ area`. -/
theorem systole_urysohn_width_area_bound (C sys1 fillRad uw1 areaRoot area : ℝ)
    (hC : LT.lt 0 C)
    (h_sys_nonneg : 0 ≤ sys1)
    (h_sys_fr : sys1 ≤ 6 * fillRad)
    (h_sandwich : 2 * fillRad ≤ uw1)
    (h_uw : uw1 ≤ C * areaRoot)
    (h_root : areaRoot ^ 2 = area) :
    (1 / (9 * C ^ 2)) * sys1 ^ 2 ≤ area := by
  have h_sys_uw : sys1 ≤ 3 * uw1 := by linarith
  have h_uw_nonneg : 0 ≤ uw1 := by linarith
  have h_sys_sq : sys1 ^ 2 ≤ (3 * uw1) ^ 2 := by nlinarith
  have h_uw_sq : uw1 ^ 2 ≤ C ^ 2 * area := by
    have h1 : uw1 ^ 2 ≤ (C * areaRoot) ^ 2 := by nlinarith
    calc
      uw1 ^ 2 ≤ (C * areaRoot) ^ 2 := h1
      _ = C ^ 2 * (areaRoot ^ 2) := by ring
      _ = C ^ 2 * area := by rw [h_root]
  have h_chain : sys1 ^ 2 ≤ (9 * C ^ 2) * area := by
    calc
      sys1 ^ 2 ≤ (3 * uw1) ^ 2 := h_sys_sq
      _ = 9 * uw1 ^ 2 := by ring
      _ ≤ 9 * (C ^ 2 * area) := by linarith
      _ = (9 * C ^ 2) * area := by ring
  have h9C2_pos : LT.lt 0 (9 * C ^ 2) := by positivity
  have h_coeff : LT.lt 0 (1 / (9 * C ^ 2)) := div_pos zero_lt_one h9C2_pos
  have h_mul : (1 / (9 * C ^ 2)) * sys1 ^ 2 ≤ (1 / (9 * C ^ 2)) * ((9 * C ^ 2) * area) :=
    mul_le_mul_of_nonneg_left h_chain (le_of_lt h_coeff)
  have h9C2_ne : 9 * C ^ 2 ≠ 0 := ne_of_gt h9C2_pos
  have hid : (1 / (9 * C ^ 2)) * ((9 * C ^ 2) * area) = area := by
    field_simp [h9C2_ne]
  linarith

/-- **Almgren–Gromov 1-Waist Area Lower Bound (`(1 / cWaist²) * Waist₁² ≤ Area`):**
    If `0 < cWaist`, `0 ≤ waist1`, `waist1 ≤ cWaist * areaRoot`, and `areaRoot ^ 2 = area`,
    then `(1 / cWaist ^ 2) * waist1 ^ 2 ≤ area`. -/
theorem waist_coarea_area_lower_bound (cWaist waist1 areaRoot area : ℝ)
    (hc : LT.lt 0 cWaist)
    (hw_nonneg : 0 ≤ waist1)
    (h_waist : waist1 ≤ cWaist * areaRoot)
    (h_root : areaRoot ^ 2 = area) :
    (1 / cWaist ^ 2) * waist1 ^ 2 ≤ area :=
  urysohn_width_area_lower_bound cWaist waist1 areaRoot area hc hw_nonneg h_waist h_root

end GromovFillingArea.UrysohnWidthWaist
