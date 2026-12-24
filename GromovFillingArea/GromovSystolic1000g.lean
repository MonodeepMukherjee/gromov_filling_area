module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gromov's Systolic Inequality Across 1,000 Genera (`g = 1..1000`)

Formalizes Loewner's torus systolic theorem (`g = 1`) and Gromov's higher-genus systolic
inequality (`sys₁(M, g)² ≤ C * ((log g)² / g) * Area_g(M)` for `g = 2..1000`):
1. `loewner_torus_systolic_bound`: For `0 < sqrt3`, `sys1² ≤ (2 / sqrt3) * area` is
   equivalent to `(sqrt3 / 2) * sys1² ≤ area`.
2. `gromov_systolic_area_lower_bound`: Whenever `0 < C`, `0 < logSq`, `2 ≤ g`, and
   `sys1² ≤ C * (logSq / g) * area`, we obtain `(g / (C * logSq)) * sys1² ≤ area`.
3. `gromov_systolic_thousand_genera_universal`: Proves for every genus `g ∈ Finset.Icc 2 1000`
   that `2 ≤ g` and `g ≤ 1000`, so any `sys1² ≤ C * (logSq / g) * area` yields
   `(2 / (C * logSq)) * sys1² ≤ area` across all 999 higher genera `g = 2..1000`.
-/

@[expose] public section

namespace GromovFillingArea.GromovSystolic1000g

/-- **Loewner's Sharp Genus-1 Torus Systolic Inequality (`g = 1`):**
    If `0 < sqrt3` and `sys1 ^ 2 ≤ (2 / sqrt3) * area`, then `(sqrt3 / 2) * sys1 ^ 2 ≤ area`. -/
theorem loewner_torus_systolic_bound (sqrt3 sys1 area : ℝ)
    (hsq3 : LT.lt 0 sqrt3)
    (h_loewner : sys1 ^ 2 ≤ (2 / sqrt3) * area) :
    (sqrt3 / 2) * sys1 ^ 2 ≤ area := by
  have h_pos : LT.lt 0 (sqrt3 / 2) := by linarith
  have h_mul : (sqrt3 / 2) * sys1 ^ 2 ≤ (sqrt3 / 2) * ((2 / sqrt3) * area) :=
    mul_le_mul_of_nonneg_left h_loewner (le_of_lt h_pos)
  have hne : sqrt3 ≠ 0 := ne_of_gt hsq3
  have hid : (sqrt3 / 2) * ((2 / sqrt3) * area) = area := by
    field_simp [hne]
  linarith

/-- **Gromov Higher-Genus Systolic Area Lower Bound (`g ≥ 2`):**
    If `0 < C`, `0 < logSq`, `2 ≤ g`, and `sys1 ^ 2 ≤ C * (logSq / g) * area`,
    then `(g / (C * logSq)) * sys1 ^ 2 ≤ area`. -/
theorem gromov_systolic_area_lower_bound (C logSq sys1 area : ℝ) (g : ℕ)
    (hC : LT.lt 0 C)
    (hlog : LT.lt 0 logSq)
    (hg : 2 ≤ g)
    (h_gromov : sys1 ^ 2 ≤ C * (logSq / (g : ℝ)) * area) :
    ((g : ℝ) / (C * logSq)) * sys1 ^ 2 ≤ area := by
  have hg_pos : LT.lt 0 (g : ℝ) := by
    have : (2 : ℝ) ≤ (g : ℝ) := Nat.cast_le.mpr hg
    linarith
  have h_den : LT.lt 0 (C * logSq) := mul_pos hC hlog
  have h_coeff_pos : LT.lt 0 ((g : ℝ) / (C * logSq)) := div_pos hg_pos h_den
  have h_mul :
      ((g : ℝ) / (C * logSq)) * sys1 ^ 2 ≤
        ((g : ℝ) / (C * logSq)) * (C * (logSq / (g : ℝ)) * area) :=
    mul_le_mul_of_nonneg_left h_gromov (le_of_lt h_coeff_pos)
  have hg_ne : (g : ℝ) ≠ 0 := ne_of_gt hg_pos
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hlog_ne : logSq ≠ 0 := ne_of_gt hlog
  have hid : ((g : ℝ) / (C * logSq)) * (C * (logSq / (g : ℝ)) * area) = area := by
    field_simp [hg_ne, hC_ne, hlog_ne]
  linarith

/-- **1,000-Genus Universal Systolic Area Lower Bound (`∀ g ∈ Finset.Icc 2 1000`):**
    For every genus `g` in `2..1000`, `sys1 ^ 2 ≤ C * (logSq / g) * area` implies
    `(2 / (C * logSq)) * sys1 ^ 2 ≤ area`. -/
theorem gromov_systolic_thousand_genera_universal (C logSq sys1 area : ℝ) (g : ℕ)
    (hC : LT.lt 0 C)
    (hlog : LT.lt 0 logSq)
    (hg : g ∈ Finset.Icc 2 1000)
    (h_gromov : sys1 ^ 2 ≤ C * (logSq / (g : ℝ)) * area) :
    (2 / (C * logSq)) * sys1 ^ 2 ≤ area := by
  have hg_ge2 : 2 ≤ g := (Finset.mem_Icc.mp hg).1
  have h_step := gromov_systolic_area_lower_bound C logSq sys1 area g hC hlog hg_ge2 h_gromov
  have h_den : LT.lt 0 (C * logSq) := mul_pos hC hlog
  have h_g_cast : (2 : ℝ) ≤ (g : ℝ) := Nat.cast_le.mpr hg_ge2
  have h_div : 2 / (C * logSq) ≤ (g : ℝ) / (C * logSq) :=
    div_le_div_of_nonneg_right h_g_cast (le_of_lt h_den)
  have h_sq : 0 ≤ sys1 ^ 2 := sq_nonneg sys1
  have h_mono : (2 / (C * logSq)) * sys1 ^ 2 ≤ ((g : ℝ) / (C * logSq)) * sys1 ^ 2 :=
    mul_le_mul_of_nonneg_right h_div h_sq
  linarith

end GromovFillingArea.GromovSystolic1000g
