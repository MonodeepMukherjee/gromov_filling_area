module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Surgery 8: Cheeger Isoperimetric Bottleneck Cut
Formalizes excising an isolated handle lobe with Cheeger bound `L / h₀ ≤ lobeArea`
and gluing a cap of area `L² / (4 * π)` whenever `L ≤ 4 * π / h₀`.
-/

@[expose] public section

namespace GromovFillingArea.Surgery8CheegerBottleneck

theorem surgery8_cheeger_bottleneck (piVal L h0 lobeArea areaBefore : ℝ)
    (hpi : LT.lt 0 piVal) (hh0 : LT.lt 0 h0) (hL : 0 ≤ L)
    (h_len : L ≤ 4 * piVal / h0)
    (h_cheeger : L / h0 ≤ lobeArea)
    (h_ind : 2 * piVal ≤ areaBefore - lobeArea + L ^ 2 / (4 * piVal)) :
    2 * piVal ≤ areaBefore := by
  have h1 : L * h0 ≤ 4 * piVal := (le_div_iff₀ hh0).mp h_len
  have h4pi : LT.lt 0 (4 * piVal) := by linarith
  have h2 : L ^ 2 ≤ (L / h0) * (4 * piVal) := by
    have hmul : L * (L * h0) ≤ L * (4 * piVal) := mul_le_mul_of_nonneg_left h1 hL
    have hne : h0 ≠ 0 := ne_of_gt hh0
    have hid : (L / h0) * (4 * piVal) * h0 = L * (4 * piVal) := by field_simp [hne]
    nlinarith [sq L]
  have hcap : L ^ 2 / (4 * piVal) ≤ L / h0 := (div_le_iff₀ h4pi).mpr h2
  linarith

end GromovFillingArea.Surgery8CheegerBottleneck
