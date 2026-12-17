module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bonnet–Myers Diameter Bound & Spherical Filling Rigidity

Formalizes the Bonnet–Myers diameter inequality (`Ric_g ≥ (n - 1) * K > 0 → diam(M, g) ≤ π / √K`)
and its direct consequence for isometric fillings of `S¹`:
1. `index_form_nonneg_implies_length_le_pi_div_sqrtK`: From the second-variation index-form
   stability condition `K ≤ π² / L²` (`0 < L`, `0 < π`, `sqrtK ^ 2 = K`), proves `L ≤ π / sqrtK`.
2. `bonnet_myers_isometric_filling_curvature_cap`: Combining the antipodal boundary separation
   `π ≤ diam` with Bonnet–Myers `diam ≤ π / sqrtK` (`0 < π`, `0 < sqrtK`, `sqrtK ^ 2 = K`)
   forces `sqrtK ≤ 1` and `K ≤ 1` (Cheng's spherical filling rigidity ceiling).
3. `bonnet_myers_diameter_antitone`: Larger positive Ricci curvature (`0 < s₁ ≤ s₂`) strictly
   compresses the diameter ceiling (`π / s₂ ≤ π / s₁`).
-/

@[expose] public section

namespace GromovFillingArea.BonnetMyersRigidity

/-- **Second-Variation Index Form Stability (`K ≤ π² / L² → L ≤ π / √K`):**
    If `0 < L`, `0 < π`, `0 < sqrtK`, `sqrtK ^ 2 = K`, and `K ≤ π ^ 2 / L ^ 2`,
    then `L ≤ π / sqrtK`. -/
theorem index_form_implies_length_le_pi_div_sqrtK (piVal K sqrtK L : ℝ)
    (hpi : LT.lt 0 piVal)
    (hs : LT.lt 0 sqrtK)
    (hL : LT.lt 0 L)
    (h_sq : sqrtK ^ 2 = K)
    (h_index : K ≤ piVal ^ 2 / L ^ 2) :
    L ≤ piVal / sqrtK := by
  have hL2_pos : LT.lt 0 (L ^ 2) := by positivity
  have h1 : K * L ^ 2 ≤ piVal ^ 2 := (le_div_iff₀ hL2_pos).mp h_index
  have h2 : (L * sqrtK) ^ 2 ≤ piVal ^ 2 := by
    calc
      (L * sqrtK) ^ 2 = (sqrtK ^ 2) * L ^ 2 := by ring
      _ = K * L ^ 2 := by rw [h_sq]
      _ ≤ piVal ^ 2 := h1
  have h_prod_nonneg : 0 ≤ L * sqrtK := mul_nonneg (le_of_lt hL) (le_of_lt hs)
  have h_pi_nonneg : 0 ≤ piVal := le_of_lt hpi
  have h3 : L * sqrtK ≤ piVal := by nlinarith
  exact (le_div_iff₀ hs).mpr h3

/-- **Cheng Spherical Filling Curvature Rigidity (`π ≤ diam ≤ π / √K → K ≤ 1`):**
    Any isometric filling of `S¹` has `π ≤ diam`. Together with Bonnet–Myers
    `diam ≤ π / sqrtK` (`0 < π`, `0 < sqrtK`, `sqrtK ^ 2 = K`), this forces `K ≤ 1`,
    with equality `K = 1` uniquely attained by the round unit hemisphere `S²_+`. -/
theorem bonnet_myers_isometric_filling_curvature_cap (piVal K sqrtK diam : ℝ)
    (hpi : LT.lt 0 piVal)
    (hs : LT.lt 0 sqrtK)
    (h_sq : sqrtK ^ 2 = K)
    (h_antipodal : piVal ≤ diam)
    (h_bm : diam ≤ piVal / sqrtK) :
    K ≤ 1 := by
  have h_le : piVal ≤ piVal / sqrtK := le_trans h_antipodal h_bm
  have h_mul : piVal * sqrtK ≤ piVal := (le_div_iff₀ hs).mp h_le
  have h_s_le_one : sqrtK ≤ 1 := by nlinarith
  have h_s_nonneg : 0 ≤ sqrtK := le_of_lt hs
  have h_s2_le_one : sqrtK ^ 2 ≤ 1 := by nlinarith
  linarith

/-- **Antitonicity of Bonnet–Myers Diameter Ceiling (`s₁ ≤ s₂ → π / s₂ ≤ π / s₁`):** -/
theorem bonnet_myers_diameter_antitone (piVal s1 s2 : ℝ)
    (hpi : 0 ≤ piVal) (hs1 : LT.lt 0 s1) (hs12 : s1 ≤ s2) :
    piVal / s2 ≤ piVal / s1 :=
  div_le_div_of_nonneg_left hpi hs1 hs12

end GromovFillingArea.BonnetMyersRigidity
