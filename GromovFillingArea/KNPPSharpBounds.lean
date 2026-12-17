module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Karpukhin–Nadirashvili–Penskoi–Polterovich (KNPP) Sharp Higher-Genus Spectral Bounds

Formalizes the comparison between the KNPP / Yang–Yau conformal spectral ceiling
`8 * π * ⌊(g + 3) / 2⌋` and the linear genus bound `8 * π * (g + 1)`:
1. `knpp_le_linear_genus_bound`: For all `0 ≤ π` and `g : ℕ`,
   `8 * π * ⌊(g + 3) / 2⌋ ≤ 8 * π * (g + 1)`.
2. `knpp_strictly_sharper_for_genus_ge_two`: For every `0 < π` and `2 ≤ g`,
   `8 * π * ⌊(g + 3) / 2⌋ < 8 * π * (g + 1)` (strictly sharper for all `g ≥ 2`).
3. `nadirashvili_torus_lt_sixteen_pi`: For `0 < π` and `0 < sqrt3` with `π < 2 * sqrt3`,
   Nadirashvili's flat equilateral torus extremum `8 * π² / sqrt3` is strictly less than `16 * π`.
4. `bolza_genus2_saturates_knpp`: At `g = 2`, the Bolza surface achieves `16 * π`,
   saturating `knppCeiling π 2 = 16 * π`.
-/

@[expose] public section

namespace GromovFillingArea.KNPPSharpBounds

/-- KNPP / Yang–Yau conformal spectral ceiling `8 * π * ⌊(g + 3) / 2⌋`. -/
noncomputable def knppCeiling (piVal : ℝ) (g : ℕ) : ℝ :=
  8 * piVal * (((g + 3) / 2 : ℕ) : ℝ)

/-- Linear genus spectral ceiling `8 * π * (g + 1)`. -/
noncomputable def linearGenusCeiling (piVal : ℝ) (g : ℕ) : ℝ :=
  8 * piVal * ((g + 1 : ℕ) : ℝ)

/-- **Universal Dominance (`8 * π * ⌊(g + 3) / 2⌋ ≤ 8 * π * (g + 1)` for all `g ≥ 0`):** -/
theorem knpp_le_linear_genus_bound (piVal : ℝ) (g : ℕ) (hpi : 0 ≤ piVal) :
    knppCeiling piVal g ≤ linearGenusCeiling piVal g := by
  unfold knppCeiling linearGenusCeiling
  have h_nat : (g + 3) / 2 ≤ g + 1 := by omega
  have h_cast : (((g + 3) / 2 : ℕ) : ℝ) ≤ ((g + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h_nat
  have h_8pi : 0 ≤ 8 * piVal := by linarith
  exact mul_le_mul_of_nonneg_left h_cast h_8pi

/-- **Strict Sharpening for Higher Genus (`g ≥ 2`):**
    For `0 < π` and `2 ≤ g`, `knppCeiling π g < linearGenusCeiling π g`. -/
theorem knpp_strictly_sharper_for_genus_ge_two (piVal : ℝ) (g : ℕ)
    (hpi : LT.lt 0 piVal) (hg : 2 ≤ g) :
    LT.lt (knppCeiling piVal g) (linearGenusCeiling piVal g) := by
  unfold knppCeiling linearGenusCeiling
  have h_nat : LT.lt ((g + 3) / 2) (g + 1) := by omega
  have h_cast : LT.lt (((g + 3) / 2 : ℕ) : ℝ) ((g + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr h_nat
  have h_8pi : LT.lt 0 (8 * piVal) := by linarith
  exact mul_lt_mul_of_pos_left h_cast h_8pi

/-- **Nadirashvili Flat Equilateral Torus Bound (`8 * π² / √3 < 16 * π`):**
    When `0 < π`, `0 < sqrt3`, and `π < 2 * sqrt3`, Nadirashvili's sharp torus maximum
    `8 * π² / sqrt3` lies strictly below the `g = 1` Yang–Yau ceiling `16 * π`. -/
theorem nadirashvili_torus_lt_sixteen_pi (piVal sqrt3 : ℝ)
    (hpi : LT.lt 0 piVal) (hsq3 : LT.lt 0 sqrt3) (h_pi_lt : LT.lt piVal (2 * sqrt3)) :
    LT.lt (8 * piVal ^ 2 / sqrt3) (16 * piVal) := by
  rw [div_lt_iff₀ hsq3]
  have h_mul : LT.lt ((8 * piVal) * piVal) ((8 * piVal) * (2 * sqrt3)) :=
    mul_lt_mul_of_pos_left h_pi_lt (by linarith)
  linarith [show 8 * piVal ^ 2 = (8 * piVal) * piVal by ring,
            show 16 * piVal * sqrt3 = (8 * piVal) * (2 * sqrt3) by ring]

/-- **Bolza Genus-2 Surface Exact Saturation (`knppCeiling π 2 = 16 * π`):** -/
theorem bolza_genus2_saturates_knpp (piVal : ℝ) :
    knppCeiling piVal 2 = 16 * piVal := by
  unfold knppCeiling; norm_num; ring
  skip

end GromovFillingArea.KNPPSharpBounds
