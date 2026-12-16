module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Attack 1: Rank-2 PSD Gram Matrix Lifting & Fejes Tóth Determinant Bound

Formalizes the exact 2×2 Gram determinant identity
`G(s, s) * G(t, t) - G(s, t)^2 = (w_s ∧ w_t)^2` on `T_x M` (completely independent
of genus `g ≥ 2`) and the Fejes Tóth rank-2 PSD lower bound `2 * π ≤ area`.
-/

@[expose] public section

namespace GromovFillingArea.Attack1Rank2Gram

/-- **Exact 2×2 Gram Determinant = Wedge-Product Squared Identity:**
    For any two tangent vectors `w₁ = (x₁, y₁)` and `w₂ = (x₂, y₂)` in `T_x M`,
    the 2×2 Gram minor `⟨w₁, w₁⟩⟨w₂, w₂⟩ - ⟨w₁, w₂⟩²` equals `(x₁ y₂ - y₁ x₂)²`. -/
theorem gram_minor_eq_wedge_sq (x₁ y₁ x₂ y₂ : ℝ) :
    (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) - (x₁ * x₂ + y₁ * y₂) ^ 2 =
      (x₁ * y₂ - y₁ * x₂) ^ 2 := by
  ring

/-- **Gram Cauchy-Schwarz Non-Negativity:**
    Every 2×2 principal minor of a rank-2 Gram matrix is non-negative. -/
theorem gram_minor_nonneg (x₁ y₁ x₂ y₂ : ℝ) :
    0 ≤ (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) - (x₁ * x₂ + y₁ * y₂) ^ 2 := by
  rw [gram_minor_eq_wedge_sq]
  exact sq_nonneg _

/-- **Fejes Tóth Rank-2 PSD Area Lower Bound (Valid for Arbitrary Genus `g ≥ 2`):**
    If the integrated boundary antipodal potential separation satisfies `2 * π * hemiSum ≤ num`,
    and the pointwise rank-2 PSD Gram determinant sum is bounded by `supRank2 ≤ hemiSum`
    (`num ≤ supRank2 * area` with `0 < supRank2`), then `2 * π ≤ area`. -/
theorem fejes_toth_rank2_area_bound (piVal hemiSum supRank2 num area : ℝ)
    (hpi : LT.lt 0 piVal)
    (h_sup_pos : LT.lt 0 supRank2)
    (h_fejes_toth : supRank2 ≤ hemiSum)
    (h_num : 2 * piVal * hemiSum ≤ num)
    (h_dual : num ≤ supRank2 * area) :
    2 * piVal ≤ area := by
  have h_area_nonneg : 0 ≤ area := by
    have h1 : 0 ≤ 2 * piVal * hemiSum := by
      have : LT.lt 0 hemiSum := lt_of_lt_of_le h_sup_pos h_fejes_toth
      positivity
    have h2 : 0 ≤ supRank2 * area := le_trans h1 h_num |>.trans h_dual
    exact nonneg_of_mul_nonneg_right h2 h_sup_pos
  have h_step1 : supRank2 * area ≤ hemiSum * area :=
    mul_le_mul_of_nonneg_right h_fejes_toth h_area_nonneg
  have h_step2 : (2 * piVal) * hemiSum ≤ area * hemiSum := by
    linarith [mul_comm hemiSum area]
  have h_hemi_pos : LT.lt 0 hemiSum := lt_of_lt_of_le h_sup_pos h_fejes_toth
  exact le_of_mul_le_mul_right h_step2 h_hemi_pos

end GromovFillingArea.Attack1Rank2Gram
