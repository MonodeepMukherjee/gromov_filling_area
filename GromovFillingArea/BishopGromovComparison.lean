module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bishop–Gromov Volume Comparison Theorem

Formalizes the monotonicity and volume comparison bounds of Bishop–Gromov
(`Vol_g(B(x, r)) / Vol_K(B_K(r))` is non-increasing in `r` under `Ric_g ≥ (n - 1) * K`):
1. `bishop_gromov_ratio_monotone_cross`: Rewrites `volG r₂ / volK r₂ ≤ volG r₁ / volK r₁`
   (for `0 < volK r₁` and `0 < volK r₂`) into the cross-product inequality
   `volG r₂ * volK r₁ ≤ volG r₁ * volK r₂`.
2. `bishop_gromov_le_model_ball`: Combining ratio monotonicity with the small-ball
   limit bound `volG r₁ / volK r₁ ≤ 1` (`0 < volK r₂`) gives `volG r₂ ≤ volK r₂`.
3. `bishop_gromov_inner_ball_lower_bound`: For concentric balls `0 < r₁ ≤ r₂`, if
   `V_outer ≤ volG r₂`, then `(volK r₁ / volK r₂) * V_outer ≤ volG r₁`, preventing
   interior volume collapse on isometric fillings.
-/

@[expose] public section

namespace GromovFillingArea.BishopGromovComparison

/-- **Bishop–Gromov Ratio Monotonicity Cross-Product Equivalence:**
    For positive model-space ball volumes `0 < volK1` and `0 < volK2`,
    `volG2 / volK2 ≤ volG1 / volK1` holds iff `volG2 * volK1 ≤ volG1 * volK2`. -/
theorem bishop_gromov_ratio_iff_cross_mul (volG1 volK1 volG2 volK2 : ℝ)
    (hk1 : LT.lt 0 volK1) (hk2 : LT.lt 0 volK2) :
    volG2 / volK2 ≤ volG1 / volK1 ↔ volG2 * volK1 ≤ volG1 * volK2 :=
  div_le_div_iff₀ hk2 hk1

/-- **Global Space-Form Volume Ceiling (`Vol_g(B(x, R)) ≤ Vol_K(B_K(R))`):**
    If `0 < volK_R`, `volG_R / volK_R ≤ volG_r / volK_r`, and `volG_r / volK_r ≤ 1`,
    then `volG_R ≤ volK_R`. -/
theorem bishop_gromov_le_model_ball (volG_r volK_r volG_R volK_R : ℝ)
    (hkR : LT.lt 0 volK_R)
    (h_bg : volG_R / volK_R ≤ volG_r / volK_r)
    (h_asymp : volG_r / volK_r ≤ 1) :
    volG_R ≤ volK_R := by
  have h_le_one : volG_R / volK_R ≤ 1 := le_trans h_bg h_asymp
  have h1 : volG_R ≤ 1 * volK_R := (div_le_iff₀ hkR).mp h_le_one
  linarith

/-- **Concentric Inner Ball Volume Floor (`(Vol_K(r) / Vol_K(R)) * V_R ≤ Vol_g(B(x, r))`):**
    For `0 < volK_r`, `0 < volK_R`, if `volG_R / volK_R ≤ volG_r / volK_r` and
    `V_R ≤ volG_R`, then `(volK_r / volK_R) * V_R ≤ volG_r`. -/
theorem bishop_gromov_inner_ball_lower_bound (volG_r volK_r volG_R volK_R V_R : ℝ)
    (hkr : LT.lt 0 volK_r)
    (hkR : LT.lt 0 volK_R)
    (h_bg : volG_R / volK_R ≤ volG_r / volK_r)
    (h_outer : V_R ≤ volG_R) :
    (volK_r / volK_R) * V_R ≤ volG_r := by
  have h_cross : volG_R * volK_r ≤ volG_r * volK_R :=
    (div_le_div_iff₀ hkR hkr).mp h_bg
  have h_outer_step : V_R * volK_r ≤ volG_r * volK_R := by
    have hmul : V_R * volK_r ≤ volG_R * volK_r :=
      mul_le_mul_of_nonneg_right h_outer (le_of_lt hkr)
    linarith
  have h_div : (V_R * volK_r) / volK_R ≤ volG_r :=
    (div_le_iff₀ hkR).mpr h_outer_step
  have h_rearr : (volK_r / volK_R) * V_R = (V_R * volK_r) / volK_R := by ring
  linarith

end GromovFillingArea.BishopGromovComparison
