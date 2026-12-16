module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace GromovFillingArea.Surgery1KHBCollar

theorem surgery1_khb_conformal_cut (piVal Lambda collarEff collarArea areaBefore : ℝ)
    (h_eff : 1 / piVal ≤ collarEff)
    (h_cs : Lambda ^ 2 * collarEff ≤ collarArea)
    (h_ind : 2 * piVal ≤ areaBefore - collarArea + Lambda ^ 2 / piVal) :
    2 * piVal ≤ areaBefore := by
  have h1 : Lambda ^ 2 * (1 / piVal) ≤ Lambda ^ 2 * collarEff :=
    mul_le_mul_of_nonneg_left h_eff (sq_nonneg Lambda)
  have h2 : Lambda ^ 2 / piVal = Lambda ^ 2 * (1 / piVal) := div_eq_mul_one_div (Lambda ^ 2) piVal
  linarith

end GromovFillingArea.Surgery1KHBCollar
