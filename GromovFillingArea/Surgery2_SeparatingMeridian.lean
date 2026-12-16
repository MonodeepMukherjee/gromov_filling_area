module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
namespace GromovFillingArea.Surgery2SeparatingMeridian

theorem surgery2_separating_meridian (piVal handleArea capCost areaBefore : ℝ)
    (h_loewner : capCost ≤ handleArea)
    (h_ind : 2 * piVal ≤ areaBefore - handleArea + capCost) :
    2 * piVal ≤ areaBefore := by
  linarith

end GromovFillingArea.Surgery2SeparatingMeridian
