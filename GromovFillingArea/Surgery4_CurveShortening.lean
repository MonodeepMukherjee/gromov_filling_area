module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
namespace GromovFillingArea.Surgery4CurveShortening

theorem surgery4_curve_shortening_sweep (piVal Lambda sweptArea collarArea areaBefore : ℝ)
    (h_sweep : Lambda ^ 2 / piVal ≤ sweptArea + collarArea)
    (h_ind : 2 * piVal ≤ areaBefore - (sweptArea + collarArea) + Lambda ^ 2 / piVal) :
    2 * piVal ≤ areaBefore := by
  linarith

end GromovFillingArea.Surgery4CurveShortening
