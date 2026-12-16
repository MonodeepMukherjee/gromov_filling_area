module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Surgery 7: Figure-Eight / Θ-Graph Pair-of-Pants Surgery
Formalizes excising an entire pair of pants of area `pantsArea` bounded by a
single Θ-graph boundary of perimeter `2 * (L₁ + L₂)` capped by one disk of area `(L₁ + L₂)² / π`.
-/

@[expose] public section
namespace GromovFillingArea.Surgery7ThetaPantsCut

theorem surgery7_theta_pants_cut (piVal L1 L2 pantsArea areaBefore : ℝ)
    (h_pants : (L1 + L2) ^ 2 / piVal ≤ pantsArea)
    (h_ind : 2 * piVal ≤ areaBefore - pantsArea + (L1 + L2) ^ 2 / piVal) :
    2 * piVal ≤ areaBefore := by
  linarith

end GromovFillingArea.Surgery7ThetaPantsCut
