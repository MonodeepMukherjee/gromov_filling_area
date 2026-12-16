module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Surgery 6: Hyperelliptic Double-Cover Sheet-Pinch Surgery
Formalizes the area-descent bound when merging two branch points of separation
`Λ / 2` replaces the lifted handle with a slit-cap of area `Λ² / (4 * π)`.
-/

@[expose] public section
namespace GromovFillingArea.Surgery6HyperellipticPinch

theorem surgery6_hyperelliptic_pinch (piVal Lambda collarArea areaBefore : ℝ)
    (h_slit : Lambda ^ 2 / (4 * piVal) ≤ collarArea)
    (h_ind : 2 * piVal ≤ areaBefore - collarArea + Lambda ^ 2 / (4 * piVal)) :
    2 * piVal ≤ areaBefore := by
  linarith

end GromovFillingArea.Surgery6HyperellipticPinch
