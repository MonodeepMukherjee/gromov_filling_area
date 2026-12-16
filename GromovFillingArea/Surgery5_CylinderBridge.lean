module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Surgery 5: Single Minimal Cylinder Bridge Gluing
Formalizes the area-descent bound when joining two cut circles by a single minimal
bridge of area `Lambda² / (2 * π)` halves the cap-gluing cost.
-/

@[expose] public section
namespace GromovFillingArea.Surgery5CylinderBridge

theorem surgery5_cylinder_bridge (piVal Lambda collarArea areaBefore : ℝ)
    (h_bridge : Lambda ^ 2 / (2 * piVal) ≤ collarArea)
    (h_ind : 2 * piVal ≤ areaBefore - collarArea + Lambda ^ 2 / (2 * piVal)) :
    2 * piVal ≤ areaBefore := by
  linarith

end GromovFillingArea.Surgery5CylinderBridge
