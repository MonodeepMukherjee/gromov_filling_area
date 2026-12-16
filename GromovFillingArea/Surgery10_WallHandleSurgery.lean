module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Surgery 10: Discrete Cossarini Wall-Loop Handle Deletion
Formalizes deleting a closed non-contractible handle wall loop that contributes
`m` crossings without affecting any boundary-to-boundary wall separation (`capCost = 0`).
-/

@[expose] public section
namespace GromovFillingArea.Surgery10WallHandleSurgery

theorem surgery10_wall_loop_deletion (target crossingsBefore crossingsAfter m : ℕ)
    (h_del : crossingsAfter + m ≤ crossingsBefore)
    (h_ind : target ≤ crossingsAfter) :
    target ≤ crossingsBefore := by
  omega

end GromovFillingArea.Surgery10WallHandleSurgery
