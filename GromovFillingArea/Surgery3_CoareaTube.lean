module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Surgery 3: Besicovitch Coarea Level-Set Tube Surgery
Formalizes the coarea tube lower bound `Λ² / π ≤ tubeArea` for `R ≥ Λ / (2 * π)`.
-/

@[expose] public section

namespace GromovFillingArea.Surgery3CoareaTube

theorem surgery3_coarea_tube (piVal Lambda R tubeArea areaBefore : ℝ)
    (hpi : LT.lt 0 piVal)
    (hLam : 0 ≤ Lambda)
    (hR : Lambda / (2 * piVal) ≤ R)
    (h_coarea : 2 * R * Lambda ≤ tubeArea)
    (h_ind : 2 * piVal ≤ areaBefore - tubeArea + Lambda ^ 2 / piVal) :
    2 * piVal ≤ areaBefore := by
  have h1 : 2 * (Lambda / (2 * piVal)) * Lambda ≤ 2 * R * Lambda := by nlinarith
  have h2 : 2 * (Lambda / (2 * piVal)) * Lambda = Lambda ^ 2 / piVal := by
    have hne : piVal ≠ 0 := ne_of_gt hpi
    field_simp [hne]
  linarith

end GromovFillingArea.Surgery3CoareaTube
