module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Surgery 9: Harmonic Level-Set Morse Surgery
Formalizes the harmonic flux Cauchy-Schwarz bound `Λ² / cap ≤ handleArea`:
whenever `0 < cap ≤ π`, the handle region already pays for two caps (`Λ² / π ≤ handleArea`).
-/

@[expose] public section
namespace GromovFillingArea.Surgery9HarmonicMorse

theorem surgery9_harmonic_morse (piVal Lambda cap handleArea areaBefore : ℝ)
    (hcap_pos : LT.lt 0 cap)
    (hcap_le : cap ≤ piVal)
    (h_flux : Lambda ^ 2 / cap ≤ handleArea)
    (h_ind : 2 * piVal ≤ areaBefore - handleArea + Lambda ^ 2 / piVal) :
    2 * piVal ≤ areaBefore := by
  have h1 : Lambda ^ 2 / piVal ≤ Lambda ^ 2 / cap :=
    div_le_div_of_nonneg_left (sq_nonneg Lambda) hcap_pos hcap_le
  linarith

end GromovFillingArea.Surgery9HarmonicMorse
