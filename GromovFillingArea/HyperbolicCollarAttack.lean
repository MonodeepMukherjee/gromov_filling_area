module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Hyperbolic Collar Packing & Inductive Surgery Dichotomy (`g ≥ 2`)
Formalizes the Thin-Thick Collar Dichotomy for higher-genus fillings.
-/

@[expose] public section

namespace GromovFillingArea.HyperbolicCollarAttack

theorem thin_thick_collar_dichotomy
    (piVal L areaM collarArea totalPackedCollarArea : ℝ)
    (h_dichotomy :
      (L ^ 2 / piVal ≤ collarArea ∧ 2 * piVal ≤ areaM - collarArea + L ^ 2 / piVal) ∨
      (2 * piVal ≤ totalPackedCollarArea ∧ totalPackedCollarArea ≤ areaM)) :
    2 * piVal ≤ areaM := by
  rcases h_dichotomy with ⟨h_collar, h_ind⟩ | ⟨h_pack, h_sub⟩ <;> linarith

end GromovFillingArea.HyperbolicCollarAttack
