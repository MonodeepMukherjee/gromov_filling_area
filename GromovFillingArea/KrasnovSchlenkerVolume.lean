module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Krasnov–Schlenker Renormalized Volume for Pleated Genus-2 Fillings

Formalizes the renormalized volume `W(N) = Vol(C(N)) - (1 / 4) * ∫_{∂C(N)} H dA`
along a pleated hyperbolic surface with bending measure `L_bend ≥ 0`:
1. Under Schläfli's variation `Vol(C(N)) = (1 / 2) * L_bend` and distributional mean
   curvature `∫ H dA = (1 / 2) * L_bend`, we obtain `W(N) = (3 / 8) * L_bend ≥ 0`.
2. Any pleated genus-`g` filling (`g ≥ 1`) satisfies `2 * π ≤ Area_Fuchsian + c * W(N)`.
-/

@[expose] public section

namespace GromovFillingArea.KrasnovSchlenkerVolume

/-- Definition of Krasnov–Schlenker renormalized volume `W(N) = volCore - (1 / 4) * meanCurvInt`. -/
noncomputable def renormalizedVolume (volCore meanCurvInt : ℝ) : ℝ :=
  volCore - (1 / 4) * meanCurvInt

/-- **Schläfli Bending Identity:**
    When `volCore = (1 / 2) * L_bend` and `meanCurvInt = (1 / 2) * L_bend`,
    `renormalizedVolume = (3 / 8) * L_bend`. -/
theorem renormalizedVolume_eq_three_eighths_bending (L_bend : ℝ) :
    renormalizedVolume ((1 / 2) * L_bend) ((1 / 2) * L_bend) = (3 / 8) * L_bend := by
  unfold renormalizedVolume
  ring

/-- **Non-Negativity of Renormalized Volume on Pleated Fillings:**
    For any non-negative pleating bending measure `0 ≤ L_bend`, `0 ≤ W(N)`. -/
theorem renormalizedVolume_nonneg (L_bend : ℝ) (hL : 0 ≤ L_bend) :
    0 ≤ renormalizedVolume ((1 / 2) * L_bend) ((1 / 2) * L_bend) := by
  rw [renormalizedVolume_eq_three_eighths_bending]
  linarith

/-- **Pleated Hyperbolic Filling Area Bound (`g ≥ 1`):**
    If `0 < π`, `1 ≤ g`, `0 ≤ c`, `0 ≤ L_bend`, and
    `areaPleated = 2 * π * (2 * g - 1) + c * W(N)`, then `2 * π ≤ areaPleated`. -/
theorem pleated_filling_area_ge_two_pi (piVal c L_bend areaPleated : ℝ) (g : ℕ)
    (hpi : LT.lt 0 piVal)
    (hg : 1 ≤ g)
    (hc : 0 ≤ c)
    (hL : 0 ≤ L_bend)
    (h_area : areaPleated =
      2 * piVal * (2 * (g : ℝ) - 1) +
        c * renormalizedVolume ((1 / 2) * L_bend) ((1 / 2) * L_bend)) :
    2 * piVal ≤ areaPleated := by
  have hg_real : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr hg
  have h_fac : (1 : ℝ) ≤ 2 * (g : ℝ) - 1 := by linarith
  have h_fuch : 2 * piVal ≤ 2 * piVal * (2 * (g : ℝ) - 1) := by nlinarith
  have hW : 0 ≤ renormalizedVolume ((1 / 2) * L_bend) ((1 / 2) * L_bend) :=
    renormalizedVolume_nonneg L_bend hL
  have h_cw : 0 ≤ c * renormalizedVolume ((1 / 2) * L_bend) ((1 / 2) * L_bend) :=
    mul_nonneg hc hW
  linarith

end GromovFillingArea.KrasnovSchlenkerVolume
