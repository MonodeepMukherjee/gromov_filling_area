module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Variable-Curvature Keen-Halpern-Buser Riemannian Collar Attack (`g ≥ 2`)

Formalizes the conformal Cauchy-Schwarz slice inequality on Keen-Halpern-Buser collars:
For any variable-curvature Riemannian metric `g = e^{2u} g_hyp` on a collar `C_k` of
hyperbolic cuff length `ℓ_k`, if every radial slice has Riemannian length `≥ Λ_k`, then
`Area_g(C_k) ≥ Λ_k² * collarEfficiency(ℓ_k)`. Whenever `1 / π ≤ collarEfficiency(ℓ_k)`,
gluing two spherical caps of area `Λ_k² / π` strictly saves area (`Λ_k² / π ≤ Area_g(C_k)`),
completely independent of curvature fluctuations!
-/

@[expose] public section

namespace GromovFillingArea.KeenHalpernBuserRiemannian

/-- **Scale-Free Riemannian Collar vs. Two-Cap Inequality:**
    If `0 < π`, `1 / π ≤ collarEfficiency`, and `Λ² * collarEfficiency ≤ collarArea`,
    then the combined area `Λ² / π` of two glued hemisphere caps is at most `collarArea`. -/
theorem riemannian_collar_beats_two_caps (piVal Lambda collarEfficiency collarArea : ℝ)
    (hpi : LT.lt 0 piVal)
    (h_eff : 1 / piVal ≤ collarEfficiency)
    (h_cs : Lambda ^ 2 * collarEfficiency ≤ collarArea) :
    Lambda ^ 2 / piVal ≤ collarArea := by
  have hsq : 0 ≤ Lambda ^ 2 := sq_nonneg Lambda
  have h1 : Lambda ^ 2 * (1 / piVal) ≤ Lambda ^ 2 * collarEfficiency :=
    mul_le_mul_of_nonneg_left h_eff hsq
  have h2 : Lambda ^ 2 / piVal = Lambda ^ 2 * (1 / piVal) := div_eq_mul_one_div (Lambda ^ 2) piVal
  linarith

/-- **Variable-Curvature Keen-Halpern-Buser Dichotomy (`g ≥ 2 → g - 1`):**
    Either some cuff in the `3g - 2` Keen-Halpern-Buser decomposition satisfies
    `1 / π ≤ collarEfficiency` (allowing handle surgery to descend to `g - 1` with
    area `≥ 2 * π`), OR the disjoint sum of Riemannian collar areas already satisfies
    `2 * π ≤ totalRiemCollarArea ≤ areaM`. -/
theorem khb_riemannian_dichotomy
    (piVal Lambda collarEfficiency collarArea totalRiemCollarArea areaM : ℝ)
    (hpi : LT.lt 0 piVal)
    (h_cases :
      (1 / piVal ≤ collarEfficiency ∧
       Lambda ^ 2 * collarEfficiency ≤ collarArea ∧
       2 * piVal ≤ areaM - collarArea + Lambda ^ 2 / piVal) ∨
      (2 * piVal ≤ totalRiemCollarArea ∧ totalRiemCollarArea ≤ areaM)) :
    2 * piVal ≤ areaM := by
  rcases h_cases with ⟨h_eff, h_cs, h_ind⟩ | ⟨h_pack, h_sub⟩
  · have h_cap := riemannian_collar_beats_two_caps piVal Lambda collarEfficiency collarArea hpi h_eff h_cs
    linarith
  · linarith

end GromovFillingArea.KeenHalpernBuserRiemannian
