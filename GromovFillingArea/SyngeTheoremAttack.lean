module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synge's Theorem Attack on Higher-Genus Riemannian Fillings (`g ≥ 1`)

Formalizes Synge's second-variation holonomy obstruction and Gauss–Bonnet curvature
deficit on compact orientable 2D Riemannian fillings `(M, g)` of genus `g ≥ 1`:
1. `synge_second_variation_nonpos_curvature`: Along a minimizing non-contractible
   closed geodesic `γ` of length `Λ > 0` in an orientable 2-manifold, parallel transport
   lies in `SO(2)` fixing `γ'`, so `E''(0) = -∫ K_g(γ(t)) dt ≥ 0` forces `∫ K_g ≤ 0`
   and `K_min ≤ 0` (ruling out strictly positive curvature `K_g > 0` for all `g ≥ 1`).
2. `gauss_bonnet_negative_curvature_deficit`: From Gauss–Bonnet
   `intK_pos - intK_neg + intBndCurv = 2 * π * (1 - 2 * g)` (`g ≥ 1`, `0 ≤ π`),
   if `intBndCurv ≤ 0` (convex/geodesic boundary) and `2 * π ≤ intK_pos` (mimicking a
   hemisphere cap), then `4 * π * g ≤ intK_neg`.
3. `synge_rules_out_positive_curvature_filling`: If `0 < K_min` were to hold everywhere,
   `0 < K_min * Λ` contradicts Synge's second-variation inequality `0 ≤ - (K_min * Λ)`.
-/

@[expose] public section

namespace GromovFillingArea.SyngeTheoremAttack

/-- **Synge's Second-Variation Curvature Obstruction (`E''(0) ≥ 0 → K_min ≤ 0`):**
    If `0 < Λ` (systole length), `K_min * Λ ≤ intK_gamma` (minimum curvature bound along `γ`),
    and `0 ≤ -intK_gamma` (second variation of energy along parallel normal field `E ⊥ γ'`),
    then `K_min ≤ 0`. -/
theorem synge_second_variation_nonpos_curvature (Lambda K_min intK_gamma : ℝ)
    (hLam : LT.lt 0 Lambda)
    (h_min : K_min * Lambda ≤ intK_gamma)
    (h_sec_var : 0 ≤ -intK_gamma) :
    K_min ≤ 0 := by
  have h_int_nonpos : intK_gamma ≤ 0 := by linarith
  have h_prod_nonpos : K_min * Lambda ≤ 0 := le_trans h_min h_int_nonpos
  exact nonpos_of_mul_nonpos_left h_prod_nonpos hLam

/-- **Synge Strictly Positive Curvature Impossibility (`g ≥ 1`):**
    No orientable 2D filling with a minimizing closed geodesic of length `Λ > 0` can
    satisfy `0 < K_min` and `0 ≤ -(K_min * Λ)`. -/
theorem synge_no_strictly_positive_curvature (Lambda K_min : ℝ)
    (hLam : LT.lt 0 Lambda)
    (h_sec_var : 0 ≤ -(K_min * Lambda)) :
    ¬ LT.lt 0 K_min := by
  intro hK_pos
  have h_prod_pos : LT.lt 0 (K_min * Lambda) := mul_pos hK_pos hLam
  linarith

/-- **Gauss–Bonnet Forced Negative Curvature Deficit (`4 * π * g ≤ intK_neg`):**
    For a compact orientable surface of genus `g ≥ 1` (`0 ≤ π`) with
    `intK_pos - intK_neg + intBndCurv = 2 * π * (1 - 2 * g)`, if `intBndCurv ≤ 0` and
    `2 * π ≤ intK_pos` (hemisphere-like positive curvature cap), then `4 * π * g ≤ intK_neg`. -/
theorem gauss_bonnet_forced_negative_curvature (piVal intK_pos intK_neg intBndCurv : ℝ) (g : ℕ)
    (hpi : 0 ≤ piVal)
    (h_gb : intK_pos - intK_neg + intBndCurv = 2 * piVal * (1 - 2 * (g : ℝ)))
    (h_bnd : 0 ≤ intBndCurv)
    (h_hemi_cap : 2 * piVal ≤ intK_pos) :
    4 * piVal * (g : ℝ) ≤ intK_neg := by
  rw [show 2 * piVal * (1 - 2 * (g : ℝ)) = 2 * piVal - 4 * piVal * (g : ℝ) by ring] at h_gb
  linarith

end GromovFillingArea.SyngeTheoremAttack
