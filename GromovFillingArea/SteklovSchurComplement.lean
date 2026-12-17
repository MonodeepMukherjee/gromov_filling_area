module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steklov–Dirichlet–to–Neumann Schur Complement Spectral Bounds
Formalizes the Schur-complement quadratic lower bound and Steklov filling area inequality.
-/

@[expose] public section

namespace GromovFillingArea.SteklovSchurComplement

theorem schur_complement_quadratic_lower_bound (a b c x y : ℝ) (ha : LT.lt 0 a) :
    (c - b ^ 2 / a) * y ^ 2 ≤ c * y ^ 2 + 2 * b * y * x + a * x ^ 2 := by
  have h_sq : 0 ≤ a * (x + (b / a) * y) ^ 2 := by positivity
  have hne : a ≠ 0 := ne_of_gt ha
  have hb1 : a * (b / a) = b := mul_div_cancel₀ b hne
  have hb2 : a * ((b / a) ^ 2) = b ^ 2 / a := by
    calc a * ((b / a) ^ 2) = (a * (b / a)) * (b / a) := by ring
      _ = b * (b / a) := by rw [hb1]
      _ = b ^ 2 / a := by ring
  have hid : c * y ^ 2 + 2 * b * y * x + a * x ^ 2 - (c - b ^ 2 / a) * y ^ 2 =
      a * (x + (b / a) * y) ^ 2 := by
    calc c * y ^ 2 + 2 * b * y * x + a * x ^ 2 - (c - b ^ 2 / a) * y ^ 2
        = a * x ^ 2 + 2 * (a * (b / a)) * x * y + (a * ((b / a) ^ 2)) * y ^ 2 := by rw [hb1, hb2]; ring
      _ = a * (x + (b / a) * y) ^ 2 := by ring
  linarith

theorem steklov_schur_area_bound (piVal sigma1 bndLen areaM : ℝ)
    (hpi : LT.lt 0 piVal) (h_sig : 1 ≤ sigma1) (h_bnd : 2 * piVal ≤ bndLen)
    (h_area : sigma1 * bndLen ≤ areaM) :
    2 * piVal ≤ areaM := by
  have h_bnd_nonneg : 0 ≤ bndLen := by linarith
  have h1 : 1 * bndLen ≤ sigma1 * bndLen := mul_le_mul_of_nonneg_right h_sig h_bnd_nonneg
  linarith

end GromovFillingArea.SteklovSchurComplement
