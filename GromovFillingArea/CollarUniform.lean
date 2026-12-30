module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# A uniform depth for the collar bound at second order: the checked algebra

Section "A universal depth" of `results/collar_area/README.md` shows on paper that every bump on
the hemisphere costs collar area at second order, at every depth up to `arctan 0.12`. This file
checks the algebra. The Fourier estimates and the geometry are not in Lean.

* `second_variation_square`: the second variation is a square minus nonnegative terms.
* `pair_cancel`: frequencies `m + l` and `m - l` cancel up to a factor `l / m`.
* `depth_constant`: the final numerical inequality for `B = tan β ≤ 0.12`.
-/

@[expose] public section

namespace GromovFillingArea.CollarUniform

/-- Completing the square: `y'` is the slope of the bend, `p` the slope of the semicircle, `w`
the bump. The loss `p² w² / 2` is absorbed. -/
theorem second_variation_square (y y' p w F : ℝ) :
    y' ^ 2 / 2 - y ^ 2 / 2 - p * w * y' + F * y + p ^ 2 * w ^ 2 / 2 ≤
      (y' - p * w) ^ 2 / 2 + F * y := by
  nlinarith [sq_nonneg y]

/-- For real functions the coefficients at `l` and `-l` are conjugate, and the real part of the
sum with weights `i/(m+l)` and `i/(m-l)` has the small factor `2l/(m² - l²)`. -/
theorem pair_cancel (z : ℂ) {m l : ℝ} (h1 : m + l ≠ 0) (h2 : m - l ≠ 0) :
    (Complex.I * z).re / (m + l) + (Complex.I * (starRingEnd ℂ) z).re / (m - l) =
      2 * l * z.im / (m ^ 2 - l ^ 2) := by
  have h3 : m ^ 2 - l ^ 2 ≠ 0 := by
    rw [show m ^ 2 - l ^ 2 = (m + l) * (m - l) by ring]
    exact mul_ne_zero h1 h2
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-- The gain beats all error terms up to `B = 0.12`. -/
theorem depth_constant {B : ℝ} (h0 : 0 < B) (h : B ≤ 0.12) :
    2 * (15.3 + 8.6 + 4.1) * (1 + B ^ 2) + (2 * 93 + 171) * B ^ 2 <
      0.905 * ((1 + B ^ 2) / B) ^ 2 := by
  have hB : B ^ 2 ≤ 0.0144 := by nlinarith
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg B, mul_nonneg (sq_nonneg B) (sub_nonneg.2 hB),
    mul_nonneg (mul_nonneg (sq_nonneg B) (sq_nonneg B)) (sub_nonneg.2 hB)]

end GromovFillingArea.CollarUniform
