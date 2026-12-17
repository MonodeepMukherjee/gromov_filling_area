module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cheeger's Isoperimetric Constant & Spectral Gap Inequality (`λ₁(M, g) ≥ h(M, g)² / 4`)

Formalizes Cheeger's spectral gap inequality and its bridge to Yang–Yau area bounds:
1. `cheeger_coarea_cauchy_schwarz_step`: From the coarea isoperimetric inequality
   `h * normSq ≤ 2 * norm * gradNorm` (with `0 ≤ h`, `0 < norm`, `normSq = norm ^ 2`,
   `gradSq = gradNorm ^ 2`), proves `(h ^ 2 / 4) * normSq ≤ gradSq`.
2. `cheeger_spectral_gap_lower_bound`: Dividing by `0 < normSq` yields Cheeger's
   inequality `h ^ 2 / 4 ≤ gradSq / normSq = λ₁(M, g)`.
3. `cheeger_yang_yau_area_bottleneck_bound`: Combining Cheeger's `h ^ 2 / 4 ≤ λ₁` with
   Hersch–Yang–Yau `λ₁ * areaM ≤ 8 * π * d` (`0 ≤ areaM`) yields
   `h ^ 2 * areaM ≤ 32 * π * d`, bounding the Cheeger bottleneck above by area.
-/

@[expose] public section

namespace GromovFillingArea.CheegerSpectralGap

/-- **Coarea + Cauchy–Schwarz Step for Cheeger's Inequality:**
    If `0 ≤ h`, `0 ≤ norm`, `0 ≤ gradNorm`, `normSq = norm ^ 2`, `gradSq = gradNorm ^ 2`,
    and `h * normSq ≤ 2 * norm * gradNorm`, then `(h ^ 2 / 4) * normSq ≤ gradSq`. -/
theorem cheeger_coarea_cauchy_schwarz_step (h norm gradNorm normSq gradSq : ℝ)
    (hh : 0 ≤ h)
    (hnorm : 0 ≤ norm)
    (hgrad : 0 ≤ gradNorm)
    (h_nsq : normSq = norm ^ 2)
    (h_gsq : gradSq = gradNorm ^ 2)
    (h_coarea : h * normSq ≤ 2 * norm * gradNorm) :
    (h ^ 2 / 4) * normSq ≤ gradSq := by
  have h_lhs_nonneg : 0 ≤ h * normSq := by
    rw [h_nsq]
    positivity
  have h_sq : (h * normSq) ^ 2 ≤ (2 * norm * gradNorm) ^ 2 := by nlinarith
  have h_expand : h ^ 2 * normSq * normSq ≤ 4 * gradSq * normSq := by
    calc
      h ^ 2 * normSq * normSq = (h * normSq) ^ 2 := by ring
      _ ≤ (2 * norm * gradNorm) ^ 2 := h_sq
      _ = 4 * (gradNorm ^ 2) * (norm ^ 2) := by ring
      _ = 4 * gradSq * normSq := by rw [← h_gsq, ← h_nsq]
  by_cases h0 : norm = 0
  · rw [h_nsq, h0]
    simp [h_gsq]
    positivity
  · have h_norm_pos : LT.lt 0 norm := lt_of_le_of_ne hnorm (Ne.symm h0)
    have h_nsq_pos : LT.lt 0 normSq := by
      rw [h_nsq]
      positivity
    have h_cancel : h ^ 2 * normSq ≤ 4 * gradSq :=
      le_of_mul_le_mul_right h_expand h_nsq_pos
    linarith

/-- **Cheeger's Spectral Gap Inequality (`h² / 4 ≤ λ₁`):**
    If `0 < normSq`, `(h ^ 2 / 4) * normSq ≤ gradSq`, and `λ₁ = gradSq / normSq`,
    then `h ^ 2 / 4 ≤ λ₁`. -/
theorem cheeger_spectral_gap_lower_bound (h normSq gradSq lam1 : ℝ)
    (h_nsq_pos : LT.lt 0 normSq)
    (h_step : (h ^ 2 / 4) * normSq ≤ gradSq)
    (h_rayleigh : lam1 = gradSq / normSq) :
    h ^ 2 / 4 ≤ lam1 := by
  rw [h_rayleigh, le_div_iff₀ h_nsq_pos]
  exact h_step

/-- **Combined Cheeger–Yang–Yau Area-Bottleneck Ceiling (`h² * Area ≤ 32 * π * d`):**
    Chaining Cheeger's `h ^ 2 / 4 ≤ λ₁` with Hersch–Yang–Yau `λ₁ * areaM ≤ 8 * π * d`
    (for `0 ≤ areaM`) forces `h ^ 2 * areaM ≤ 32 * π * d`. -/
theorem cheeger_yang_yau_area_bottleneck_bound (piVal h lam1 areaM d : ℝ)
    (hArea : 0 ≤ areaM)
    (h_cheeger : h ^ 2 / 4 ≤ lam1)
    (h_yy : lam1 * areaM ≤ 8 * piVal * d) :
    h ^ 2 * areaM ≤ 32 * piVal * d := by
  have h1 : (h ^ 2 / 4) * areaM ≤ lam1 * areaM :=
    mul_le_mul_of_nonneg_right h_cheeger hArea
  linarith

end GromovFillingArea.CheegerSpectralGap
