/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.OddEnergyHalf
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Odd-mode gradient energy on the circle (step M2d)

Step M2d of `plans/clz_unconditional_route.md`. Write the gradient field of the family as
`v(θ) = (a θ, b θ)` on `AddCircle T`, with `a² + b² ≤ 1` (the Euclidean pulled-back metric).
With `pₖ, qₖ` the `(2k+1)`-th Fourier coefficients of `a, b` (`fourierCoeff`), Parseval
(`hasSum_sq_fourierCoeff`) and M2a (`odd_pos_energy_le`) give

    ∑ₖ (‖pₖ‖² + ‖qₖ‖²) ≤ 1/2 · ∫ (a² + b²) ≤ 1/2,

i.e. `∑ₖ (‖pₖ‖² + ‖qₖ‖²) / 2 ≤ 1/4`. By M2c (`OddModeAE`) the `pₖ, qₖ` are the partial
derivatives of the odd Fourier modes at a.e. point, so with M1 this bounds `∑ⱼ J₂ Gⱼ`.

* `fourierCoeff_ofReal_neg`: coefficients of a real function are conjugate-symmetric;
* `odd_energy_le`: odd positive modes carry at most half of `∫ g²`;
* `odd_gradient_energy_le`: the two-component bound above.
-/

@[expose] public section

noncomputable section

open MeasureTheory AddCircle ComplexConjugate

namespace FourierJordan

variable {T : ℝ} [hT : Fact (0 < T)]

/-- Fourier coefficients of a real-valued function are conjugate-symmetric. -/
theorem fourierCoeff_ofReal_neg (g : AddCircle T → ℝ) (n : ℤ) :
    fourierCoeff (fun t => (g t : ℂ)) (-n) = conj (fourierCoeff (fun t => (g t : ℂ)) n) := by
  simp only [fourierCoeff, neg_neg, smul_eq_mul]
  rw [← integral_conj]
  congr 1
  ext t
  simp

/-- **Parseval + M2a.** For a square-integrable real function `g` on the circle, the odd positive
modes carry at most half of `∫ g²`. -/
theorem odd_energy_le (g : AddCircle T → ℝ)
    (hg : MemLp (fun t => (g t : ℂ)) 2 haarAddCircle) :
    Summable (fun k : ℕ => ‖fourierCoeff (fun t => (g t : ℂ)) (2 * (k : ℤ) + 1)‖ ^ 2) ∧
      ∑' k : ℕ, ‖fourierCoeff (fun t => (g t : ℂ)) (2 * (k : ℤ) + 1)‖ ^ 2 ≤
        (∫ t, g t ^ 2 ∂haarAddCircle) / 2 := by
  have h := hasSum_sq_fourierCoeff (hg.toLp _)
  have hc : ∀ i, fourierCoeff (hg.toLp _) i = fourierCoeff (fun t => (g t : ℂ)) i :=
    fun i => integral_congr_ae (hg.coeFn_toLp.mono fun t ht => by simp only [ht])
  have hI : ∫ t, ‖(hg.toLp _ : AddCircle T → ℂ) t‖ ^ 2 ∂haarAddCircle =
      ∫ t, g t ^ 2 ∂haarAddCircle :=
    integral_congr_ae (hg.coeFn_toLp.mono fun t ht => by simp [ht, Complex.norm_real])
  simp only [hc, hI] at h
  exact odd_pos_energy_le h fun n => by rw [fourierCoeff_ofReal_neg, Complex.norm_conj]

/-- A real function bounded by `1` in absolute value is in `L²` of the circle. -/
theorem memLp_ofReal_of_abs_le (g : AddCircle T → ℝ) (hm : AEStronglyMeasurable g haarAddCircle)
    (hb : ∀ t, |g t| ≤ 1) : MemLp (fun t => (g t : ℂ)) 2 haarAddCircle :=
  MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) 1
    (ae_of_all _ fun t => by simpa [Complex.norm_real] using hb t)

/-- **M2d.** If `a² + b² ≤ 1` pointwise, the odd positive Fourier modes of `a` and `b` carry total
energy at most `1/2`. -/
theorem odd_gradient_energy_le (a b : AddCircle T → ℝ)
    (ha : AEStronglyMeasurable a haarAddCircle) (hb : AEStronglyMeasurable b haarAddCircle)
    (hab : ∀ t, a t ^ 2 + b t ^ 2 ≤ 1) :
    ∑' k : ℕ, (‖fourierCoeff (fun t => (a t : ℂ)) (2 * (k : ℤ) + 1)‖ ^ 2 +
      ‖fourierCoeff (fun t => (b t : ℂ)) (2 * (k : ℤ) + 1)‖ ^ 2) ≤ 1 / 2 := by
  have hA : ∀ t, |a t| ≤ 1 := fun t => abs_le_one_iff_mul_self_le_one.2 (by
    nlinarith [hab t, sq_nonneg (b t)])
  have hB : ∀ t, |b t| ≤ 1 := fun t => abs_le_one_iff_mul_self_le_one.2 (by
    nlinarith [hab t, sq_nonneg (a t)])
  obtain ⟨sa, ea⟩ := odd_energy_le a (memLp_ofReal_of_abs_le a ha hA)
  obtain ⟨sb, eb⟩ := odd_energy_le b (memLp_ofReal_of_abs_le b hb hB)
  have ia : Integrable (fun t => a t ^ 2) haarAddCircle :=
    Integrable.of_bound (ha.pow 2) 1 (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hA t))
  have ib : Integrable (fun t => b t ^ 2) haarAddCircle :=
    Integrable.of_bound (hb.pow 2) 1 (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hB t))
  have htot : ∫ t, a t ^ 2 ∂haarAddCircle + ∫ t, b t ^ 2 ∂haarAddCircle ≤ 1 := by
    rw [← integral_add ia ib]
    have hle : ∫ t, (a t ^ 2 + b t ^ 2) ∂(haarAddCircle (T := T)) ≤
        ∫ _t, (1 : ℝ) ∂(haarAddCircle (T := T)) :=
      integral_mono (ia.add ib) (integrable_const (1 : ℝ)) fun t => hab t
    have h1 : ∫ _t, (1 : ℝ) ∂(haarAddCircle (T := T)) = 1 := by
      rw [intervalIntegral.integral_const, probReal_univ, one_smul]
    exact hle.trans h1.le
  rw [sa.tsum_add sb]
  linarith

end FourierJordan
