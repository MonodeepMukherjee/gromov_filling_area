/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierWindFubini

/-!
# The analytic winding number is an integer

For a `C¹` closed curve `z` avoiding `y`, `windNumber z z' y ∈ ℤ`. Proof: with
`g t = ∫₀ᵗ z'/(z - y)`, the function `exp (-g t) * (z t - y)` has zero derivative, so
`exp (g (2π)) = 1`.
-/

@[expose] public section

open MeasureTheory Set

namespace FourierJordan

theorem windNumber_isInt {z z' : ℝ → ℂ} (hz : ∀ s, HasDerivAt z (z' s) s)
    (hz' : Continuous z') (hper : z (2 * Real.pi) = z 0) {y : ℂ} (hy : ∀ s, z s ≠ y) :
    ∃ n : ℤ, windNumber z z' y = n := by
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun s => (hz s).continuousAt
  set h : ℝ → ℂ := fun s => z' s / (z s - y) with hh
  have hhc : Continuous h := hz'.div (hzc.sub continuous_const) fun s => sub_ne_zero.2 (hy s)
  set g : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, h s with hg
  have hgd : ∀ t, HasDerivAt g (h t) t := fun t =>
    (hhc.integral_hasStrictDerivAt 0 t).hasDerivAt
  set F : ℝ → ℂ := fun t => Complex.exp (-g t) * (z t - y) with hF
  have hFd : ∀ t, HasDerivAt F 0 t := by
    intro t
    have h1 := (((hgd t).neg).cexp).mul ((hz t).sub_const y)
    refine h1.congr_deriv ?_
    have hne : z t - y ≠ 0 := sub_ne_zero.2 (hy t)
    simp only [hh]
    field_simp
    ring
  have hconst : F (2 * Real.pi) = F 0 :=
    is_const_of_deriv_eq_zero (fun t => (hFd t).differentiableAt)
      (fun t => (hFd t).deriv) _ _
  have hg0 : g 0 = 0 := by simp [hg]
  have hexp : Complex.exp (-g (2 * Real.pi)) = 1 := by
    have hne : z 0 - y ≠ 0 := sub_ne_zero.2 (hy 0)
    simp only [hF, hper, hg0, neg_zero, Complex.exp_zero, one_mul] at hconst
    exact (mul_eq_right₀ hne).1 hconst
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
  refine ⟨-n, ?_⟩
  have hgv : g (2 * Real.pi) = (-n : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; linear_combination -hn
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  unfold windNumber
  change (g (2 * Real.pi)).im / (2 * Real.pi) = _
  rw [hgv]
  simp [Complex.mul_im]
  field_simp

end FourierJordan
