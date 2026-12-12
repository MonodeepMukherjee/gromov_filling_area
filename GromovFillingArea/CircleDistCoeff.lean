/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierJordanBound
public import GromovFillingArea.FourierJordanCurve
public import GromovFillingArea.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Fourier coefficients of the circle distance

On the circle of length `2π`, the distance `θ ↦ ‖s - θ‖` to a fixed point `s` has odd
Fourier coefficients

    fourierCoeffOn (0, 2π) (θ ↦ ‖s - θ‖) n = -(ρₙ / 2) · e^{-ins},   n odd,

with `ρₙ = 4 / (π n²)` (`rho`). This is the boundary identity behind the coverage link: on the
boundary of an isometric filling the mixed Fourier map is the Fourier–Jordan curve, traversed
backwards.

Proof: shift the period to `[s - π, s + π]`, substitute `θ = s + t`, fold `[-π, 0]` onto
`[0, π]` and use `∫₀^π t cos (n t) = -2 / n²` (`integral_shift_cos_odd`).
-/

@[expose] public section

noncomputable section

open Complex intervalIntegral

namespace FourierJordan

/-- `∫₀^π cos (n t) = 0` for a positive integer `n`. -/
theorem integral_cos_nat_mul (n : ℕ) (hn : 0 < n) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos (n * t) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hn', integral_cos]
  simp [Real.sin_nat_mul_pi]

/-- `∫₀^π t cos (n t) = -2 / n²` for odd `n`. -/
theorem integral_mul_cos_odd (n : ℕ) (hn : Odd n) :
    ∫ t in (0 : ℝ)..Real.pi, t * Real.cos (n * t) = -2 / (n : ℝ) ^ 2 := by
  have h := integral_shift_cos_odd n hn
  have hc := integral_cos_nat_mul n hn.pos
  have hi1 : IntervalIntegrable (fun t : ℝ => (t - Real.pi / 2) * Real.cos (n * t))
      MeasureTheory.volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => Real.pi / 2 * Real.cos (n * t))
      MeasureTheory.volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hsplit : (fun t : ℝ => t * Real.cos (n * t)) =
      fun t => (t - Real.pi / 2) * Real.cos (n * t) + Real.pi / 2 * Real.cos (n * t) := by
    ext t
    ring
  rw [hsplit, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, h, hc]
  ring

/-- The pointwise fold: `g(-t) + g(t) = 2 |t| cos (n t)` for `g t = |t| e^{-int}`. -/
theorem fold_abs_exp (n : ℕ) (t : ℝ) :
    ((|-t| : ℝ) : ℂ) * exp (-((n : ℂ) * ((-t : ℝ) : ℂ)) * I) +
        ((|t| : ℝ) : ℂ) * exp (-((n : ℂ) * (t : ℂ)) * I) =
      ((2 * |t| * Real.cos (n * t) : ℝ) : ℂ) := by
  rw [abs_neg]
  push_cast
  rw [Complex.cos]
  ring_nf

/-- `∫_{-π}^{π} |t| e^{-int} dt = -4 / n²` for odd `n`. -/
theorem integral_abs_mul_exp_odd (n : ℕ) (hn : Odd n) :
    ∫ t in (-Real.pi)..Real.pi, ((|t| : ℝ) : ℂ) * exp (-((n : ℂ) * (t : ℂ)) * I) =
      ((-4 / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
  set g : ℝ → ℂ := fun t => ((|t| : ℝ) : ℂ) * exp (-((n : ℂ) * (t : ℂ)) * I) with hg
  have hgc : Continuous g := by fun_prop
  have hneg : ∫ t in (-Real.pi)..0, g t = ∫ t in (0 : ℝ)..Real.pi, g (-t) := by
    rw [intervalIntegral.integral_comp_neg]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _), hneg,
    ← intervalIntegral.integral_add
      (f := fun t => g (-t))
      ((hgc.comp continuous_neg).intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
      (hgc.intervalIntegrable 0 Real.pi)]
  have hfold : ∀ t, g (-t) + g t = ((2 * |t| * Real.cos (n * t) : ℝ) : ℂ) := by
    intro t
    simp only [hg]
    have := fold_abs_exp n t
    push_cast at this ⊢
    exact this
  simp_rw [hfold]
  rw [intervalIntegral.integral_ofReal]
  congr 1
  have hcongr : ∫ t in (0 : ℝ)..Real.pi, 2 * |t| * Real.cos (n * t) =
      ∫ t in (0 : ℝ)..Real.pi, 2 * (t * Real.cos (n * t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    simp only [abs_of_nonneg ht.1]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_mul_cos_odd n hn]
  ring

/-- The integrand `‖s - θ‖ e^{-inθ}` of the circle-distance coefficient. -/
def circDistIntegrand (s : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  ((‖((s - θ : ℝ) : Circle2Pi)‖ : ℝ) : ℂ) * exp (-((n : ℂ) * (θ : ℂ)) * I)

theorem circDistIntegrand_periodic (s : ℝ) (n : ℕ) :
    Function.Periodic (circDistIntegrand s n) (2 * Real.pi) := by
  intro θ
  have h1 : ((s - (θ + 2 * Real.pi) : ℝ) : Circle2Pi) = ((s - θ : ℝ) : Circle2Pi) := by
    rw [show s - (θ + 2 * Real.pi) = (s - θ) - 2 * Real.pi by ring, AddCircle.coe_sub,
      AddCircle.coe_period, sub_zero]
  have h2 : exp (-((n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) * I) =
      exp (-((n : ℂ) * (θ : ℂ)) * I) := by
    have : -((n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) * I =
        -((n : ℂ) * (θ : ℂ)) * I + ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast
      ring
    rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  simp only [circDistIntegrand, h1, h2]

theorem continuous_circDistIntegrand (s : ℝ) (n : ℕ) :
    Continuous (circDistIntegrand s n) := by
  unfold circDistIntegrand
  have : Continuous fun θ : ℝ => ‖((s - θ : ℝ) : Circle2Pi)‖ :=
    continuous_norm.comp (AddCircle.continuous_mk' _ |>.comp (by fun_prop))
  fun_prop

/-- On `|t| ≤ π`, `‖s - (s + t)‖ = |t|`. -/
theorem circDistIntegrand_shift (s : ℝ) (n : ℕ) {t : ℝ} (ht : |t| ≤ Real.pi) :
    circDistIntegrand s n (s + t) =
      exp (-((n : ℂ) * (s : ℂ)) * I) * (((|t| : ℝ) : ℂ) * exp (-((n : ℂ) * (t : ℂ)) * I)) := by
  have hn : ‖((-t : ℝ) : Circle2Pi)‖ = |t| := by
    rw [(AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2, abs_neg]
    rw [abs_neg, abs_of_pos Real.two_pi_pos]
    linarith
  simp only [circDistIntegrand, show s - (s + t) = -t by ring, hn]
  push_cast
  rw [show -((n : ℂ) * ((s : ℂ) + t)) * I = -((n : ℂ) * s) * I + -((n : ℂ) * t) * I by ring,
    exp_add]
  ring

/-- **Circle-distance coefficients.** For odd `n`,
`fourierCoeffOn (0, 2π) (θ ↦ ‖s - θ‖) n = -(ρₙ / 2) e^{-ins}`. -/
theorem fourierCoeffOn_circDist (s : ℝ) (n : ℕ) (hn : Odd n) :
    fourierCoeffOn Real.two_pi_pos (fun θ : ℝ => ((‖((s - θ : ℝ) : Circle2Pi)‖ : ℝ) : ℂ)) n =
      ((-(rho n / 2) : ℝ) : ℂ) * ex' (-(n : ℤ)) s := by
  rw [fourierCoeffOn_eq_integral]
  have hint : ∫ x in (0 : ℝ)..2 * Real.pi,
      fourier (-(n : ℤ)) (x : AddCircle (2 * Real.pi - 0)) •
        ((‖((s - x : ℝ) : Circle2Pi)‖ : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..0 + 2 * Real.pi, circDistIntegrand s n x := by
    rw [zero_add]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [fourier_coe_apply, smul_eq_mul, circDistIntegrand, mul_comm, sub_zero]
    congr 1
    congr 1
    have h2 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast
    field_simp
  rw [hint, (circDistIntegrand_periodic s n).intervalIntegral_add_eq 0 (s + -Real.pi),
    show s + -Real.pi + 2 * Real.pi = s + Real.pi by ring,
    ← intervalIntegral.integral_comp_add_left (circDistIntegrand s n) s]
  have hc : ∫ t in (-Real.pi)..Real.pi, circDistIntegrand s n (s + t) =
      ∫ t in (-Real.pi)..Real.pi, exp (-((n : ℂ) * (s : ℂ)) * I) *
        (((|t| : ℝ) : ℂ) * exp (-((n : ℂ) * (t : ℂ)) * I)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    exact circDistIntegrand_shift s n (abs_le.2 ht)
  rw [hc, intervalIntegral.integral_const_mul, integral_abs_mul_exp_odd n hn, ex', rho]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.pos.ne'
  rw [Complex.real_smul, sub_zero]
  push_cast
  rw [show -((n : ℂ) * (s : ℂ)) * I = -(n : ℂ) * s * I by ring]
  field_simp

end FourierJordan
