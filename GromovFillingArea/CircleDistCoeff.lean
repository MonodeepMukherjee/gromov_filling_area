/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierJordanBound
public import GromovFillingArea.FourierJordanCurve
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
    ← intervalIntegral.integral_add ((hgc.comp continuous_neg).intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _)]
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

end FourierJordan
