/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierJordanCurve

/-!
# Angular integral of the Cauchy kernel (stage A of `shoelace_le`)

For `z ≠ 0` and `r ≥ 0`,
`∫₀^{2π} dθ / (z - r e^{iθ})` equals `2π / z` if `r < ‖z‖` and `0` if `r > ‖z‖`.

This is the radial identity behind the Cauchy transform of a disk,
`∫_{D_R} dA(y) / (z - y) = π z̄` for `‖z‖ < R`, and hence behind the Green formula
`∫_ℂ wind(γ, y) dA(y) = ½ Im ∮ γ̄ dγ` used to identify the shoelace area of a closed curve with
the area it encloses. The proof avoids series/integral interchange: it uses the finite geometric
sum `1/(1 - x) = ∑_{n<K} xⁿ + x^K/(1 - x)` and lets `K → ∞`.
-/

open MeasureTheory intervalIntegral Filter Topology

@[expose] public section

noncomputable section

namespace FourierJordan

theorem norm_ex' (d : ℤ) (s : ℝ) : ‖ex' d s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ex'_pow (d : ℤ) (n : ℕ) (s : ℝ) : ex' d s ^ n = ex' ((n : ℤ) * d) s := by
  unfold ex'
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem ex'_mul_neg (s : ℝ) : ex' 1 s * ex' (-1) s = 1 := by
  unfold ex'
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  simp

theorem integral_pow_ex' (c : ℂ) {d : ℤ} (hd : d ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, (c * ex' d θ) ^ n = 0 := by
  have h : ∀ θ : ℝ, (c * ex' d θ) ^ n = c ^ n * ex' ((n : ℤ) * d) θ := fun θ => by
    rw [mul_pow, ex'_pow]
  simp_rw [h]
  have hnd : (n : ℤ) * d ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : n ≠ 0)) hd
  rw [intervalIntegral.integral_const_mul, integral_ex', ite_eq_right hnd, mul_zero]

theorem integral_inv_one_sub_aux (c : ℂ) {d : ℤ} (hd : d ≠ 0) (hc : ‖c‖ < 1) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, 1 / (1 - c * ex' d θ) = ((2 * Real.pi : ℝ) : ℂ) := by
  have hq : ∀ θ : ℝ, ‖c * ex' d θ‖ = ‖c‖ := fun θ => by rw [norm_mul, norm_ex', mul_one]
  have hne : ∀ θ : ℝ, 1 - c * ex' d θ ≠ 0 := fun θ h => by
    have h1 : c * ex' d θ = 1 := by linear_combination -h
    have h2 := hq θ
    rw [h1, norm_one] at h2
    linarith
  have hcont : Continuous fun θ : ℝ => c * ex' d θ := continuous_const.mul (continuous_ex' d)
  have hden : Continuous fun θ : ℝ => 1 - c * ex' d θ := continuous_const.sub hcont
  have key : ∀ (K : ℕ) (θ : ℝ), 1 / (1 - c * ex' d θ) =
      ∑ n ∈ Finset.range K, (c * ex' d θ) ^ n + (c * ex' d θ) ^ K / (1 - c * ex' d θ) := by
    intro K θ
    have h1 := hne θ
    have hg := geom_sum_mul (c * ex' d θ) K
    have e : (∑ n ∈ Finset.range K, (c * ex' d θ) ^ n + (c * ex' d θ) ^ K / (1 - c * ex' d θ)) *
        (1 - c * ex' d θ) = 1 := by
      rw [add_mul, div_mul_cancel₀ _ h1]
      linear_combination (-1 : ℂ) * hg
    exact (eq_one_div_of_mul_eq_one_left e).symm
  -- error bound for every `K`
  have hbound : ∀ K : ℕ, ‖(∫ θ in (0 : ℝ)..2 * Real.pi, 1 / (1 - c * ex' d θ)) -
      ((2 * Real.pi : ℝ) : ℂ)‖ ≤ ‖c‖ ^ (K + 1) / (1 - ‖c‖) * (2 * Real.pi) := by
    intro K
    have hrem : Continuous fun θ : ℝ => (c * ex' d θ) ^ (K + 1) / (1 - c * ex' d θ) :=
      (hcont.pow _).div hden hne
    have hsum : ∀ n : ℕ, Continuous fun θ : ℝ => (c * ex' d θ) ^ n := fun n => hcont.pow n
    have h1 : ∫ θ in (0 : ℝ)..2 * Real.pi, 1 / (1 - c * ex' d θ) =
        ((2 * Real.pi : ℝ) : ℂ) +
          ∫ θ in (0 : ℝ)..2 * Real.pi, (c * ex' d θ) ^ (K + 1) / (1 - c * ex' d θ) := by
      simp_rw [key (K + 1)]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_finsetSum]
      · rw [Finset.sum_range_succ']
        have h0 : ∀ n ∈ Finset.range K,
            ∫ θ in (0 : ℝ)..2 * Real.pi, (c * ex' d θ) ^ (n + 1) = 0 :=
          fun n _ => integral_pow_ex' c hd (by omega)
        rw [Finset.sum_congr rfl h0]
        simp
      · intro n _
        exact (hsum n).intervalIntegrable _ _
      · exact (continuous_finsetSum _ fun n _ => hsum n).intervalIntegrable _ _
      · exact hrem.intervalIntegrable _ _
    rw [h1, add_sub_cancel_left]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2 * Real.pi) (C := ‖c‖ ^ (K + 1) / (1 - ‖c‖))
      (f := fun θ : ℝ => (c * ex' d θ) ^ (K + 1) / (1 - c * ex' d θ)) (fun θ _ => by
        rw [norm_div, norm_pow, hq θ]
        have h2 : 1 - ‖c‖ ≤ ‖1 - c * ex' d θ‖ := by
          have := norm_sub_norm_le (1 : ℂ) (c * ex' d θ)
          rw [norm_one, hq θ] at this
          exact this
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) h2)
    have h3 : |2 * Real.pi - 0| = 2 * Real.pi := by
      rw [sub_zero]
      exact abs_of_pos (by positivity)
    rwa [h3] at hb
  have hlim : Tendsto (fun K : ℕ => ‖c‖ ^ (K + 1) / (1 - ‖c‖) * (2 * Real.pi)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun K : ℕ => ‖c‖ ^ (K + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) hc).comp (tendsto_add_atTop_nat 1)
    simpa using (h0.div_const (1 - ‖c‖)).mul_const (2 * Real.pi)
  have hz : ‖(∫ θ in (0 : ℝ)..2 * Real.pi, 1 / (1 - c * ex' d θ)) -
      ((2 * Real.pi : ℝ) : ℂ)‖ ≤ 0 := ge_of_tendsto' hlim hbound
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hz)

/-- `∫₀^{2π} dθ / (1 - w e^{iθ}) = 2π` for `‖w‖ < 1`. -/
theorem integral_inv_one_sub_of_lt {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, 1 / (1 - w * ex' 1 θ) = ((2 * Real.pi : ℝ) : ℂ) :=
  integral_inv_one_sub_aux w one_ne_zero hw

/-- `∫₀^{2π} dθ / (1 - w e^{iθ}) = 0` for `‖w‖ > 1`. -/
theorem integral_inv_one_sub_of_gt {w : ℂ} (hw : 1 < ‖w‖) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, 1 / (1 - w * ex' 1 θ) = 0 := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    linarith
  have hp : ‖w⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hw
  have hid : ∀ θ : ℝ, 1 / (1 - w * ex' 1 θ) = 1 - 1 / (1 - w⁻¹ * ex' (-1) θ) := by
    intro θ
    set q := w * ex' 1 θ with hq
    set p := w⁻¹ * ex' (-1) θ with hpdef
    have hpq : q * p = 1 := by
      rw [hq, hpdef]
      calc w * ex' 1 θ * (w⁻¹ * ex' (-1) θ) = (w * w⁻¹) * (ex' 1 θ * ex' (-1) θ) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hw0, ex'_mul_neg, mul_one]
    have hqn : ‖q‖ = ‖w‖ := by rw [hq, norm_mul, norm_ex', mul_one]
    have hpn : ‖p‖ = ‖w⁻¹‖ := by rw [hpdef, norm_mul, norm_ex', mul_one]
    have h1q : 1 - q ≠ 0 := fun h => by
      have : q = 1 := by linear_combination -h
      rw [this, norm_one] at hqn
      linarith
    have h1p : 1 - p ≠ 0 := fun h => by
      have : p = 1 := by linear_combination -h
      rw [this, norm_one] at hpn
      linarith
    clear_value q p
    have h : 1 / (1 - p) * (1 - p) = 1 := one_div_mul_cancel h1p
    have e : (1 - 1 / (1 - p)) * (1 - q) = 1 := by
      linear_combination q * h + (1 / (1 - p)) * hpq
    exact (eq_one_div_of_mul_eq_one_left e).symm
  simp_rw [hid]
  have hcp : Continuous fun θ : ℝ => 1 / (1 - w⁻¹ * ex' (-1) θ) := by
    refine continuous_const.div (continuous_const.sub
      (continuous_const.mul (continuous_ex' (-1)))) fun θ h => ?_
    have h2 : w⁻¹ * ex' (-1) θ = 1 := by linear_combination -h
    have h3 : ‖w⁻¹ * ex' (-1) θ‖ = ‖w⁻¹‖ := by rw [norm_mul, norm_ex', mul_one]
    rw [h2, norm_one] at h3
    linarith
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcp.intervalIntegrable _ _),
    integral_inv_one_sub_aux w⁻¹ (by norm_num) hp]
  simp

/-- Radial integral inside the circle: `∫₀^{2π} dθ / (z - r e^{iθ}) = 2π / z` for `r < ‖z‖`. -/
theorem integral_inv_sub_of_lt {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : r < ‖z‖) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, 1 / (z - (r : ℂ) * ex' 1 θ) = ((2 * Real.pi : ℝ) : ℂ) / z := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    linarith
  have h : ∀ θ : ℝ, 1 / (z - (r : ℂ) * ex' 1 θ) = z⁻¹ * (1 / (1 - ((r : ℂ) / z) * ex' 1 θ)) := by
    intro θ
    field_simp
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_inv_one_sub_of_lt, div_eq_inv_mul]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  exact (div_lt_one (by linarith)).2 hz

/-- Radial integral outside the circle: `∫₀^{2π} dθ / (z - r e^{iθ}) = 0` for `‖z‖ < r`. -/
theorem integral_inv_sub_of_gt {z : ℂ} {r : ℝ} (hz0 : z ≠ 0) (hz : ‖z‖ < r) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, 1 / (z - (r : ℂ) * ex' 1 θ) = 0 := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg z) hz
  have h : ∀ θ : ℝ, 1 / (z - (r : ℂ) * ex' 1 θ) = z⁻¹ * (1 / (1 - ((r : ℂ) / z) * ex' 1 θ)) := by
    intro θ
    field_simp
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_inv_one_sub_of_gt, mul_zero]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  exact (one_lt_div (by positivity)).2 hz

end FourierJordan

end

end
