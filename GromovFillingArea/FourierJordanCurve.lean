/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierMixingMatrix

/-!
# Trigonometric curves dominated by their first mode (Chen–Li–Zhong, Lemma 3.3)

For `z(s) = ∑ₖ aₖ e^{i mₖ s}` with `m₀ = 1`, `m` strictly increasing and the domination
`∑_{k ≥ 1} mₖ ‖aₖ‖ < ‖a₀‖` we prove, with `δ = ‖a₀‖ - ∑_{k≥1} mₖ‖aₖ‖ > 0`:

* `curve_sub_norm_ge`: `δ ‖e^{is} - e^{it}‖ ≤ ‖z s - z t‖`, so `z` is injective on the circle;
* `norm_dcurve_ge`: `δ ≤ ‖z'(s)‖`, so `z` is an immersion;
* `curve_homotopy_ne_zero`: `a₀ e^{is} + τ ∑_{k≥1} aₖ e^{i mₖ s} ≠ 0` for `τ ∈ [0,1]`, the
  homotopy to the unit-speed circle that gives winding number `1`;
* `signedArea_eq`: the Green/shoelace area `½ Im ∫ z̄ z' = π ∑ₖ mₖ ‖aₖ‖²`.

What is not proved here: Jordan's theorem and the identification of the shoelace integral
with the area of the bounded complementary component of the curve.
-/

open MeasureTheory intervalIntegral

@[expose] public section

noncomputable section

namespace FourierJordan

/-- The unit-circle exponential `e^{i n s}`. -/
def ex (n : ℕ) (s : ℝ) : ℂ := Complex.exp ((((n : ℝ) * s : ℝ) : ℂ) * Complex.I)

/-- Integer-frequency exponential `e^{i d s}`. -/
def ex' (d : ℤ) (s : ℝ) : ℂ := Complex.exp ((((d : ℝ) * s : ℝ) : ℂ) * Complex.I)

theorem norm_ex (n : ℕ) (s : ℝ) : ‖ex n s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ex_eq_pow (n : ℕ) (s : ℝ) : ex n s = ex 1 s ^ n := by
  unfold ex
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem continuous_ex (n : ℕ) : Continuous (ex n) := by
  unfold ex
  fun_prop

theorem continuous_ex' (d : ℤ) : Continuous (ex' d) := by
  unfold ex'
  fun_prop

theorem norm_pow_sub_pow_le {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (m : ℕ) :
    ‖x ^ m - y ^ m‖ ≤ m * ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  have h : ‖∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i)‖ ≤ m := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ i ∈ Finset.range m, ‖x ^ i * y ^ (m - 1 - i)‖ = 1 := by
      intro i _
      simp [norm_pow, hx, hy]
    rw [Finset.sum_congr rfl h1]
    simp
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- `‖e^{imσ} - e^{imτ}‖ ≤ m ‖e^{iσ} - e^{iτ}‖`. -/
theorem norm_ex_sub_le (m : ℕ) (σ τ : ℝ) :
    ‖ex m σ - ex m τ‖ ≤ m * ‖ex 1 σ - ex 1 τ‖ := by
  rw [ex_eq_pow m σ, ex_eq_pow m τ]
  exact norm_pow_sub_pow_le (norm_ex 1 σ) (norm_ex 1 τ) m

/-- The trigonometric curve `∑ₖ aₖ e^{i mₖ s}`. -/
def curve (a : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) (s : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, a k * ex (m k) s

/-- Its derivative `∑ₖ aₖ (i mₖ) e^{i mₖ s}`. -/
def dcurve (a : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) (s : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, a k * ((m k : ℂ) * Complex.I) * ex (m k) s

/-- The domination gap `δ = ‖a₀‖ - ∑_{k ≥ 1} mₖ ‖aₖ‖`. -/
def gap (a : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) : ℝ :=
  ‖a 0‖ - ∑ k ∈ Finset.Ico 1 N, (m k : ℝ) * ‖a k‖

theorem curve_split {a : ℕ → ℂ} {m : ℕ → ℕ} {N : ℕ} (hN : 1 ≤ N) (hm0 : m 0 = 1) (s : ℝ) :
    curve a m N s = a 0 * ex 1 s + ∑ k ∈ Finset.Ico 1 N, a k * ex (m k) s := by
  unfold curve
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hm0]

/-- **Quantitative embedding bound.** -/
theorem curve_sub_norm_ge {a : ℕ → ℂ} {m : ℕ → ℕ} {N : ℕ} (hN : 1 ≤ N) (hm0 : m 0 = 1)
    (s t : ℝ) :
    gap a m N * ‖ex 1 s - ex 1 t‖ ≤ ‖curve a m N s - curve a m N t‖ := by
  rw [curve_split hN hm0, curve_split hN hm0]
  have hrest : ‖∑ k ∈ Finset.Ico 1 N, (a k * ex (m k) s - a k * ex (m k) t)‖ ≤
      (∑ k ∈ Finset.Ico 1 N, (m k : ℝ) * ‖a k‖) * ‖ex 1 s - ex 1 t‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_sub, norm_mul]
    have := norm_ex_sub_le (m k) s t
    calc ‖a k‖ * ‖ex (m k) s - ex (m k) t‖ ≤ ‖a k‖ * (m k * ‖ex 1 s - ex 1 t‖) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = (m k : ℝ) * ‖a k‖ * ‖ex 1 s - ex 1 t‖ := by ring
  have hfirst : ‖a 0 * ex 1 s - a 0 * ex 1 t‖ = ‖a 0‖ * ‖ex 1 s - ex 1 t‖ := by
    rw [← mul_sub, norm_mul]
  have hsum : a 0 * ex 1 s + ∑ k ∈ Finset.Ico 1 N, a k * ex (m k) s -
      (a 0 * ex 1 t + ∑ k ∈ Finset.Ico 1 N, a k * ex (m k) t) =
      (a 0 * ex 1 s - a 0 * ex 1 t) +
        ∑ k ∈ Finset.Ico 1 N, (a k * ex (m k) s - a k * ex (m k) t) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsum]
  have htri := norm_sub_le ((a 0 * ex 1 s - a 0 * ex 1 t) +
    ∑ k ∈ Finset.Ico 1 N, (a k * ex (m k) s - a k * ex (m k) t))
    (∑ k ∈ Finset.Ico 1 N, (a k * ex (m k) s - a k * ex (m k) t))
  rw [add_sub_cancel_right] at htri
  unfold gap
  nlinarith [hfirst, hrest, htri]

/-- The curve is injective on the circle: equal values force equal angles. -/
theorem ex_eq_of_curve_eq {a : ℕ → ℂ} {m : ℕ → ℕ} {N : ℕ} (hN : 1 ≤ N) (hm0 : m 0 = 1)
    (hdom : 0 < gap a m N) {s t : ℝ} (h : curve a m N s = curve a m N t) :
    ex 1 s = ex 1 t := by
  have := curve_sub_norm_ge (a := a) (m := m) (N := N) hN hm0 s t
  rw [h, sub_self, norm_zero] at this
  have h0 : ‖ex 1 s - ex 1 t‖ ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos hdom hc]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- The derivative never vanishes: `‖z'(s)‖ ≥ δ`. -/
theorem norm_dcurve_ge {a : ℕ → ℂ} {m : ℕ → ℕ} {N : ℕ} (hN : 1 ≤ N) (hm0 : m 0 = 1)
    (s : ℝ) : gap a m N ≤ ‖dcurve a m N s‖ := by
  have hsplit : dcurve a m N s = a 0 * ((1 : ℂ) * Complex.I) * ex 1 s +
      ∑ k ∈ Finset.Ico 1 N, a k * ((m k : ℂ) * Complex.I) * ex (m k) s := by
    unfold dcurve
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hm0]
    simp
  have hrest : ‖∑ k ∈ Finset.Ico 1 N, a k * ((m k : ℂ) * Complex.I) * ex (m k) s‖ ≤
      ∑ k ∈ Finset.Ico 1 N, (m k : ℝ) * ‖a k‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_ex]
    simp [mul_comm]
  have hfirst : ‖a 0 * ((1 : ℂ) * Complex.I) * ex 1 s‖ = ‖a 0‖ := by
    rw [norm_mul, norm_mul, norm_ex]
    simp
  have htri := norm_sub_le (dcurve a m N s)
    (∑ k ∈ Finset.Ico 1 N, a k * ((m k : ℂ) * Complex.I) * ex (m k) s)
  rw [hsplit, add_sub_cancel_right] at htri
  unfold gap
  rw [hsplit]
  linarith

/-- The straight-line homotopy to the unit circle avoids the origin: winding number `1`. -/
theorem curve_homotopy_ne_zero {a : ℕ → ℂ} {m : ℕ → ℕ} {N : ℕ}
    (hm1 : ∀ k, 1 ≤ k → 1 ≤ m k) (hdom : 0 < gap a m N) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (s : ℝ) :
    a 0 * ex 1 s + (τ : ℂ) * ∑ k ∈ Finset.Ico 1 N, a k * ex (m k) s ≠ 0 := by
  intro h
  have h2 : a 0 * ex 1 s = -((τ : ℂ) * ∑ k ∈ Finset.Ico 1 N, a k * ex (m k) s) :=
    eq_neg_of_add_eq_zero_left h
  have hn : ‖a 0‖ = τ * ‖∑ k ∈ Finset.Ico 1 N, a k * ex (m k) s‖ := by
    have := congrArg norm h2
    rw [norm_mul, norm_ex, mul_one, norm_neg, norm_mul] at this
    simpa [abs_of_nonneg h0] using this
  have hb : ‖∑ k ∈ Finset.Ico 1 N, a k * ex (m k) s‖ ≤
      ∑ k ∈ Finset.Ico 1 N, (m k : ℝ) * ‖a k‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_mul, norm_ex, mul_one]
    have hk1 : (1 : ℝ) ≤ m k := by
      have := hm1 k (Finset.mem_Ico.1 hk).1
      exact_mod_cast this
    nlinarith [norm_nonneg (a k)]
  have hnn : 0 ≤ ‖∑ k ∈ Finset.Ico 1 N, a k * ex (m k) s‖ := norm_nonneg _
  unfold gap at hdom
  nlinarith

theorem integral_ex' (d : ℤ) :
    ∫ s in (0 : ℝ)..2 * Real.pi, ex' d s =
      if d = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [ex']
  · rw [ite_eq_right hd]
    have hc : ((d : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hd) Complex.I_ne_zero
    have h : ∀ s : ℝ, ex' d s = Complex.exp (((d : ℂ) * Complex.I) * (s : ℂ)) := fun s => by
      unfold ex'
      push_cast
      ring_nf
    simp_rw [h]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (((d : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I d]
      congr 1
      push_cast
      ring
    rw [h1]
    simp

theorem conj_ex_mul (n n' : ℕ) (s : ℝ) :
    (starRingEnd ℂ) (ex n s) * ex n' s = ex' ((n' : ℤ) - n) s := by
  unfold ex ex'
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The shoelace integral `∫ z̄ z'` equals `2π i ∑ mₖ ‖aₖ‖²`. -/
theorem integral_conj_curve_mul_dcurve {a : ℕ → ℂ} {m : ℕ → ℕ} (N : ℕ)
    (hinj : Function.Injective m) :
    ∫ s in (0 : ℝ)..2 * Real.pi, (starRingEnd ℂ) (curve a m N s) * dcurve a m N s =
      ((2 * Real.pi * ∑ k ∈ Finset.range N, (m k : ℝ) * ‖a k‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
  have expand : ∀ s : ℝ, (starRingEnd ℂ) (curve a m N s) * dcurve a m N s =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        ((starRingEnd ℂ) (a k) * (a l * ((m l : ℂ) * Complex.I))) *
          ex' ((m l : ℤ) - m k) s := by
    intro s
    unfold curve dcurve
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, ← conj_ex_mul (m k) (m l) s]
    ring
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum]
  · have inner : ∀ k ∈ Finset.range N,
        ∫ s in (0 : ℝ)..2 * Real.pi, ∑ l ∈ Finset.range N,
          ((starRingEnd ℂ) (a k) * (a l * ((m l : ℂ) * Complex.I))) *
            ex' ((m l : ℤ) - m k) s =
        ((starRingEnd ℂ) (a k) * (a k * ((m k : ℂ) * Complex.I))) *
          ((2 * Real.pi : ℝ) : ℂ) := by
      intro k hk
      rw [intervalIntegral.integral_finsetSum]
      · have : ∀ l ∈ Finset.range N,
            ∫ s in (0 : ℝ)..2 * Real.pi,
              ((starRingEnd ℂ) (a k) * (a l * ((m l : ℂ) * Complex.I))) *
                ex' ((m l : ℤ) - m k) s =
            if l = k then ((starRingEnd ℂ) (a k) * (a l * ((m l : ℂ) * Complex.I))) *
              ((2 * Real.pi : ℝ) : ℂ) else 0 := by
          intro l _
          rw [intervalIntegral.integral_const_mul, integral_ex']
          by_cases hl : l = k
          · subst hl; simp
          · have : (m l : ℤ) - m k ≠ 0 := by
              intro h0
              exact hl (hinj (by exact_mod_cast sub_eq_zero.1 h0))
            simp [this, hl]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq', ite_eq_left hk]
      · intro l _
        exact (continuous_const.mul (continuous_ex' _)).intervalIntegrable _ _
    rw [Finset.sum_congr rfl inner]
    have : ∀ k ∈ Finset.range N,
        ((starRingEnd ℂ) (a k) * (a k * ((m k : ℂ) * Complex.I))) *
          ((2 * Real.pi : ℝ) : ℂ) =
        (((2 * Real.pi * ((m k : ℝ) * ‖a k‖ ^ 2) : ℝ) : ℂ)) * Complex.I := by
      intro k _
      have h : (starRingEnd ℂ) (a k) * a k = ((‖a k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (starRingEnd ℂ) (a k) * (a k * ((m k : ℂ) * Complex.I)) * ((2 * Real.pi : ℝ) : ℂ)
          = ((starRingEnd ℂ) (a k) * a k) * (m k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) *
              Complex.I := by ring
        _ = _ := by rw [h]; push_cast; ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    push_cast
    rw [← Finset.mul_sum]
  · intro k _
    refine (continuous_finsetSum _ fun l _ => ?_).intervalIntegrable _ _
    exact continuous_const.mul (continuous_ex' _)

/-- The shoelace area of the curve. -/
def signedArea (a : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) : ℝ :=
  (1 / 2) * (∫ s in (0 : ℝ)..2 * Real.pi,
    (starRingEnd ℂ) (curve a m N s) * dcurve a m N s).im

/-- **Green/shoelace area:** `½ Im ∫ z̄ z' = π ∑ₖ mₖ ‖aₖ‖²`. -/
theorem signedArea_eq {a : ℕ → ℂ} {m : ℕ → ℕ} (N : ℕ) (hinj : Function.Injective m) :
    signedArea a m N = Real.pi * ∑ k ∈ Finset.range N, (m k : ℝ) * ‖a k‖ ^ 2 := by
  unfold signedArea
  rw [integral_conj_curve_mul_dcurve N hinj]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

end FourierJordan

end

end
