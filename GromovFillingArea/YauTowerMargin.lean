/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# The margin formula for towers of great spheres is positive

The numerical study `visualizations/yau_saddle` predicts the lowest eigenvalue beyond the
coordinates of Lawson's surface `ξ(m-1, k-1)`, for large `m`, as `2 + 3 (S₂ - S₁) / m` with
`S_j = ∑_{d=1}^{2k-1} cos (π j d / k) log (2 sin (π d / 2k))`.

This file proves that the correction is positive for every `k ≥ 2`, so the formula never predicts
a violation of Yau's conjecture. **The formula itself is heuristic and is not derived here.**

* `towerSum k j`: the sum `S_j`.
* `towerSum_gap`: `k / 4 ≤ S₂ - S₁` for all `k ≥ 2`.
* `towerSum_gap_two`: `S₂ - S₁ = log 2` for `k = 2`.

With `t = 4 sin² (π d / 2k)` the summand of `S₂ - S₁` is `t (t - 3) log t / 4`. It is at least
`t (t - 3) (log 3 + (t - 3) / 4) / 4`, whose sum over `d` is a sum of cosines and equals `k / 4`.
-/

open Real Finset

@[expose] public section

noncomputable section

namespace Yau

/-- `S_j = ∑_{d=1}^{2k-1} cos (π j d / k) log (2 sin (π d / 2k))`. The term `d = 0` is `0`. -/
def towerSum (k j : ℕ) : ℝ :=
  ∑ d ∈ range (2 * k), cos (π * j * d / k) * log (2 * sin (π * d / (2 * k)))

/-- The cosines of the multiples of `2π j / n` over a period sum to zero, unless `n ∣ j`. -/
theorem sum_cos_eq_zero {n j : ℕ} (hn : n ≠ 0) (hj : ¬ n ∣ j) :
    ∑ d ∈ range n, cos (2 * π * j * d / n) = 0 := by
  have hz := Complex.isPrimitiveRoot_exp n hn
  set z := Complex.exp (2 * π * Complex.I / n) with hzdef
  have h1 : z ^ j ≠ 1 := fun h => hj ((hz.pow_eq_one_iff_dvd j).1 h)
  have h2 : ∑ d ∈ range n, (z ^ j) ^ d = 0 := by
    have h := mul_neg_geom_sum (z ^ j) n
    rw [← pow_mul, mul_comm j n, pow_mul, hz.pow_eq_one, one_pow, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h1.symm)
  have h3 := congrArg Complex.re h2
  rw [Complex.re_sum, Complex.zero_re] at h3
  rw [← h3]
  refine sum_congr rfl fun d _ => ?_
  rw [hzdef, ← pow_mul, ← Complex.exp_nat_mul]
  rw [show ((j * d : ℕ) : ℂ) * (2 * π * Complex.I / n) =
    ((2 * π * j * d / n : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re]

/-- The pointwise bound `t (t - 3) (log 3 + (t - 3) / 4) ≤ t (t - 3) log t` on `(0, 4]`. -/
theorem log_chord {t : ℝ} (h0 : 0 < t) (h4 : t ≤ 4) :
    t * (t - 3) * (log 3 + (t - 3) / 4) ≤ t * (t - 3) * log t := by
  have hl : log (t / 3) = log t - log 3 := log_div h0.ne' (by norm_num)
  have key : 0 ≤ (t - 3) * (log (t / 3) - (t - 3) / 4) := by
    rcases le_total 3 t with h | h
    · refine mul_nonneg (by linarith) ?_
      have h1 := one_sub_inv_le_log_of_pos (show (0 : ℝ) < t / 3 by positivity)
      have h2 : (t - 3) / 4 ≤ 1 - (t / 3)⁻¹ := by
        rw [inv_div, one_sub_div h0.ne']
        exact div_le_div_of_nonneg_left (by linarith) h0 h4
      linarith
    · refine mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_
      have h1 := log_le_sub_one_of_pos (show (0 : ℝ) < t / 3 by positivity)
      linarith
  rw [hl] at key
  nlinarith [mul_nonneg h0.le key]

/-- The summand of `S₂ - S₁`, bounded below by cosines. Here `φ = 2 θ`. -/
theorem term_bound {θ : ℝ} (h0 : 0 < sin θ) :
    log 3 / 2 * (cos (2 * (2 * θ)) - cos (2 * θ)) + (1 - cos (3 * (2 * θ))) / 8 ≤
      (cos (2 * (2 * θ)) - cos (2 * θ)) * log (2 * sin θ) := by
  set t := (2 * sin θ) ^ 2 with ht
  have hc : cos (2 * θ) = 1 - t / 2 := by rw [ht, cos_two_mul, cos_sq']; ring
  have hlog : log t = 2 * log (2 * sin θ) := by rw [ht, log_pow]; norm_num
  have ht4 : t ≤ 4 := by rw [ht]; nlinarith [sin_le_one θ, sin_sq_le_one θ]
  have h := log_chord (by positivity : 0 < t) ht4
  rw [hlog] at h
  rw [cos_three_mul, cos_two_mul (2 * θ), hc]
  nlinarith

/-- **The margin is positive:** `S₂ - S₁ ≥ k / 4` for every number `k ≥ 2` of spheres. -/
theorem towerSum_gap {k : ℕ} (hk : 2 ≤ k) : (k : ℝ) / 4 ≤ towerSum k 2 - towerSum k 1 := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hn : 2 * k ≠ 0 := by omega
  let φ : ℕ → ℝ := fun d => π * d / (2 * k)
  have c : ∀ j : ℕ, ¬ 2 * k ∣ j → ∑ d ∈ range (2 * k), cos (j * (2 * φ d)) = 0 := by
    intro j hj
    rw [← sum_cos_eq_zero hn hj]
    refine sum_congr rfl fun d _ => congrArg cos ?_
    simp only [φ]; push_cast; field_simp
  have c1 := c 1 (Nat.not_dvd_of_pos_of_lt one_pos (by omega))
  have c2 := c 2 (Nat.not_dvd_of_pos_of_lt two_pos (by omega))
  have c3 := c 3 (Nat.not_dvd_of_pos_of_lt three_pos (by omega))
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at c1 c2 c3
  have e : towerSum k 2 - towerSum k 1 = ∑ d ∈ range (2 * k),
      (cos (2 * (2 * φ d)) - cos (2 * φ d)) * log (2 * sin (φ d)) := by
    rw [towerSum, towerSum, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [sub_mul]
    congr 3
    · simp only [φ]; push_cast; field_simp
    · simp only [φ]; push_cast; field_simp
  rw [e]
  calc (k : ℝ) / 4 = ∑ d ∈ range (2 * k), (log 3 / 2 * (cos (2 * (2 * φ d)) - cos (2 * φ d)) +
        (1 - cos (3 * (2 * φ d))) / 8) := by
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, c1, c2, ← Finset.sum_div,
          sum_sub_distrib, c3]
        simp; ring
    _ ≤ _ := by
        refine sum_le_sum fun d hd => ?_
        rcases Nat.eq_zero_or_pos d with rfl | h
        · simp [φ]
        · refine term_bound (sin_pos_of_pos_of_lt_pi (by positivity) ?_)
          have : (d : ℝ) < 2 * k := by exact_mod_cast mem_range.1 hd
          simp only [φ]
          rw [div_lt_iff₀ (by positivity)]
          exact mul_lt_mul_of_pos_left this pi_pos

/-- The predicted eigenvalue `2 + 3 (S₂ - S₁) / m` exceeds `2` by at least `3k / 4m`. -/
theorem two_lt_predicted {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) :
    2 + 3 * k / (4 * m) ≤ 2 + 3 * (towerSum k 2 - towerSum k 1) / m := by
  have h := towerSum_gap hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : 3 * (k : ℝ) / (4 * m) = 3 * (k / 4) / m := by field_simp
  rw [this]
  gcongr

/-- For two spheres the gap is `log 2`. -/
theorem towerSum_gap_two : towerSum 2 2 - towerSum 2 1 = log 2 := by
  have s1 : sin (π / 4) = √2 / 2 := sin_pi_div_four
  have s3 : sin (π * 3 / 4) = √2 / 2 := by
    rw [show π * 3 / 4 = π - π / 4 by ring, sin_pi_sub, s1]
  have c3 : cos (π * 3 / 2) = 0 := by
    rw [show π * 3 / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have c3' : cos (π * 3) = -1 := by
    rw [show π * 3 = π + 2 * π by ring, cos_add_two_pi, cos_pi]
  have l : log √2 = log 2 / 2 := log_sqrt zero_le_two
  have a1 : towerSum 2 1 = -log 2 := by
    simp only [towerSum, sum_range_succ, range_zero, sum_empty]
    rw [show π * (1 : ℕ) * (0 : ℕ) / (2 : ℕ) = 0 by simp,
      show π * (1 : ℕ) * (1 : ℕ) / (2 : ℕ) = π / 2 by norm_num,
      show π * (1 : ℕ) * (2 : ℕ) / (2 : ℕ) = π by norm_num,
      show π * (1 : ℕ) * (3 : ℕ) / (2 : ℕ) = π * 3 / 2 by norm_num,
      show π * (2 : ℕ) / (2 * (2 : ℕ)) = π / 2 by push_cast; ring]
    simp [c3]
  have a2 : towerSum 2 2 = 0 := by
    simp only [towerSum, sum_range_succ, range_zero, sum_empty]
    rw [show π * (2 : ℕ) * (0 : ℕ) / (2 : ℕ) = 0 by simp,
      show π * (2 : ℕ) * (1 : ℕ) / (2 : ℕ) = π by norm_num,
      show π * (2 : ℕ) * (2 : ℕ) / (2 : ℕ) = 2 * π by push_cast; ring,
      show π * (2 : ℕ) * (3 : ℕ) / (2 : ℕ) = π * 3 by push_cast; ring,
      show π * (0 : ℕ) / (2 * (2 : ℕ)) = 0 by simp,
      show π * (1 : ℕ) / (2 * (2 : ℕ)) = π / 4 by norm_num,
      show π * (2 : ℕ) / (2 * (2 : ℕ)) = π / 2 by push_cast; ring,
      show π * (3 : ℕ) / (2 * (2 : ℕ)) = π * 3 / 4 by norm_num,
      s1, s3, c3', cos_pi, cos_two_pi, sin_pi_div_two, mul_div_cancel₀ _ (two_ne_zero' ℝ), l]
    simp
    ring
  rw [a1, a2]; ring

end Yau
