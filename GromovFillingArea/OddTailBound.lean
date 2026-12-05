/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Telescoping tail bound for odd reciprocal squares

Step 0 of the Chen–Li–Zhong (arXiv 2609.08251, Lemma 3.2) route: with `m_k = 2k - 1`
and `w_k = 1/m_k`, the tails `S_r = ∑_{k>r} w_k²` satisfy `S_r < 1/(4r)`.
Here is the finite-sum version `∑_{k=r+1}^{N} 1/(2k-1)² ≤ 1/(4r) - 1/(4N)`, proved by
induction on `N`; it feeds the domination estimate of the rotation matrix entries.
-/

open Finset

@[expose] public section

/-- One telescoping step: `1/(2N+1)² ≤ 1/(4N) - 1/(4(N+1))`. -/
theorem odd_inv_sq_step (N : ℕ) (hN : 1 ≤ N) :
    1 / ((2 * (N : ℝ) + 1) ^ 2) ≤ 1 / (4 * (N : ℝ)) - 1 / (4 * ((N : ℝ) + 1)) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < 4 * N := by positivity
  have h2 : (0 : ℝ) < 4 * ((N : ℝ) + 1) := by positivity
  have h3 : (0 : ℝ) < (2 * (N : ℝ) + 1) ^ 2 := by positivity
  rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ h3 (by positivity)]
  nlinarith

/-- **Finite tail bound.** For `1 ≤ r ≤ N`,
`∑_{k=r+1}^{N} 1/(2k-1)² ≤ 1/(4r) - 1/(4N)`. -/
theorem odd_inv_sq_tail_le (r N : ℕ) (hr : 1 ≤ r) (hrN : r ≤ N) :
    ∑ k ∈ Ioc r N, 1 / ((2 * (k : ℝ) - 1) ^ 2) ≤ 1 / (4 * (r : ℝ)) - 1 / (4 * (N : ℝ)) := by
  induction N, hrN using Nat.le_induction with
  | base => simp
  | succ N hrN ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hstep := odd_inv_sq_step N (le_trans hr hrN)
    have : (2 * ((N + 1 : ℕ) : ℝ) - 1) = 2 * (N : ℝ) + 1 := by push_cast; ring
    rw [this]
    push_cast
    linarith

/-- The tail is strictly below `1/(4r)`, uniformly in `N`. -/
theorem odd_inv_sq_tail_lt (r N : ℕ) (hr : 1 ≤ r) :
    ∑ k ∈ Ioc r N, 1 / ((2 * (k : ℝ) - 1) ^ 2) < 1 / (4 * (r : ℝ)) := by
  rcases le_or_gt r N with h | h
  · have := odd_inv_sq_tail_le r N hr h
    have hN : (0 : ℝ) < 1 / (4 * (N : ℝ)) := by
      have : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hr h)
      positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp only [sum_empty]
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity

end
