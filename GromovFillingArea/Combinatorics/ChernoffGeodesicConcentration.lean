/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Chernoff–Hoeffding concentration for antipodal chord estimators

Support for Attack #18 (`run_45m_chernoff_probabilistic_attack.py`).

All statements are finite (counting measure on a finite sample space `s`), so no
measure theory is needed.

* `card_mul_exp_le_sum_exp`: the exponential Markov (Chernoff) inequality,
  `#{ω | t ≤ X ω} · exp(λ t) ≤ ∑ exp(λ X ω)` for `λ ≥ 0`.
* `chernoff_tail_le`: the same bound in tail form, given an MGF bound `∑ exp(λX) ≤ M`.
* `hoeffding_rate_antitone`: the Hoeffding exponent `exp(-2 n t² / π²)` for `[0, π]`-valued
  chords is antitone in the sample size `n`.
* `mcShaneWhitney_lipschitz`: the finite McShane–Whitney extension
  `x ↦ min_i (f aᵢ + d(x, aᵢ))` of any potential is `1`-Lipschitz.
* `two_pi_le_average`: if every sampled area estimate is at least `2π`, so is the sample mean
  (the hemisphere expectation floor).

The full Hoeffding lemma for independent sums and any filling-area conclusion are not proved
here; numerics check the empirical tails against the Hoeffding curve.
-/

@[expose] public section

namespace GromovFillingArea.Combinatorics

open Finset

/-- Exponential Markov / Chernoff inequality on a finite sample space. -/
theorem card_mul_exp_le_sum_exp {Ω : Type*} (s : Finset Ω) (X : Ω → ℝ) (t l : ℝ)
    (hl : 0 ≤ l) [DecidablePred fun ω => t ≤ X ω] :
    ((s.filter fun ω => t ≤ X ω).card : ℝ) * Real.exp (l * t) ≤
      ∑ ω ∈ s, Real.exp (l * X ω) := by
  calc ((s.filter fun ω => t ≤ X ω).card : ℝ) * Real.exp (l * t)
      = ∑ _ω ∈ s.filter fun ω => t ≤ X ω, Real.exp (l * t) := by simp
    _ ≤ ∑ ω ∈ s.filter fun ω => t ≤ X ω, Real.exp (l * X ω) := by
        refine sum_le_sum fun ω hω => ?_
        have := (mem_filter.1 hω).2
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left this hl)
    _ ≤ ∑ ω ∈ s, Real.exp (l * X ω) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => (Real.exp_pos _).le

/-- Chernoff tail bound from a moment-generating-function bound `M`. -/
theorem chernoff_tail_le {Ω : Type*} (s : Finset Ω) (X : Ω → ℝ) (t l M : ℝ)
    (hl : 0 ≤ l) [DecidablePred fun ω => t ≤ X ω]
    (hM : ∑ ω ∈ s, Real.exp (l * X ω) ≤ M) :
    ((s.filter fun ω => t ≤ X ω).card : ℝ) ≤ M * Real.exp (-(l * t)) := by
  have h := (card_mul_exp_le_sum_exp s X t l hl).trans hM
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h

/-- The Hoeffding rate `exp(-2 n t² / π²)` for `[0, π]`-valued estimators decreases in `n`. -/
theorem hoeffding_rate_antitone (t : ℝ) {n m : ℕ} (h : n ≤ m) :
    Real.exp (-(2 * m * t ^ 2 / Real.pi ^ 2)) ≤
      Real.exp (-(2 * n * t ^ 2 / Real.pi ^ 2)) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have hn : (n : ℝ) ≤ m := by exact_mod_cast h
  have hp : 0 < Real.pi ^ 2 := by positivity
  apply div_le_div_of_nonneg_right _ hp.le
  have := sq_nonneg t
  nlinarith

/-- The Hoeffding rate is at most `1`. -/
theorem hoeffding_rate_le_one (t : ℝ) (n : ℕ) :
    Real.exp (-(2 * n * t ^ 2 / Real.pi ^ 2)) ≤ 1 := by
  simpa using hoeffding_rate_antitone t (Nat.zero_le n)

/-- Finite McShane–Whitney extension `x ↦ min_{a ∈ A} (f a + d x a)` is `1`-Lipschitz
for any symmetric function `d` obeying the triangle inequality. -/
theorem mcShaneWhitney_lipschitz {X : Type*} (A : Finset X) (hA : A.Nonempty)
    (f : X → ℝ) (d : X → X → ℝ) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (x y : X) :
    A.inf' hA (fun a => f a + d x a) ≤ A.inf' hA (fun a => f a + d y a) + d x y := by
  obtain ⟨a, ha, he⟩ := exists_mem_eq_inf' hA (fun a => f a + d y a)
  rw [he]
  calc A.inf' hA (fun a => f a + d x a) ≤ f a + d x a := inf'_le _ ha
    _ ≤ f a + d y a + d x y := by linarith [htri x y a]

/-- Hemisphere expectation floor: a sample mean of estimates `≥ 2π` is `≥ 2π`. -/
theorem two_pi_le_average {Ω : Type*} (s : Finset Ω) (hs : s.Nonempty) (Y : Ω → ℝ)
    (hY : ∀ ω ∈ s, 2 * Real.pi ≤ Y ω) :
    2 * Real.pi ≤ (∑ ω ∈ s, Y ω) / s.card := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [le_div_iff₀ hc]
  calc 2 * Real.pi * s.card = ∑ _ω ∈ s, 2 * Real.pi := by simp [mul_comm]
    _ ≤ ∑ ω ∈ s, Y ω := sum_le_sum hY

end GromovFillingArea.Combinatorics
