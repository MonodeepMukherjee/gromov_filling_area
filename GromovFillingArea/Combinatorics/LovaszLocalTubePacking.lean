/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lovász Local Lemma bookkeeping for geodesic tube packings

Support for Attack #19 (`run_45m_lovasz_local_lemma_attack.py`).

* `one_add_inv_pow_le_exp`: `(1 + 1/d)^d ≤ e`.
* `symmetric_to_asymmetric`: the symmetric LLL hypothesis `e p (d+1) ≤ 1` implies the
  asymmetric hypothesis `p ≤ x (1-x)^d` with `x = 1/(d+1)`.
* `moserTardos_symmetric_bound`: with `x = 1/(d+1)`, the Moser–Tardos expected-resampling
  bound `∑ x/(1-x)` over `m` events equals `m/d`.
* `disjoint_tube_area_le`: the areas of pairwise-disjoint tubes (finite sets of triangles
  with nonnegative areas) sum to at most the total area.

The probabilistic statement of the LLL itself (existence of an outcome avoiding all bad
events) and the Moser–Tardos termination theorem are not proved here, nor is any lower
bound on packed area: disjoint tubes give an *upper* bound by the hemisphere area `2π`.
-/

@[expose] public section

namespace GromovFillingArea.Combinatorics

open Finset

/-- `(1 + 1/d)^d ≤ e` for every natural `d`. -/
theorem one_add_inv_pow_le_exp (d : ℕ) :
    (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / d) := by
    linarith [Real.add_one_le_exp (1 / (d : ℝ))]
  calc (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp (1 / d) ^ d :=
        pow_le_pow_left₀ (by positivity) h1 d
    _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp

/-- `(1 - 1/(d+1))^d ≥ e⁻¹`. -/
theorem exp_inv_le_one_sub_pow (d : ℕ) :
    Real.exp (-1) ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have key : (1 - 1 / ((d : ℝ) + 1)) * (1 + 1 / (d : ℝ)) = 1 ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exact Or.inr rfl
    · left; have : (0 : ℝ) < d := by exact_mod_cast h
      field_simp; ring
  rcases key with key | rfl
  · have hpos : 0 < (1 + 1 / (d : ℝ)) ^ d := by
      apply pow_pos; positivity
    have hprod : (1 - 1 / ((d : ℝ) + 1)) ^ d * (1 + 1 / (d : ℝ)) ^ d = 1 := by
      rw [← mul_pow, key, one_pow]
    have hle := one_add_inv_pow_le_exp d
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
    calc (1 : ℝ) = (1 - 1 / ((d : ℝ) + 1)) ^ d * (1 + 1 / (d : ℝ)) ^ d := hprod.symm
      _ ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d * Real.exp 1 := by
          apply mul_le_mul_of_nonneg_left hle
          apply pow_nonneg; rw [sub_nonneg, div_le_one hd]; linarith
  · simp [Real.exp_le_one_iff]

/-- Symmetric LLL condition `e p (d+1) ≤ 1` implies the asymmetric condition
`p ≤ x (1-x)^d` with `x = 1/(d+1)`. -/
theorem symmetric_to_asymmetric (p : ℝ) (d : ℕ)
    (h : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    p ≤ 1 / ((d : ℝ) + 1) * (1 - 1 / ((d : ℝ) + 1)) ^ d := by
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have he := Real.exp_pos 1
  have hp : p ≤ Real.exp (-1) * (1 / ((d : ℝ) + 1)) := by
    have e1 : Real.exp (-1) * (1 / ((d : ℝ) + 1)) = 1 / (Real.exp 1 * ((d : ℝ) + 1)) := by
      rw [Real.exp_neg]; field_simp
    rw [e1, le_div_iff₀ (by positivity)]
    linarith
  calc p ≤ Real.exp (-1) * (1 / ((d : ℝ) + 1)) := hp
    _ ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d * (1 / ((d : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (exp_inv_le_one_sub_pow d) (by positivity)
    _ = _ := mul_comm _ _

/-- Moser–Tardos bound with `x = 1/(d+1)`, `d ≥ 1`: `x/(1-x) = 1/d`. -/
theorem moserTardos_ratio (d : ℕ) (hd : 0 < d) :
    (1 / ((d : ℝ) + 1)) / (1 - 1 / ((d : ℝ) + 1)) = 1 / d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp; ring_nf; field_simp

/-- Expected total resamplings `∑_{i<m} x/(1-x) = m/d` in the symmetric case. -/
theorem moserTardos_symmetric_bound (m d : ℕ) (hd : 0 < d) :
    ∑ _i ∈ range m, (1 / ((d : ℝ) + 1)) / (1 - 1 / ((d : ℝ) + 1)) = m / d := by
  rw [moserTardos_ratio d hd]; simp [div_eq_mul_inv]

/-- Pairwise-disjoint tubes of triangles with nonnegative areas have total area at most
the total area of all triangles. -/
theorem disjoint_tube_area_le {T ι : Type*} (all : Finset T) (area : T → ℝ)
    (harea : ∀ t, 0 ≤ area t) (tubes : Finset ι) (tube : ι → Finset T)
    (hsub : ∀ i ∈ tubes, tube i ⊆ all)
    (hdisj : (tubes : Set ι).PairwiseDisjoint tube) :
    ∑ i ∈ tubes, ∑ t ∈ tube i, area t ≤ ∑ t ∈ all, area t := by
  classical
  rw [← sum_biUnion hdisj]
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 hsub) fun t _ _ => harea t

end GromovFillingArea.Combinatorics
