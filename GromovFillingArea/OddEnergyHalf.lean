/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Odd positive frequencies carry at most half the Parseval energy

Step M2a of `plans/clz_unconditional_route.md`. For Fourier coefficients `c : ℤ → ℂ` of a
real function, `‖c (-n)‖ = ‖c n‖`, so the odd frequencies `±(2k+1)` come in equal pairs.
Hence if `∑ₙ ‖cₙ‖² = S` then `∑_{k : ℕ} ‖c(2k+1)‖² ≤ S / 2`. This is the pointwise energy
bound behind Prop. 2.4 of Chen–Li–Zhong: it needs only Bessel's inequality and conjugate
symmetry, not the antipodal property.
-/

@[expose] public section

noncomputable section

namespace FourierJordan

/-- Finite version: the first `N` odd positive modes carry at most half the energy. -/
theorem sum_range_odd_le_half {c : ℤ → ℂ} {S : ℝ}
    (hS : HasSum (fun n : ℤ => ‖c n‖ ^ 2) S) (hc : ∀ n, ‖c (-n)‖ = ‖c n‖) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖c (2 * (k : ℤ) + 1)‖ ^ 2 ≤ S / 2 := by
  have hinj1 : Function.Injective (fun k : ℕ => (2 * (k : ℤ) + 1)) := fun a b h => by
    simp only at h
    omega
  have hinj2 : Function.Injective (fun k : ℕ => -(2 * (k : ℤ) + 1)) := fun a b h => by
    simp only at h
    omega
  have hdisj : Disjoint ((Finset.range N).image fun k : ℕ => (2 * (k : ℤ) + 1))
      ((Finset.range N).image fun k : ℕ => -(2 * (k : ℤ) + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, hb⟩ := hx'
    omega
  have h1 := sum_le_hasSum (((Finset.range N).image fun k : ℕ => (2 * (k : ℤ) + 1)) ∪
      ((Finset.range N).image fun k : ℕ => -(2 * (k : ℤ) + 1)))
    (fun i _ => by positivity) hS
  rw [Finset.sum_union hdisj, Finset.sum_image fun a _ b _ h => hinj1 h,
    Finset.sum_image fun a _ b _ h => hinj2 h] at h1
  have h2 : ∑ k ∈ Finset.range N, ‖c (-(2 * (k : ℤ) + 1))‖ ^ 2 =
      ∑ k ∈ Finset.range N, ‖c (2 * (k : ℤ) + 1)‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [hc]
  rw [h2] at h1
  linarith

/-- **Odd positive modes carry at most half the Parseval energy.** -/
theorem odd_pos_energy_le {c : ℤ → ℂ} {S : ℝ}
    (hS : HasSum (fun n : ℤ => ‖c n‖ ^ 2) S) (hc : ∀ n, ‖c (-n)‖ = ‖c n‖) :
    Summable (fun k : ℕ => ‖c (2 * (k : ℤ) + 1)‖ ^ 2) ∧
      ∑' k : ℕ, ‖c (2 * (k : ℤ) + 1)‖ ^ 2 ≤ S / 2 := by
  have hs : Summable (fun k : ℕ => ‖c (2 * (k : ℤ) + 1)‖ ^ 2) :=
    summable_of_sum_range_le (fun k => by positivity) (sum_range_odd_le_half hS hc)
  exact ⟨hs, hs.tsum_le_of_sum_range_le (sum_range_odd_le_half hS hc)⟩

end FourierJordan

end

end
