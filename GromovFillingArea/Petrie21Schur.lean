/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rounded Schur complements

The real algebra behind the kernel test of `GromovFillingArea.Petrie21Psd`. For a square array `a`
let `qf n a x = ∑_{i,j<n} a_ij x_i x_j`.

* `qf_error_le`: entrywise errors of size `C` change `qf` by at most `C n |x|²`;
* `qf_step`: one elimination step with rounding. If the entries of `a'` are those of the Schur
  complement of `a_00` up to an error `2`, after `42` is subtracted from the diagonal, then
  `qf k a' ≥ 0` implies `qf (k + 1) a ≥ 0`;
* `bilin_le`: if the rounded entries of `1024 (diag d - A diag(1/d) Aᵀ)` give a nonnegative form,
  where `A` is antisymmetric, then `xᵀ A y ≤ ½ ∑ d_i (x_i² + y_i²)`.
-/

@[expose] public section

namespace Petrie21Psd

open Finset

/-- The quadratic form of a square array. -/
def qf (n : ℕ) (a : ℕ → ℕ → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, a i j * x i * x j

theorem qf_error_le {n : ℕ} {e : ℕ → ℕ → ℝ} {C : ℝ}
    (he : ∀ i < n, ∀ j < n, |e i j| ≤ C) (x : ℕ → ℝ) :
    qf n e x ≤ C * n * ∑ i ∈ range n, x i ^ 2 := by
  have h1 : qf n e x ≤ ∑ i ∈ range n, ∑ j ∈ range n, C / 2 * (x i ^ 2 + x j ^ 2) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have h := he i (mem_range.1 hi) j (mem_range.1 hj)
    have hC : 0 ≤ C := (abs_nonneg _).trans h
    have h2 : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
    calc e i j * x i * x j ≤ |e i j * (x i * x j)| := by
          rw [mul_assoc]
          exact le_abs_self _
      _ = |e i j| * |x i * x j| := abs_mul _ _
      _ ≤ C * ((x i ^ 2 + x j ^ 2) / 2) := mul_le_mul h h2 (abs_nonneg _) hC
      _ = _ := by ring
  refine h1.trans (le_of_eq ?_)
  simp only [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

theorem qf_diag (n : ℕ) (d : ℕ → ℝ) (x : ℕ → ℝ) :
    qf n (fun i j => if i = j then d i else 0) x = ∑ i ∈ range n, d i * x i ^ 2 := by
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi fun j _ hj => by simp [hj.symm]]
  simp only [ite_true]
  ring

theorem qf_congr {n : ℕ} {a b : ℕ → ℕ → ℝ} (h : ∀ i < n, ∀ j < n, a i j = b i j) (x : ℕ → ℝ) :
    qf n a x = qf n b x :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
    rw [h i (mem_range.1 hi) j (mem_range.1 hj)]

theorem qf_add (n : ℕ) (a b : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    qf n (fun i j => a i j + b i j) x = qf n a x + qf n b x := by
  simp only [qf, add_mul, sum_add_distrib]

theorem qf_outer (n : ℕ) (u v : ℕ → ℝ) (x : ℕ → ℝ) :
    qf n (fun i j => u i * v j) x = (∑ i ∈ range n, u i * x i) * ∑ j ∈ range n, v j * x j := by
  rw [sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **The rounding budget.** If `a' + 42 I` is `b` up to an entrywise error `2`, the form of `a'`
is below the form of `b`. -/
theorem qf_le_of_error {n : ℕ} (hn : n ≤ 21) {a' b : ℕ → ℕ → ℝ}
    (he : ∀ i < n, ∀ j < n, |a' i j + (if i = j then 42 else 0) - b i j| ≤ 2) (x : ℕ → ℝ) :
    qf n a' x ≤ qf n b x := by
  have h1 := qf_error_le he x
  have h2 : qf n (fun i j => a' i j + (if i = j then 42 else 0) - b i j) x + qf n b x =
      qf n a' x + ∑ i ∈ range n, 42 * x i ^ 2 := by
    rw [← qf_diag, ← qf_add, ← qf_add]
    exact qf_congr (fun i _ j _ => by ring) x
  rw [← mul_sum] at h2
  have h3 : 0 ≤ ∑ i ∈ range n, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have h4 : (n : ℝ) ≤ 21 := by exact_mod_cast hn
  nlinarith

/-- **One elimination step.** -/
theorem qf_step {k : ℕ} (hk : k ≤ 20) {a a' : ℕ → ℕ → ℝ} (hs : ∀ i ≤ k, a i 0 = a 0 i)
    (hd : 0 < a 0 0)
    (he : ∀ i < k, ∀ j < k, |a' i j + (if i = j then 42 else 0) -
      (a (i + 1) (j + 1) - a (i + 1) 0 * a 0 (j + 1) / a 0 0)| ≤ 2)
    (h : ∀ x, 0 ≤ qf k a' x) (x : ℕ → ℝ) : 0 ≤ qf (k + 1) a x := by
  set y : ℕ → ℝ := fun i => x (i + 1) with hy
  set L := ∑ j ∈ range k, a 0 (j + 1) * y j with hL
  have h1 := (h y).trans (qf_le_of_error (by omega) he y)
  have h2 : qf k (fun i j => a (i + 1) (j + 1) - a (i + 1) 0 * a 0 (j + 1) / a 0 0) y =
      qf k (fun i j => a (i + 1) (j + 1)) y - L ^ 2 / a 0 0 := by
    have h3 := qf_outer k (fun i => -(a 0 (i + 1)) / a 0 0) (fun j => a 0 (j + 1)) y
    have h4 : ∑ i ∈ range k, -(a 0 (i + 1)) / a 0 0 * y i = -L / a 0 0 := by
      rw [hL, ← sum_neg_distrib, sum_div]
      exact sum_congr rfl fun i _ => by ring
    rw [h4, ← hL] at h3
    rw [qf_congr (b := fun i j => a (i + 1) (j + 1) + -(a 0 (i + 1)) / a 0 0 * a 0 (j + 1))
      (fun i hi j _ => by rw [hs (i + 1) (by omega)]; ring), qf_add, h3]
    ring
  have h5 : qf (k + 1) a x = a 0 0 * x 0 ^ 2 + 2 * x 0 * L +
      qf k (fun i j => a (i + 1) (j + 1)) y := by
    have h6 : ∑ i ∈ range k, a (i + 1) 0 * x (i + 1) * x 0 = x 0 * L := by
      rw [hL, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [hs (i + 1) (by have := mem_range.1 hi; omega)]
      ring
    have h7 : ∑ j ∈ range k, a 0 (j + 1) * x 0 * x (j + 1) = x 0 * L := by
      rw [hL, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    unfold qf
    rw [sum_range_succ']
    simp only [sum_range_succ', sum_add_distrib]
    rw [h6, h7]
    ring
  rw [h2] at h1
  rw [h5]
  have h8 : a 0 0 * x 0 ^ 2 + 2 * x 0 * L + L ^ 2 / a 0 0 = (a 0 0 * x 0 + L) ^ 2 / a 0 0 := by
    field_simp
    ring
  have h9 : 0 ≤ (a 0 0 * x 0 + L) ^ 2 / a 0 0 := by positivity
  linarith

/-- **From the Schur complement to the bilinear bound.** -/
theorem bilin_le {n : ℕ} (hn : n ≤ 21) {A s : ℕ → ℕ → ℝ} {d : ℕ → ℝ}
    (hA : ∀ i < n, ∀ j < n, A i j = -A j i) (hd : ∀ i < n, 0 < d i)
    (he : ∀ i < n, ∀ j < n, |s i j + (if i = j then 42 else 0) -
      1024 * ((if i = j then d i else 0) + ∑ k ∈ range n, A i k * A k j / d k)| ≤ 2)
    (h : ∀ x, 0 ≤ qf n s x) (x y : ℕ → ℝ) :
    ∑ i ∈ range n, ∑ j ∈ range n, A i j * x i * y j ≤
      (∑ i ∈ range n, d i * (x i ^ 2 + y i ^ 2)) / 2 := by
  set c : ℕ → ℝ := fun k => ∑ i ∈ range n, A i k * x i with hc
  have h1 := (h x).trans (qf_le_of_error hn he x)
  have h2 : qf n (fun i j => 1024 * ((if i = j then d i else 0) +
      ∑ k ∈ range n, A i k * A k j / d k)) x =
      1024 * (∑ i ∈ range n, d i * x i ^ 2 - ∑ k ∈ range n, c k ^ 2 / d k) := by
    have h3 : qf n (fun i j => ∑ k ∈ range n, A i k * A k j / d k) x =
        -∑ k ∈ range n, c k ^ 2 / d k := by
      have h4 : qf n (fun i j => ∑ k ∈ range n, A i k * A k j / d k) x =
          ∑ k ∈ range n, qf n (fun i j => A i k * (A k j / d k)) x := by
        unfold qf
        simp only [sum_mul]
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
      rw [h4, ← sum_neg_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [qf_outer n (fun i => A i k) (fun j => A k j / d k) x]
      have h5 : ∑ j ∈ range n, A k j / d k * x j = -c k / d k := by
        rw [hc]
        simp only
        rw [← sum_neg_distrib, sum_div]
        refine sum_congr rfl fun j hj => ?_
        rw [hA k (mem_range.1 hk) j (mem_range.1 hj)]
        ring
      rw [h5]
      ring
    have h6 : qf n (fun i j => 1024 * ((if i = j then d i else 0) +
        ∑ k ∈ range n, A i k * A k j / d k)) x = 1024 * qf n (fun i j =>
        (if i = j then d i else 0) + ∑ k ∈ range n, A i k * A k j / d k) x := by
      unfold qf
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [h6, qf_add, qf_diag, h3]
    ring
  rw [h2] at h1
  have h7 : ∑ i ∈ range n, ∑ j ∈ range n, A i j * x i * y j = ∑ k ∈ range n, c k * y k := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => by rw [hc]; simp only [sum_mul]
  have h8 : ∑ k ∈ range n, c k * y k ≤
      ∑ k ∈ range n, (c k ^ 2 / d k + d k * y k ^ 2) / 2 := by
    refine sum_le_sum fun k hk => ?_
    have hk' := hd k (mem_range.1 hk)
    have h9 : c k ^ 2 / d k + d k * y k ^ 2 - 2 * (c k * y k) = (c k - d k * y k) ^ 2 / d k := by
      field_simp
      ring
    have h10 : 0 ≤ (c k - d k * y k) ^ 2 / d k := by positivity
    linarith
  rw [h7]
  refine h8.trans ?_
  rw [← sum_div, sum_add_distrib]
  simp only [mul_add, sum_add_distrib]
  linarith

end Petrie21Psd
