/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.OddTailBound
public import Mathlib.Analysis.Real.Sqrt

/-!
# Rotation cosines for the Chen–Li–Zhong mixing matrix

With `w_k = 1/(2k-1)` the planar rotations `R_k` of arXiv 2609.08251 (§3) have
`c_k = 1/√(1+4w_k²)` and `s_k = 2 w_k c_k`.  We prove `c_k² + s_k² = 1`, the bound
`1 - 2w_k² ≤ c_k ≤ 1`, and the product bound `1 - 2∑ w_l² ≤ ∏ c_l` that drives the
domination lemma (Lemma 3.2).
-/

open Finset

@[expose] public section

noncomputable section

/-- `w_k = 1/(2k-1)`, the reciprocal of the `k`-th odd frequency. -/
def oddW (k : ℕ) : ℝ := 1 / (2 * (k : ℝ) - 1)

/-- Cosine of the `k`-th rotation angle. -/
def rotC (k : ℕ) : ℝ := 1 / Real.sqrt (1 + 4 * oddW k ^ 2)

/-- Sine of the `k`-th rotation angle. -/
def rotS (k : ℕ) : ℝ := 2 * oddW k * rotC k

theorem rotC_pos (k : ℕ) : 0 < rotC k := by
  unfold rotC; positivity

theorem rotC_le_one (k : ℕ) : rotC k ≤ 1 := by
  unfold rotC
  have h : (1 : ℝ) ≤ Real.sqrt (1 + 4 * oddW k ^ 2) := by
    rw [Real.one_le_sqrt]; nlinarith [sq_nonneg (oddW k)]
  exact (div_le_one (by linarith)).2 h

theorem rotC_sq_add_rotS_sq (k : ℕ) : rotC k ^ 2 + rotS k ^ 2 = 1 := by
  unfold rotS rotC
  have h : (0 : ℝ) < 1 + 4 * oddW k ^ 2 := by positivity
  have hs := Real.sq_sqrt h.le
  have hp : 0 < Real.sqrt (1 + 4 * oddW k ^ 2) := Real.sqrt_pos.2 h
  field_simp
  rw [hs]; ring

theorem one_sub_two_sq_le_rotC (k : ℕ) : 1 - 2 * oddW k ^ 2 ≤ rotC k := by
  unfold rotC
  set t := 4 * oddW k ^ 2 with ht
  have t0 : 0 ≤ t := by positivity
  have h1 : Real.sqrt (1 + t) ≤ 1 + t / 2 := Real.sqrt_one_add_le (by linarith)
  have hp : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith)
  have h2 : 1 / (1 + t / 2) ≤ 1 / Real.sqrt (1 + t) :=
    one_div_le_one_div_of_le hp h1
  have h3 : 1 - t / 2 ≤ 1 / (1 + t / 2) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg t]
  have : 2 * oddW k ^ 2 = t / 2 := by rw [ht]; ring
  rw [this]; linarith

/-- Weierstrass product inequality `1 - ∑ x ≤ ∏ (1 - x)` for `x_i ∈ [0,1]`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have iha := ih (fun i hi => h0 i (mem_insert_of_mem hi))
      (fun i hi => h1 i (mem_insert_of_mem hi))
    have xa0 := h0 a (mem_insert_self a s)
    have xa1 := h1 a (mem_insert_self a s)
    have hS : 0 ≤ ∑ i ∈ s, x i :=
      sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    nlinarith [mul_le_mul_of_nonneg_left iha (sub_nonneg.2 xa1)]

/-- Product of consecutive cosines `∏_{l=a+1}^{b} c_l`. -/
def cosProd (a b : ℕ) : ℝ := ∏ l ∈ Ioc a b, rotC l

theorem cosProd_pos (a b : ℕ) : 0 < cosProd a b :=
  prod_pos fun l _ => rotC_pos l

theorem cosProd_le_one (a b : ℕ) : cosProd a b ≤ 1 :=
  Finset.prod_le_one₀ (fun l _ => (rotC_pos l).le) fun l _ => rotC_le_one l

/-- `∏_{l=a+1}^{b} c_l ≥ 1 - 2 ∑ w_l²`. -/
theorem one_sub_two_sum_le_cosProd (a b : ℕ) :
    1 - 2 * ∑ l ∈ Ioc a b, oddW l ^ 2 ≤ cosProd a b := by
  have h := one_sub_sum_le_prod_one_sub (Ioc a b) (fun l => 1 - rotC l)
    (fun l _ => by linarith [rotC_le_one l])
    (fun l _ => by linarith [rotC_pos l])
  simp only [sub_sub_cancel] at h
  have h2 : ∑ l ∈ Ioc a b, (1 - rotC l) ≤ 2 * ∑ l ∈ Ioc a b, oddW l ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun l _ => by linarith [one_sub_two_sq_le_rotC l]
  unfold cosProd
  linarith

end

end
