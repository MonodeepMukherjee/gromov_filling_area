/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Vectors and matrices packed into one natural number

`enc w f N = ∑_{P < N} f P · 2^{wP}` is the number with the base `2 ^ w` digits `f 0, …, f (N-1)`.
The Lean kernel multiplies, shifts and masks such numbers with GMP, so one kernel step acts on a
whole matrix. This file collects the facts that turn those steps back into statements on digits:

* `testBit_enc`: the bits of `enc w f N`;
* `enc_mod`, `enc_div`: a block of consecutive digits;
* `land_enc`: masking acts digit by digit;
* `round_enc`: shifting right by `t + w a` and masking divides every digit by `2 ^ t`, rounding
  down, and drops the first `a` digits;
* `enc_inj`: digits are determined by the number;
* `enc_square`: a matrix as a double sum over rows and columns.
-/

@[expose] public section

namespace PetrieDigits

open Finset

/-- The number with base `2 ^ w` digits `f 0, …, f (N - 1)`. -/
def enc (w : ℕ) (f : ℕ → ℕ) (N : ℕ) : ℕ := ∑ P ∈ range N, f P * 2 ^ (w * P)

variable {w : ℕ} {f g : ℕ → ℕ} {N : ℕ}

theorem enc_succ (w : ℕ) (f : ℕ → ℕ) (N : ℕ) :
    enc w f (N + 1) = enc w f N + f N * 2 ^ (w * N) := by
  simp [enc, sum_range_succ]

theorem enc_congr (h : ∀ P < N, f P = g P) : enc w f N = enc w g N :=
  sum_congr rfl fun P hP => by rw [h P (mem_range.1 hP)]

theorem enc_lt (hf : ∀ P < N, f P < 2 ^ w) : enc w f N < 2 ^ (w * N) := by
  induction N with
  | zero => simp [enc]
  | succ N ih =>
    have h1 := ih fun P hP => hf P (by omega)
    have h2 := hf N (by omega)
    rw [enc_succ, Nat.mul_succ, pow_add]
    have h3 : f N * 2 ^ (w * N) + 2 ^ (w * N) ≤ 2 ^ w * 2 ^ (w * N) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ h2
    rw [mul_comm (2 ^ (w * N)) (2 ^ w)]
    omega

theorem testBit_enc (hw : 0 < w) (hf : ∀ P < N, f P < 2 ^ w) (j : ℕ) :
    (enc w f N).testBit j = (decide (j / w < N) && (f (j / w)).testBit (j % w)) := by
  induction N with
  | zero => simp [enc]
  | succ N ih =>
    have h1 := ih fun P hP => hf P (by omega)
    have h2 : enc w f N < 2 ^ (w * N) := enc_lt fun P hP => hf P (by omega)
    rw [enc_succ, add_comm, mul_comm (f N), Nat.testBit_two_pow_mul_add _ h2]
    have hd := Nat.div_add_mod j w
    have hm := Nat.mod_lt j hw
    split_ifs with hj
    · have : j / w < N := Nat.div_lt_of_lt_mul hj
      rw [h1]
      simp [this, Nat.lt_succ_of_lt this]
    · have hN : N ≤ j / w := (Nat.le_div_iff_mul_le hw).2 (by rw [mul_comm]; omega)
      rcases hN.eq_or_lt with h | h
      · have : j - w * N = j % w := by rw [h]; omega
        rw [this, ← h]
        simp
      · have h3 : ¬ j / w < N + 1 := by omega
        have h4 : w * (N + 1) ≤ w * (j / w) := Nat.mul_le_mul_left _ h
        have h5 : w ≤ j - w * N := by rw [Nat.mul_succ] at h4; omega
        have h6 : f N < 2 ^ (j - w * N) :=
          (hf N (by omega)).trans_le (Nat.pow_le_pow_right (by norm_num) h5)
        simp [h3, Nat.testBit_lt_two_pow h6]

/-- Masking acts digit by digit. -/
theorem land_enc (hw : 0 < w) (hf : ∀ P < N, f P < 2 ^ w) (hg : ∀ P < N, g P < 2 ^ w) :
    enc w f N &&& enc w g N = enc w (fun P => f P &&& g P) N := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, testBit_enc hw hf, testBit_enc hw hg,
    testBit_enc hw fun P hP => Nat.and_lt_two_pow _ (hg P hP), Nat.testBit_and]
  cases decide (j / w < N) <;> simp

theorem enc_add_split (w : ℕ) (f : ℕ → ℕ) (a b : ℕ) :
    enc w f (a + b) = enc w f a + 2 ^ (w * a) * enc w (fun P => f (P + a)) b := by
  simp only [enc, sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun P _ => ?_
  rw [Nat.mul_add, pow_add, add_comm a P]
  ring

/-- The first `a` digits. -/
theorem enc_mod {a b : ℕ} (hf : ∀ P < a, f P < 2 ^ w) :
    enc w f (a + b) % 2 ^ (w * a) = enc w f a := by
  rw [enc_add_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (enc_lt hf)]

/-- The digits from place `a` on. -/
theorem enc_div {a b : ℕ} (hf : ∀ P < a, f P < 2 ^ w) :
    enc w f (a + b) / 2 ^ (w * a) = enc w (fun P => f (P + a)) b := by
  rw [enc_add_split, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (enc_lt hf),
    zero_add]

/-- Digits are determined by the number. -/
theorem enc_inj (hw : 0 < w) (hf : ∀ P < N, f P < 2 ^ w) (hg : ∀ P < N, g P < 2 ^ w)
    (h : enc w f N = enc w g N) {P : ℕ} (hP : P < N) : f P = g P := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < w
  · have h1 := congrArg (fun x => Nat.testBit x (w * P + j)) h
    have h2 : (w * P + j) / w = P := by
      rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hj, add_zero]
    have h3 : (w * P + j) % w = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simpa [testBit_enc hw hf, testBit_enc hw hg, h2, h3, hP] using h1
  · have h1 : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)
    rw [Nat.testBit_lt_two_pow ((hf P hP).trans_le h1),
      Nat.testBit_lt_two_pow ((hg P hP).trans_le h1)]

/-- Shift and mask: the digits from place `a` on, divided by `2 ^ t` and rounded down. -/
theorem round_enc {t a : ℕ} (hw : 0 < w) (ht : t ≤ w)
    (hf : ∀ P < N, f P < 2 ^ w) :
    (enc w f N) >>> (t + w * a) &&& enc w (fun _ => 2 ^ (w - t) - 1) N =
      enc w (fun P => if P + a < N then f (P + a) / 2 ^ t else 0) N := by
  have hq : ∀ P < N, f P / 2 ^ t < 2 ^ (w - t) := fun P hP => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel ht]
    exact hf P hP
  have hle : 2 ^ (w - t) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ (w - t) := by positivity
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_enc hw hf,
    testBit_enc hw fun P _ => by omega, testBit_enc hw fun P hP => by
      split_ifs with h
      · exact (hq _ h).trans_le hle
      · positivity]
  have hd := Nat.div_add_mod j w
  have hm := Nat.mod_lt j hw
  rw [Nat.testBit_two_pow_sub_one]
  by_cases h1 : j % w < w - t
  · have e1 : (t + w * a + j) / w = j / w + a := by
      have : t + w * a + j = w * (j / w + a) + (t + j % w) := by
        rw [Nat.mul_add]; omega
      rw [this, Nat.mul_add_div hw, Nat.div_eq_of_lt (show t + j % w < w by omega), add_zero]
    have e2 : (t + w * a + j) % w = t + j % w := by
      have : t + w * a + j = w * (j / w + a) + (t + j % w) := by
        rw [Nat.mul_add]; omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (show t + j % w < w by omega)]
    rw [e1, e2]
    by_cases h2 : j / w + a < N
    · have h3 : j / w < N := by omega
      simp only [h1, h2, h3, decide_true, Bool.true_and, Bool.and_true, ite_true,
        Nat.testBit_div_two_pow]
      rw [add_comm t]
    · simp [h2]
  · have h3 : ∀ x, x < 2 ^ (w - t) → x.testBit (j % w) = false := fun x hx =>
      Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    by_cases h2 : j / w + a < N
    · simp [h1, h2, h3 _ (hq _ h2)]
    · simp [h1, h2]

/-- A square array as a double sum over rows and columns. -/
theorem enc_square (w n : ℕ) (F : ℕ → ℕ → ℕ) (hn : 0 < n) : ∀ k : ℕ,
    enc w (fun P => F (P / n) (P % n)) (n * k) =
      ∑ i ∈ range k, ∑ j ∈ range n, F i j * 2 ^ (w * (n * i + j))
  | 0 => by simp [enc]
  | k + 1 => by
    rw [sum_range_succ, ← enc_square w n F hn k, Nat.mul_succ, enc, sum_range_add, ← enc]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    simp only [Nat.mul_add_div hn, Nat.mul_add_mod, Nat.div_eq_of_lt hj', Nat.mod_eq_of_lt hj',
      add_zero]

/-- The number as an integer sum. -/
theorem enc_cast (w : ℕ) (f : ℕ → ℕ) (N : ℕ) :
    ((enc w f N : ℕ) : ℤ) = ∑ P ∈ range N, (f P : ℤ) * 2 ^ (w * P) := by
  simp [enc]

/-- An integer combination with digits in the allowed range is the number with these digits. -/
theorem enc_of_int (F : ℕ → ℤ) (hF : ∀ P < N, 0 ≤ F P) {x : ℕ}
    (hx : (x : ℤ) = ∑ P ∈ range N, F P * 2 ^ (w * P)) :
    x = enc w (fun P => (F P).toNat) N := by
  have : (x : ℤ) = (enc w (fun P => (F P).toNat) N : ℕ) := by
    rw [hx, enc_cast]
    exact sum_congr rfl fun P hP => by rw [Int.toNat_of_nonneg (hF P (mem_range.1 hP))]
  exact_mod_cast this

end PetrieDigits
