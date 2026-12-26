/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Form

/-!
# The boundary integral of the Petrie-cube calibration

Let the boundary circle have the parameter `s = 42 t / π ∈ [0, 84]`. On it the `i`-th boundary
function is half of `interpZ i`, the piecewise linear function with the integer values
`uZ i m = tentZ (m - 2 i) - 21` at the integers `m`, where `tentZ` is the triangle wave of period
`84` and height `42`. On a unit interval such a function stays in one cell, so the boundary
integrals of its unit ramps are trapezoid sums (`rim_realized`). Their weighted total is
`obj8 / 8` (`boundary_total`).
-/

@[expose] public section

namespace Petrie21Rim

open Petrie21Calibration TorusBoundary Set MeasureTheory intervalIntegral

/-- The triangle wave of period `84` with values in `[0, 42]`. -/
def tentZ (n : ℤ) : ℤ := min (n % 84) (84 - n % 84)

/-- Twice the rim value of the `i`-th boundary function at the integer `m`. -/
def uZ (i m : ℤ) : ℤ := tentZ (m - 2 * i) - 21

/-- Twice the unit ramp at `c`, at half of an integer. -/
def rampZ (c n : ℤ) : ℤ := max 0 (min 2 (n - 2 * c))

theorem clampc_half (c n : ℤ) : clampc c ((n : ℝ) / 2) = (rampZ c n : ℝ) / 2 := by
  unfold clampc rampZ
  push_cast
  rw [← max_div_div_right (by norm_num : (0 : ℝ) ≤ 2),
    ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  · norm_num
  · congr 1
    · norm_num
    · ring

theorem tentZ_step (n : ℤ) : tentZ (n + 1) - tentZ n = 1 ∨ tentZ (n + 1) - tentZ n = -1 := by
  unfold tentZ
  omega

theorem uZ_step (i m : ℤ) : uZ i (m + 1) - uZ i m = 1 ∨ uZ i (m + 1) - uZ i m = -1 := by
  have h := tentZ_step (m - 2 * i)
  unfold uZ
  rw [show m + 1 - 2 * i = m - 2 * i + 1 by ring]
  omega

/-- The piecewise linear interpolation of the integer rim values `uZ i`. -/
noncomputable def interpZ (i : ℤ) (s : ℝ) : ℝ :=
  (uZ i ⌊s⌋ : ℝ) + ((uZ i (⌊s⌋ + 1) : ℝ) - uZ i ⌊s⌋) * (s - ⌊s⌋)

theorem interpZ_piece (i : ℤ) (m : ℕ) {t : ℝ} (ht : t ∈ Icc (m : ℝ) ((m : ℝ) + 1)) :
    interpZ i t = (uZ i m : ℝ) + ((uZ i ((m : ℤ) + 1) : ℝ) - uZ i m) * (t - m) := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · have hf : ⌊t⌋ = (m : ℤ) + 1 :=
      Int.floor_eq_iff.2 ⟨by rw [h]; push_cast; linarith, by rw [h]; push_cast; linarith⟩
    unfold interpZ
    rw [hf, h]
    push_cast
    ring
  · have hf : ⌊t⌋ = (m : ℤ) :=
      Int.floor_eq_iff.2 ⟨by push_cast; exact ht.1, by push_cast; linarith⟩
    unfold interpZ
    rw [hf]
    push_cast
    ring

theorem interpZ_val (i : ℤ) (m : ℕ) : interpZ i m = uZ i m := by
  unfold interpZ
  rw [Int.floor_natCast]
  simp

/-- Half of the interpolation is affine on a unit interval and stays in one unit cell. -/
theorem half_interpZ (i : ℤ) (m : ℕ) :
    (∃ p q : ℝ, ∀ t ∈ Icc (m : ℝ) ((m : ℝ) + 1), interpZ i t / 2 = p + q * t) ∧
    ∃ k : ℤ, ∀ t ∈ Icc (m : ℝ) ((m : ℝ) + 1),
      (k : ℝ) ≤ interpZ i t / 2 ∧ interpZ i t / 2 ≤ k + 1 := by
  constructor
  · refine ⟨((uZ i m : ℝ) - ((uZ i ((m : ℤ) + 1) : ℝ) - uZ i m) * m) / 2,
      ((uZ i ((m : ℤ) + 1) : ℝ) - uZ i m) / 2, fun t ht => ?_⟩
    rw [interpZ_piece i m ht]
    ring
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * k ≤ uZ i m ∧ uZ i m ≤ 2 * k + 2 ∧
        2 * k ≤ uZ i ((m : ℤ) + 1) ∧ uZ i ((m : ℤ) + 1) ≤ 2 * k + 2 := by
      have h := uZ_step i m
      refine ⟨min (uZ i m) (uZ i ((m : ℤ) + 1)) / 2, ?_⟩
      omega
    obtain ⟨h1, h2, h3, h4⟩ := hk
    have h1' : (2 : ℝ) * k ≤ uZ i m := by exact_mod_cast h1
    have h2' : (uZ i m : ℝ) ≤ 2 * k + 2 := by exact_mod_cast h2
    have h3' : (2 : ℝ) * k ≤ uZ i ((m : ℤ) + 1) := by exact_mod_cast h3
    have h4' : (uZ i ((m : ℤ) + 1) : ℝ) ≤ 2 * k + 2 := by exact_mod_cast h4
    refine ⟨k, fun t ht => ?_⟩
    rw [interpZ_piece i m ht]
    have a1 : 0 ≤ t - m := by linarith [ht.1]
    have a2 : 0 ≤ 1 - (t - m) := by linarith [ht.2]
    constructor <;> nlinarith [mul_nonneg a1 (sub_nonneg.2 h3'), mul_nonneg a2 (sub_nonneg.2 h1'),
      mul_nonneg a1 (sub_nonneg.2 h4'), mul_nonneg a2 (sub_nonneg.2 h2')]

/-- The trapezoid sum for the boundary functions `i`, `j` and the ramps at `a`, `b`, eight
times. -/
def jZ (i j a b : ℤ) : ℤ :=
  ∑ m ∈ Finset.range 84, (rampZ a (uZ i m) + rampZ a (uZ i ((m : ℤ) + 1))) *
    (rampZ b (uZ j ((m : ℤ) + 1)) - rampZ b (uZ j m))

/-- **The rim integral of the realized boundary functions.** -/
theorem rim_realized (i j a b : ℤ) :
    ∫ s in (0 : ℝ)..84, clampc a (interpZ i s / 2) *
      deriv (fun t => clampc b (interpZ j t / 2)) s = (jZ i j a b : ℝ) / 8 := by
  have piece_m : ∀ m : ℕ,
      IntervalIntegrable (fun s => clampc a (interpZ i s / 2) *
        deriv (fun t => clampc b (interpZ j t / 2)) s) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) ∧
      ∫ s in (m : ℝ)..((m + 1 : ℕ) : ℝ), clampc a (interpZ i s / 2) *
        deriv (fun t => clampc b (interpZ j t / 2)) s =
        (((rampZ a (uZ i m) + rampZ a (uZ i ((m : ℤ) + 1))) *
          (rampZ b (uZ j ((m : ℤ) + 1)) - rampZ b (uZ j m)) : ℤ) : ℝ) / 8 := by
    intro m
    obtain ⟨hu, k₁, hk₁⟩ := half_interpZ i m
    obtain ⟨hv, k₂, hk₂⟩ := half_interpZ j m
    have hab : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have h := affine_piece hab (clamp_piece a hu k₁ hk₁) (clamp_piece b hv k₂ hk₂)
    have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have e : ∀ l : ℤ, interpZ l ((m : ℝ) + 1) = uZ l ((m : ℤ) + 1) := fun l => by
      rw [← hc, interpZ_val]
      push_cast
      rfl
    rw [e, e, interpZ_val, interpZ_val, clampc_half, clampc_half, clampc_half, clampc_half] at h
    rw [hc]
    refine ⟨h.1, h.2.trans ?_⟩
    push_cast
    ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ))
    (f := fun s => clampc a (interpZ i s / 2) * deriv (fun t => clampc b (interpZ j t / 2)) s)
    (n := 84) (fun k _ => (piece_m k).1)
  simp only [Nat.cast_zero, Nat.cast_ofNat] at hsum
  rw [← hsum, jZ, Int.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun m _ => (piece_m m).2

/-- The weighted trapezoid total for the pair `i, j`. -/
noncomputable def pairVal (i j : ℕ) : ℤ :=
  ∑ a ∈ Finset.range 22, ∑ b ∈ Finset.range 22,
    wz (j - i) (mrg a) (mrg b) * jZ i j ((a : ℤ) - 11) ((b : ℤ) - 11)

/-- The integer objective, eight times the weighted sum of the trapezoid sums. -/
noncomputable def obj8 : ℤ :=
  ∑ i ∈ Finset.range 21, ∑ j ∈ Finset.range 21, if i < j then pairVal i j else 0

/-- **The boundary total.** -/
theorem boundary_total :
    ∑ i ∈ Finset.range 21, ∑ j ∈ Finset.range 21, (if i < j then
      ∑ a ∈ Finset.range 22, ∑ b ∈ Finset.range 22, (wz (j - i) (mrg a) (mrg b) : ℝ) *
        ∫ s in (0 : ℝ)..84, clampc ((a : ℤ) - 11) (interpZ (i : ℤ) s / 2) *
          deriv (fun t => clampc ((b : ℤ) - 11) (interpZ (j : ℤ) t / 2)) s
      else 0) = (obj8 : ℝ) / 8 := by
  simp only [rim_realized]
  unfold obj8 pairVal
  push_cast
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [Finset.sum_div, mul_div_assoc]
  · simp

/-! ### The value of the objective -/

/-- A sum over a period does not change under a shift. -/
theorem sum_shift {G : ℤ → ℤ} (hG : ∀ m, G (m + 84) = G m) :
    ∑ m ∈ Finset.range 84, G ((m : ℤ) + 1) = ∑ m ∈ Finset.range 84, G m := by
  have h1 := Finset.sum_range_succ (fun m : ℕ => G m) 84
  have h2 := Finset.sum_range_succ' (fun m : ℕ => G m) 84
  have h3 := hG 0
  push_cast at h1 h2
  rw [zero_add] at h3
  rw [h1, h3] at h2
  linarith

theorem uZ_period (i m : ℤ) : uZ i (m + 84) = uZ i m := by
  unfold uZ tentZ
  omega

theorem uZ_shift (i m : ℤ) : uZ (i + 1) (m + 1 + 1) = uZ i m := by
  unfold uZ
  congr 2
  ring

theorem jZ_shift (i j a b : ℤ) : jZ (i + 1) (j + 1) a b = jZ i j a b := by
  set G : ℤ → ℤ := fun m => (rampZ a (uZ (i + 1) m) + rampZ a (uZ (i + 1) (m + 1))) *
    (rampZ b (uZ (j + 1) (m + 1)) - rampZ b (uZ (j + 1) m)) with hG
  have hp : ∀ m, G (m + 84) = G m := fun m => by
    rw [hG]
    simp only
    rw [show m + 84 + 1 = m + 1 + 84 by ring]
    simp only [uZ_period]
  have h1 := sum_shift hp
  have h2 := sum_shift (G := fun m => G (m + 1)) fun m => by
    rw [show m + 84 + 1 = m + 1 + 84 by ring, hp]
  change ∑ m ∈ Finset.range 84, G m = _
  rw [← h1, ← h2]
  exact Finset.sum_congr rfl fun m _ => by simp only [hG, uZ_shift]

theorem pairVal_eq (i k : ℕ) : pairVal i (i + k) = pairVal 0 k := by
  induction i with
  | zero => rw [zero_add]
  | succ i ih =>
    rw [← ih]
    unfold pairVal
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show i + 1 + k - (i + 1) = i + k - i by omega]
    have h := jZ_shift i (i + k) ((a : ℤ) - 11) ((b : ℤ) - 11)
    rw [Nat.cast_succ, show ((i + 1 + k : ℕ) : ℤ) = i + k + 1 by push_cast; ring, Nat.cast_add, h]

/-- A form of `pairVal 0 k` that the kernel evaluates quickly: on each unit interval only one
ramp of the second function moves. -/
noncomputable def fastVal (k : ℕ) : ℤ :=
  ∑ m ∈ Finset.range 84, ∑ b ∈ Finset.range 22,
    if rampZ ((b : ℤ) - 11) (uZ k ((m : ℤ) + 1)) = rampZ ((b : ℤ) - 11) (uZ k m) then 0 else
      (∑ a ∈ Finset.range 22, wz k (mrg a) (mrg b) *
        (rampZ ((a : ℤ) - 11) (uZ 0 m) + rampZ ((a : ℤ) - 11) (uZ 0 ((m : ℤ) + 1)))) *
      (rampZ ((b : ℤ) - 11) (uZ k ((m : ℤ) + 1)) - rampZ ((b : ℤ) - 11) (uZ k m))

theorem pairVal_eq_fast (k : ℕ) : pairVal 0 k = fastVal k := by
  have h1 : fastVal k = ∑ m ∈ Finset.range 84, ∑ b ∈ Finset.range 22, ∑ a ∈ Finset.range 22,
      wz k (mrg a) (mrg b) *
        ((rampZ ((a : ℤ) - 11) (uZ 0 m) + rampZ ((a : ℤ) - 11) (uZ 0 ((m : ℤ) + 1))) *
        (rampZ ((b : ℤ) - 11) (uZ k ((m : ℤ) + 1)) - rampZ ((b : ℤ) - 11) (uZ k m))) := by
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · simp [h]
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1, Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
  unfold pairVal jZ
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  simp

end Petrie21Rim
