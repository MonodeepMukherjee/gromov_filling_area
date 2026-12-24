/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# John's theorem as an area formula for surfaces in `ℓ∞`

A linear map from the plane to `ℓ∞ᴺ` has rows `aᵢ = (xᵢ, yᵢ)`. With weights `cᵢ ≥ 0`,
`∑ cᵢ = 2`, its John area density is the maximum of `√det (∑ cᵢ aᵢ aᵢᵀ)`.

* `det_gram`: `det (∑ cᵢ aᵢ aᵢᵀ) = ½ ∑ᵢⱼ cᵢ cⱼ (aᵢ ∧ aⱼ)²`.
* `det_gram_le_one`: the determinant is at most `1` if all rows are in the unit disc.
* `john_calibration`: the constant 2-form with coefficients `cᵢ cⱼ (aᵢ ∧ aⱼ)` calibrates the
  plane with rows `a` against every other plane. So flat faces minimise John area.
* `triple_le`: three contacts give the squared circumdiameter of the triangle whose sides are
  the shadow areas `|aᵢ ∧ aⱼ|`; `triple_attained` shows that it is attained.
* `two_contact_le`: if the triangle is not acute, the longest side is the maximum.
* `threshold`: the area test for `n` anchor pairs needs the factor `(1 - 1/n)²`.
-/

@[expose] public section

namespace GromovFillingArea.JohnArea

open Finset

variable {ι : Type*} [Fintype ι]

/-- The shadow area `aᵢ ∧ aⱼ` of rows `(xᵢ, yᵢ)` and `(xⱼ, yⱼ)`. -/
def wedge (x y : ι → ℝ) (i j : ι) : ℝ := x i * y j - y i * x j

/-- The determinant of `∑ cᵢ aᵢ aᵢᵀ`. -/
def gramDet (c x y : ι → ℝ) : ℝ :=
  (∑ i, c i * x i ^ 2) * (∑ i, c i * y i ^ 2) - (∑ i, c i * (x i * y i)) ^ 2

/-- Cauchy–Binet in the plane: the determinant is a quadratic form in the weights. -/
theorem det_gram (c x y : ι → ℝ) :
    2 * gramDet c x y = ∑ i, ∑ j, c i * c j * wedge x y i j ^ 2 := by
  have h : ∀ i j, c i * c j * wedge x y i j ^ 2 =
      (c i * x i ^ 2) * (c j * y j ^ 2) + (c i * y i ^ 2) * (c j * x j ^ 2)
        - 2 * ((c i * (x i * y i)) * (c j * (x j * y j))) := by
    intro i j; unfold wedge; ring
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  unfold gramDet
  ring

/-- Rows in the unit disc and weights of total mass two give determinant at most one. -/
theorem det_gram_le_one (c x y : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 2)
    (hu : ∀ i, x i ^ 2 + y i ^ 2 ≤ 1) : gramDet c x y ≤ 1 := by
  have htr : (∑ i, c i * x i ^ 2) + (∑ i, c i * y i ^ 2) ≤ 2 := by
    rw [← sum_add_distrib, ← hs]
    refine sum_le_sum fun i _ => ?_
    nlinarith [hc i, hu i]
  have hx : 0 ≤ ∑ i, c i * x i ^ 2 := sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have hy : 0 ≤ ∑ i, c i * y i ^ 2 := sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  unfold gramDet
  nlinarith [sq_nonneg (∑ i, c i * (x i * y i)),
    sq_nonneg ((∑ i, c i * x i ^ 2) - ∑ i, c i * y i ^ 2)]

/-- **Calibration.** Let `c` be John weights for the plane with rows `(x, y)`. The constant
2-form with coefficients `cᵢ cⱼ (aᵢ ∧ aⱼ)` takes the value `2 det` on that plane and at most
`2 √det` on any plane with rows `(x', y')` in the unit disc (squared here). -/
theorem john_calibration (c x y x' y' : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 2)
    (hu : ∀ i, x' i ^ 2 + y' i ^ 2 ≤ 1) :
    (∑ i, ∑ j, c i * c j * wedge x y i j * wedge x' y' i j) ^ 2 ≤
      2 * (2 * gramDet c x y) := by
  have h1 := det_gram_le_one c x' y' hc hs hu
  have h2 := det_gram c x' y'
  have h3 := det_gram c x y
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
    (fun p => √(c p.1 * c p.2) * wedge x y p.1 p.2)
    (fun p => √(c p.1 * c p.2) * wedge x' y' p.1 p.2)
  simp only [Fintype.sum_prod_type] at hcs
  have hsq : ∀ i j, √(c i * c j) * √(c i * c j) = c i * c j := fun i j =>
    Real.mul_self_sqrt (mul_nonneg (hc i) (hc j))
  have e1 : ∀ i j, √(c i * c j) * wedge x y i j * (√(c i * c j) * wedge x' y' i j) =
      c i * c j * wedge x y i j * wedge x' y' i j := by
    intro i j
    linear_combination (wedge x y i j * wedge x' y' i j) * hsq i j
  have e2 : ∀ (u v : ι → ℝ) (i j : ι), (√(c i * c j) * wedge u v i j) ^ 2 =
      c i * c j * wedge u v i j ^ 2 := by
    intro u v i j
    linear_combination (wedge u v i j ^ 2) * hsq i j
  simp_rw [e1, e2] at hcs
  rw [← h2, ← h3] at hcs
  have h0 : 0 ≤ 2 * gramDet c x y := by
    rw [h3]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hc i) (hc j)) (sq_nonneg _)
  nlinarith

/-- Equality in `john_calibration` at the plane itself: the form takes the value `2 det`. -/
theorem john_calibration_self (c x y : ι → ℝ) :
    ∑ i, ∑ j, c i * c j * wedge x y i j * wedge x y i j = 2 * gramDet c x y := by
  rw [det_gram]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Sixteen times the squared Heron area of the triangle with squared sides `p, q, r`. -/
def heron (p q r : ℝ) : ℝ := 2 * (p * q + q * r + r * p) - p ^ 2 - q ^ 2 - r ^ 2

/-- **Three contacts.** With squared shadow areas `p, q, r` and weights of total mass two, the
determinant is at most `4pqr / heron`, the squared circumdiameter of the triangle. -/
theorem triple_le (p q r a b c : ℝ) (hr : 0 < r)
    (hH : 0 < heron p q r) (hs : a + b + c = 2) :
    a * b * p + b * c * q + c * a * r ≤ 4 * p * q * r / heron p q r := by
  rw [le_div_iff₀ hH]
  obtain rfl : c = 2 - a - b := by linarith
  have hr' : 0 < 4 * r := by linarith
  refine le_of_mul_le_mul_left ?_ hr'
  have key : 4 * r * (4 * p * q * r) - 4 * r *
      ((a * b * p + b * (2 - a - b) * q + (2 - a - b) * a * r) * heron p q r) =
      (heron p q r) * (2 * r * a + (q + r - p) * b - 2 * r) ^ 2 +
        (heron p q r * b - 2 * r * (p + q - r)) ^ 2 := by
    unfold heron; ring
  nlinarith [mul_nonneg hH.le (sq_nonneg (2 * r * a + (q + r - p) * b - 2 * r)),
    sq_nonneg (heron p q r * b - 2 * r * (p + q - r))]

/-- The bound of `triple_le` is attained at explicit weights of total mass two. -/
theorem triple_attained (p q r : ℝ) (hH : 0 < heron p q r) :
    let H := heron p q r
    let a := 2 * q * (p + r - q) / H
    let b := 2 * r * (p + q - r) / H
    let c := 2 * p * (q + r - p) / H
    a + b + c = 2 ∧ a * b * p + b * c * q + c * a * r = 4 * p * q * r / H := by
  have hne : heron p q r ≠ 0 := hH.ne'
  refine ⟨?_, ?_⟩
  · rw [← add_div, ← add_div, div_eq_iff hne]
    unfold heron; ring
  · field_simp
    unfold heron; ring

/-- **Two contacts.** If `p ≥ q + r`, no weights beat the longest side. -/
theorem two_contact_le (p q r a b c : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hpq : q + r ≤ p) (hs : a + b + c = 2) :
    a * b * p + b * c * q + c * a * r ≤ p := by
  have hp : 0 ≤ p := by linarith
  have h1 : b * c * q + c * a * r ≤ c * (max a b) * (q + r) := by
    have := le_max_left a b
    have := le_max_right a b
    nlinarith [mul_nonneg (mul_nonneg hc hq) (sub_nonneg.2 (le_max_right a b)),
      mul_nonneg (mul_nonneg hc hr) (sub_nonneg.2 (le_max_left a b))]
  have hm : 0 ≤ max a b := le_trans ha (le_max_left a b)
  have h2 : c * (max a b) * (q + r) ≤ c * (max a b) * p :=
    mul_le_mul_of_nonneg_left hpq (mul_nonneg hc hm)
  have h3 : a * b + c * max a b ≤ 1 := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (b - 1)]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (a - 1)]
  nlinarith [mul_le_mul_of_nonneg_right h3 hp]

/-- **Corrected test.** If distances on the rim are kept only up to the factor `1 - 1/n`, the
surface must be enlarged by `(1 - 1/n)⁻¹`. The enlarged area is below `2π` exactly when the
original area is below `2π (1 - 1/n)²`. -/
theorem threshold (n area : ℝ) (hn : 1 < n) :
    area * ((1 - 1 / n)⁻¹) ^ 2 < 2 * Real.pi ↔ area < 2 * Real.pi * (1 - 1 / n) ^ 2 := by
  have h : 0 < 1 - 1 / n := by
    rw [sub_pos, div_lt_one (by linarith)]; exact hn
  rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]

end GromovFillingArea.JohnArea
