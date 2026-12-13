/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Ivanov route, milestone 2: the inscribed-polygon bound `Σ det(ξᵢ, ξᵢ₊₁) ≤ 2π`

Step 8 of `plans/ivanov_disk_route.md` (Ivanov, Prop. 3.7, Euclidean case). Covectors
`ξᵢ = rᵢ (cos θᵢ, sin θᵢ)` with `0 ≤ rᵢ ≤ 1`, taken in cyclic order
(`θ₀ ≤ θ₁ ≤ ⋯ ≤ θₙ = θ₀ + 2π`), satisfy `Σᵢ det(ξᵢ, ξᵢ₊₁) ≤ 2π`, i.e. twice the area of
the polygon `ξ₀ … ξₙ₋₁` is at most twice the area `π` of the unit disk.

* `det_polar`: `det(r(cos a, sin a), s(cos b, sin b)) = r s sin(b - a)`.
* `mul_mul_sin_le`: one term is at most its angular gap.
* `sum_det_cyclic_le_two_pi`: the sharp pointwise bound.
-/

@[expose] public section

namespace IvanovPolygon

open Real Finset

/-- The `2 × 2` determinant of two plane vectors. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The covector of length `r` at angle `θ`. -/
noncomputable def polar (r θ : ℝ) : ℝ × ℝ := (r * cos θ, r * sin θ)

theorem det_polar (r s a b : ℝ) :
    det2 (polar r a) (polar s b) = r * s * sin (b - a) := by
  simp only [det2, polar, sin_sub]
  ring

/-- A single term `r s sin g` with `0 ≤ r, s ≤ 1` is at most the gap `g ≥ 0`. -/
theorem mul_mul_sin_le {r s g : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hg : 0 ≤ g) : r * s * sin g ≤ g := by
  have hrs0 : 0 ≤ r * s := mul_nonneg hr0 hs0
  have hrs1 : r * s ≤ 1 := by nlinarith
  rcases le_total 0 (sin g) with h | h
  · calc r * s * sin g ≤ 1 * sin g := mul_le_mul_of_nonneg_right hrs1 h
      _ = sin g := one_mul _
      _ ≤ g := sin_le hg
  · exact (mul_nonpos_of_nonneg_of_nonpos hrs0 h).trans hg

/-- **Inscribed-polygon bound.** Covectors of norm `≤ 1` in cyclic order around the circle
(`θ` nondecreasing on `0..n`, `θ n = θ 0 + 2π`) have `Σ det(ξᵢ, ξᵢ₊₁) ≤ 2π`. -/
theorem sum_det_cyclic_le_two_pi (n : ℕ) (r θ : ℕ → ℝ)
    (hr0 : ∀ i ≤ n, 0 ≤ r i) (hr1 : ∀ i ≤ n, r i ≤ 1)
    (hθ : ∀ i < n, θ i ≤ θ (i + 1)) (hwrap : θ n = θ 0 + 2 * π) :
    ∑ i ∈ range n, det2 (polar (r i) (θ i)) (polar (r (i + 1)) (θ (i + 1))) ≤ 2 * π := by
  have key : ∀ i ∈ range n,
      det2 (polar (r i) (θ i)) (polar (r (i + 1)) (θ (i + 1))) ≤ θ (i + 1) - θ i := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [det_polar]
    exact mul_mul_sin_le (hr0 i hi'.le) (hr1 i hi'.le) (hr0 _ hi') (hr1 _ hi')
      (sub_nonneg.2 (hθ i hi'))
  calc _ ≤ ∑ i ∈ range n, (θ (i + 1) - θ i) := sum_le_sum key
    _ = θ n - θ 0 := sum_range_sub θ n
    _ = 2 * π := by rw [hwrap]; ring

end IvanovPolygon

end
