/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Ivanov's disk route: pointwise polygon bound and boundary constant

Two elementary ingredients of Ivanov's proof that a disk filling of the circle of length `2π`
has area `≥ 2π` (arXiv:0910.2257, Prop. 3.7 and §4), Riemannian case.

* `ivanov_polygon_sum_le`: covectors `wᵢ = rᵢ e^{iθᵢ}` with `rᵢ ≤ 1` and angle increments
  `αᵢ ≥ 0` summing to `2π` (cyclic order) satisfy `Σ rᵢ rᵢ₊₁ sin αᵢ ≤ 2π`, i.e.
  `Σ det(wᵢ, wᵢ₊₁) ≤ 2 · |B*|` with `|B*| = π`.
* `ivanov_boundary_constant`: the boundary term of §4, `(n / 2π) · 2 · (2π/n) · (π - 2π/n)`,
  equals `2π (1 - 2/n)`.
-/

open Finset

@[expose] public section

namespace IvanovPolygon

/-- One triangle: `r s sin α ≤ α` for `r, s ∈ [0, 1]` and `α ≥ 0`. -/
theorem mul_mul_sin_le {r s α : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hα : 0 ≤ α) : r * s * Real.sin α ≤ α := by
  rcases le_or_gt (Real.sin α) 0 with h | h
  · have : r * s * Real.sin α ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr0 hs0) h
    linarith
  · have hrs : r * s ≤ 1 := by nlinarith
    calc r * s * Real.sin α ≤ 1 * Real.sin α := by gcongr
      _ = Real.sin α := one_mul _
      _ ≤ α := Real.sin_le hα

/-- Sharp pointwise step (Riemannian Prop. 3.7): cyclically ordered covectors in the unit
disk have `Σ det(wᵢ, wᵢ₊₁) ≤ 2π`. -/
theorem ivanov_polygon_sum_le {n : ℕ} (r α : Fin n → ℝ) (next : Fin n → Fin n)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 2 * Real.pi) :
    ∑ i, r i * r (next i) * Real.sin (α i) ≤ 2 * Real.pi := by
  rw [← hsum]
  exact sum_le_sum fun i _ =>
    mul_mul_sin_le (hr0 i) (hr1 i) (hr0 _) (hr1 _) (hα i)

/-- Boundary constant of Ivanov §4: `n` equally spaced points give `I(f) = 2π(1 - 2/n)`. -/
theorem ivanov_boundary_constant {n : ℝ} (hn : n ≠ 0) :
    n / (2 * Real.pi) * (2 * (2 * Real.pi / n) * (Real.pi - 2 * Real.pi / n)) =
      2 * Real.pi * (1 - 2 / n) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end IvanovPolygon
