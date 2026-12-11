/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Higher-genus fillings: cutting, hyperelliptic quotients, handle dichotomy

Three ingredients of the genus `g ≥ 2` filling problem, each stated at the level where it is
an actual theorem. Topological surfaces are not modelled; the topology enters only through
Euler characteristics, and the geometry through metric inequalities.

## Cutting handles

A compact orientable surface of genus `g` with `b` boundary circles has
`χ = 2 - 2g - b` (`eulerChar`). Cutting a genus-`g` filling (`b = 1`) along `g` disjoint
non-separating curves leaves a genus-0 surface with `1 + 2g` boundary circles and the same `χ`
(`eulerChar_cut_handles`). Its pants decompositions have `-χ = 2g - 1` pairs of pants
(`pants_count`), and the cut surface has boundary length `2π + 2 ∑ Lᵢ`
(`cut_boundary_length`).

## The hyperelliptic quotient falls short by a factor of two

For an isometric involution `τ` of a metric space, `invDist x y = min (d x y) (d x (τ y))` is a
pseudometric (`invDist_triangle`), the quotient metric of `X / τ`. Riemann–Hurwitz with
`2g + 1` branch points gives `χ(M / τ) = 1`, a disk (`riemannHurwitz_hyperelliptic`).

If `τ` restricts to the half-turn of the boundary circle (the hyperelliptic involution of a
genus-`g` surface with one boundary circle does this: it has no fixed point there), the
quotient boundary is a circle of length `π`, not `2π` (`invDist_boundary_lower`). Lifting the
genus-0 bound `A ≥ L² / (2π)` from the quotient then gives only `Area(M) ≥ π`
(`hyperelliptic_lift_area`), and `π < 2π` (`hyperelliptic_lift_short`). So the quotient
argument by itself does **not** prove the conjecture for hyperelliptic fillings; a factor-2
improvement on the quotient (it is a disk with extra symmetry data) is what is missing.

## Handle-neck dichotomy

`handle_dichotomy`: either some handle curve has length `≥ δ`, or all are shorter than `δ`. In
the first branch an assumed collar inequality `A ≥ A₀ + w · Lᵢ` yields a definite surplus
`w δ` (`collar_surplus`). The pinching branch (Gromov–Hausdorff convergence to a genus-0
filling with identified points) is not formalized here.
-/

@[expose] public section

namespace HigherGenusFilling

open Finset

/-! ### Euler characteristic bookkeeping -/

/-- Euler characteristic of a compact orientable surface of genus `g` with `b` boundary
circles. -/
def eulerChar (g b : ℕ) : ℤ := 2 - 2 * g - b

/-- A filling of genus `g` (one boundary circle) has `χ = 1 - 2g`. -/
theorem eulerChar_filling (g : ℕ) : eulerChar g 1 = 1 - 2 * g := by
  unfold eulerChar; ring

/-- Cutting along `g` disjoint non-separating curves: genus drops to `0`, each cut adds two
boundary circles, and `χ` is unchanged (circles have `χ = 0`). -/
theorem eulerChar_cut_handles (g : ℕ) : eulerChar 0 (1 + 2 * g) = eulerChar g 1 := by
  unfold eulerChar; push_cast; ring

/-- A pair of pants has `χ = -1`. -/
theorem eulerChar_pants : eulerChar 0 3 = -1 := by decide

/-- A pants decomposition of a genus-`g` filling has `-χ = 2g - 1` pairs of pants. -/
theorem pants_count (g : ℕ) (hg : 1 ≤ g) :
    -eulerChar g 1 = ((2 * g - 1 : ℕ) : ℤ) := by
  rw [eulerChar_filling]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * g)]; ring

/-- Boundary length of the cut surface: the original circle plus two copies of each cut
curve. -/
theorem cut_boundary_length {g : ℕ} (L : Fin g → ℝ) :
    2 * Real.pi + ∑ i, (L i + L i) = 2 * Real.pi + 2 * ∑ i, L i := by
  rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring

/-- If every cut curve has nonnegative length, the cut surface's boundary is at least `2π`. -/
theorem cut_boundary_length_ge {g : ℕ} (L : Fin g → ℝ) (hL : ∀ i, 0 ≤ L i) :
    2 * Real.pi ≤ 2 * Real.pi + 2 * ∑ i, L i := by
  have := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset (Fin g))) => hL i
  linarith

/-- **Riemann–Hurwitz for the hyperelliptic involution.** A double cover of a surface with
`χ = 1` (a disk) branched at `2g + 1` points has `χ = 1 - 2g`, the Euler characteristic of a
genus-`g` filling. -/
theorem riemannHurwitz_hyperelliptic (g : ℕ) :
    2 * eulerChar 0 1 - (2 * g + 1 : ℕ) = eulerChar g 1 := by
  unfold eulerChar; push_cast; ring

/-! ### The quotient pseudometric of an isometric involution -/

variable {X : Type*} [MetricSpace X]

/-- Quotient distance of `X / τ` for an involution `τ`. -/
def invDist (τ : X → X) (x y : X) : ℝ := min (dist x y) (dist x (τ y))

theorem invDist_le_dist (τ : X → X) (x y : X) : invDist τ x y ≤ dist x y :=
  min_le_left _ _

theorem invDist_nonneg (τ : X → X) (x y : X) : 0 ≤ invDist τ x y :=
  le_min dist_nonneg dist_nonneg

theorem invDist_self (τ : X → X) (x : X) : invDist τ x x = 0 :=
  le_antisymm (by simpa using invDist_le_dist τ x x) (invDist_nonneg τ x x)

/-- `d(x, τ y) = d(y, τ x)` for an isometric involution. -/
theorem dist_inv_comm {τ : X → X} (hτ : Isometry τ) (hinv : ∀ x, τ (τ x) = x) (x y : X) :
    dist x (τ y) = dist y (τ x) := by
  rw [← hτ.dist_eq x (τ y), hinv, dist_comm]

theorem invDist_comm {τ : X → X} (hτ : Isometry τ) (hinv : ∀ x, τ (τ x) = x) (x y : X) :
    invDist τ x y = invDist τ y x := by
  unfold invDist; rw [dist_comm x y, dist_inv_comm hτ hinv]

/-- The triangle inequality for the quotient distance: chains through `τ` collapse because
`τ` is an isometric involution. -/
theorem invDist_triangle {τ : X → X} (hτ : Isometry τ) (hinv : ∀ x, τ (τ x) = x)
    (x y z : X) : invDist τ x z ≤ invDist τ x y + invDist τ y z := by
  have h1 : invDist τ x z ≤ dist x z := min_le_left _ _
  have h2 : invDist τ x z ≤ dist x (τ z) := min_le_right _ _
  have e1 : dist y z = dist (τ y) (τ z) := (hτ.dist_eq y z).symm
  have e2 : dist y (τ z) = dist (τ y) z := by rw [← hτ.dist_eq y (τ z), hinv]
  unfold invDist
  rcases min_cases (dist x y) (dist x (τ y)) with ⟨ha, -⟩ | ⟨ha, -⟩ <;>
    rcases min_cases (dist y z) (dist y (τ z)) with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
    rw [ha, hb]
  · exact h1.trans (dist_triangle x y z)
  · exact h2.trans (dist_triangle x y (τ z))
  · rw [e1]; exact h2.trans (dist_triangle x (τ y) (τ z))
  · rw [e2]; exact h1.trans (dist_triangle x (τ y) z)

/-- **Boundary of the quotient.** Suppose the boundary map `ι` satisfies the filling condition
`d(ι a, ι b) ≥ dS a b` and `τ` acts on it by the half-turn `h` (`τ (ι b) = ι (h b)`). Then the
quotient distance of boundary points is at least `min (dS a b) (dS a (h b))`: the distance on
the circle of length `π` obtained by identifying antipodes. -/
theorem invDist_boundary_lower {S : Type*} {τ : X → X} (ι : S → X) (dS : S → S → ℝ)
    (h : S → S) (hfill : ∀ a b, dS a b ≤ dist (ι a) (ι b)) (hτι : ∀ b, τ (ι b) = ι (h b))
    (a b : S) : min (dS a b) (dS a (h b)) ≤ invDist τ (ι a) (ι b) := by
  unfold invDist; rw [hτι]
  exact min_le_min (hfill a b) (hfill a (h b))

/-! ### Lifting the disk bound through the double cover -/

/-- The genus-0 (Pu–Gromov) bound for a circle of length `L`: the hemisphere area
`L² / (2π)`. At `L = 2π` this is `2π`. -/
theorem hemisphere_area_two_pi : (2 * Real.pi) ^ 2 / (2 * Real.pi) = 2 * Real.pi := by
  have : 2 * Real.pi ≠ 0 := by positivity
  field_simp

/-- **What the hyperelliptic quotient gives.** If `Area(M) = 2 Area(Q)` (the branch locus is
finite) and `Q` obeys the genus-0 bound for its boundary circle of length `π`, then
`Area(M) ≥ π`. -/
theorem hyperelliptic_lift_area {AM AQ : ℝ} (hcover : AM = 2 * AQ)
    (hdisk : Real.pi ^ 2 / (2 * Real.pi) ≤ AQ) : Real.pi ≤ AM := by
  have hp : Real.pi ^ 2 / (2 * Real.pi) = Real.pi / 2 := by
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hp] at hdisk; linarith

/-- The lifted bound `π` is strictly below the conjectured `2π`: the quotient argument alone
falls short by a factor of two. -/
theorem hyperelliptic_lift_short : Real.pi < 2 * Real.pi := by
  linarith [Real.pi_pos]

/-! ### Handle-neck dichotomy -/

/-- Either some handle curve has length at least `δ`, or every handle curve is shorter. -/
theorem handle_dichotomy {g : ℕ} (L : Fin g → ℝ) (δ : ℝ) :
    (∃ i, δ ≤ L i) ∨ ∀ i, L i < δ := by
  by_cases h : ∃ i, δ ≤ L i
  · exact Or.inl h
  · exact Or.inr fun i => lt_of_not_ge fun hi => h ⟨i, hi⟩

/-- **Collar surplus.** Given a collar inequality `A ≥ A₀ + w · Lᵢ` with `w ≥ 0`, a handle
curve of length `≥ δ` gives area at least `A₀ + w δ`. -/
theorem collar_surplus {A A₀ w Li δ : ℝ} (hw : 0 ≤ w) (hcollar : A₀ + w * Li ≤ A)
    (hlong : δ ≤ Li) : A₀ + w * δ ≤ A := by
  nlinarith

/-- The two branches combined: in the long-handle branch the surplus is strictly positive
when `w δ > 0`; in the short branch all handle curves are below `δ`. -/
theorem handle_neck_dichotomy {g : ℕ} (L : Fin g → ℝ) {A A₀ w δ : ℝ} (hw : 0 < w)
    (hδ : 0 < δ) (hcollar : ∀ i, A₀ + w * L i ≤ A) :
    A₀ < A ∨ ∀ i, L i < δ := by
  rcases handle_dichotomy L δ with ⟨i, hi⟩ | h
  · left
    have := collar_surplus hw.le (hcollar i) hi
    nlinarith [mul_pos hw hδ]
  · exact Or.inr h

end HigherGenusFilling

end
