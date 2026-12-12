/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Combinatorial bounds for Jenkins–Strebel decompositions of `Σ_{g,n}`

Euler-characteristic bookkeeping for the critical graph of a Jenkins–Strebel differential and
for the cylinder (pants) decomposition of a genus-`g` surface with `n` boundary components.
Everything is integer arithmetic; no `decide`.

* `RibbonGraph.vertices_le`, `RibbonGraph.edges_le` — a ribbon graph with all valences `≥ 3`,
  embedded in `Σ_g` with `n` faces, has `V ≤ 4g - 4 + 2n` and `E ≤ 6g - 6 + 3n`;
* `PantsDecomposition.curves_eq` — a pants decomposition of `Σ_{g,n}` has exactly
  `3g - 3 + n` interior curves, hence at most that many essential cylinders; for one boundary
  component (`n = 1`) this is `3g - 2`, plus the boundary collar gives `3g - 1` cylinders.

## Scope

These are the topological counts only. They give no area lower bound: the analytic step
(trajectory length `≥ L_j`) is a hypothesis in `JenkinsStrebelFilling`, and it fails for the
round hemisphere (`JenkinsStrebelFilling.mercator_trajectory_short`). Nothing here proves the
filling area conjecture for any genus `g ≥ 1`.
-/

@[expose] public section

namespace JenkinsStrebelUniform

/-- Euler data of a ribbon graph with valence `≥ 3` on a closed genus-`g` surface whose `n`
faces correspond to the boundary components / punctures. -/
structure RibbonGraph (g n : ℕ) where
  V : ℕ
  E : ℕ
  euler : (V : ℤ) - E + n = 2 - 2 * g
  valence : 3 * V ≤ 2 * E

namespace RibbonGraph

variable {g n : ℕ} (R : RibbonGraph g n)

theorem edges_eq : (R.E : ℤ) = R.V + 2 * g - 2 + n := by
  have := R.euler; linarith

theorem vertices_le : (R.V : ℤ) ≤ 4 * g - 4 + 2 * n := by
  have h1 := R.edges_eq
  have h2 : (3 * R.V : ℤ) ≤ 2 * R.E := by exact_mod_cast R.valence
  linarith

theorem edges_le : (R.E : ℤ) ≤ 6 * g - 6 + 3 * n := by
  have := R.vertices_le; have := R.edges_eq; linarith

/-- One boundary component: `V ≤ 4g - 2`, `E ≤ 6g - 3`. -/
theorem one_boundary (R : RibbonGraph g 1) :
    (R.V : ℤ) ≤ 4 * g - 2 ∧ (R.E : ℤ) ≤ 6 * g - 3 := by
  have := R.vertices_le; have := R.edges_le; constructor <;> push_cast at * <;> linarith

/-- A valence-`≥ 3` ribbon graph with one face forces `g ≥ 1` (a disk's spine is a tree). -/
theorem one_boundary_genus_pos (R : RibbonGraph g 1) (hV : 1 ≤ R.V) : 1 ≤ g := by
  have := R.vertices_le
  have : (1 : ℤ) ≤ R.V := by exact_mod_cast hV
  have : (1 : ℤ) ≤ g := by push_cast at *; linarith
  exact_mod_cast this

end RibbonGraph

/-- A pants decomposition of `Σ_{g,n}`: `P` pairs of pants glued along `C` interior curves.
Counting pants cuffs gives `3P = 2C + n`; Euler characteristic gives `-P = 2 - 2g - n`. -/
structure PantsDecomposition (g n : ℕ) where
  P : ℕ
  C : ℕ
  cuffs : 3 * P = 2 * C + n
  euler : -(P : ℤ) = 2 - 2 * g - n

namespace PantsDecomposition

variable {g n : ℕ} (D : PantsDecomposition g n)

theorem pants_eq : (D.P : ℤ) = 2 * g - 2 + n := by
  have := D.euler; linarith

theorem curves_eq : (D.C : ℤ) = 3 * g - 3 + n := by
  have h1 := D.pants_eq
  have h2 : (3 * D.P : ℤ) = 2 * D.C + n := by exact_mod_cast D.cuffs
  linarith

/-- Interior cylinders plus the `n` boundary collars: `3g - 3 + 2n`. -/
theorem cylinders_eq : (D.C : ℤ) + n = 3 * g - 3 + 2 * n := by
  have := D.curves_eq; linarith

/-- For one boundary component: at most `3g - 1` cylinders including the boundary collar. -/
theorem one_boundary_cylinders (D : PantsDecomposition g 1) : (D.C : ℤ) + 1 = 3 * g - 1 := by
  have := D.cylinders_eq; push_cast at this; linarith

end PantsDecomposition

/-- A Jenkins–Strebel differential has at most as many cylinders as a pants decomposition has
curves plus collars, since cylinder core curves are disjoint and pairwise non-homotopic. The
count `N ≤ C + n` is taken as the hypothesis `hN`. -/
theorem cylinder_count_le {g n N : ℕ} (D : PantsDecomposition g n) (hN : N ≤ D.C + n) :
    (N : ℤ) ≤ 3 * g - 3 + 2 * n := by
  have := D.cylinders_eq
  have : (N : ℤ) ≤ D.C + n := by exact_mod_cast hN
  linarith

end JenkinsStrebelUniform
