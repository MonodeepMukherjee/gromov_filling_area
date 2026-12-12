/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.MengerEdgeDisjoint
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-!
# Menger's theorem on dual graphs of wallsystems

Model: the dual graph `G*` of a cellular wallsystem is a finite directed multigraph
`src tgt : E → V` listing each dual edge in both orientations; boundary segments
`s : Fin (2n) → V`. Hop distance is encoded by the BFS balls `hopBall a k` (vertices within `k`
steps of `a`); the isometric boundary condition `d(sᵢ, sⱼ) ≥ circ(i, j)` reads
`sⱼ ∈ hopBall sᵢ k → circ i j ≤ k`.

## Results

* `menger_dual_flow`: if every cut separating two boundary arcs has at least `k` dual edges,
  Menger's theorem gives a unit flow of value `k` (a union of `k` edge-disjoint dual paths and
  cycles) between the arcs.
* `hopBall_lipschitz`: a potential that grows by at most one per edge bounds hop distance; this
  is how the isometric lower bound is checked.
* **Counterexample** (`cycle6_isometric`, `cycle6_halfCut`, `cycle6_flow_le_two`): the isometric
  boundary condition alone does **not** make half-circle cuts have `n` edges. The bare
  `6`-cycle with `sᵢ = i` (`n = 3`) satisfies `d(sᵢ, sⱼ) = circ(i, j)`, yet the half-circle
  `{s₀, s₁, s₂}` is cut from `{s₃, s₄, s₅}` by `2 < 3` edges, so no unit flow between them has
  value above `2`.

## What this means for the Menger route

The cut bound `≥ n` must come from the **surface topology** of a genuine wallsystem
(Cossarini's walls are closed curves or boundary-to-boundary arcs), not from the distance
condition. The `6`-cycle is the dual of no wallsystem on a surface with `n = 3` walls: it has `0`
crossings, below `n(n-1)/2 = 3`. The crossing step (two dual paths joining interlacing boundary
pairs must cross in a planar dual) needs the Jordan curve theorem, which Mathlib lacks. It is not
formalized here, and neither is Cossarini's `n(n-1)/2` bound.
-/

open Finset MengerEdgeDisjoint

@[expose] public section

namespace MengerDiscreteFAC

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  (src tgt : E → V)

/-- Vertices within `k` dual steps of `a`. -/
def hopBall (a : V) : ℕ → Finset V
  | 0 => {a}
  | k + 1 => hopBall a k ∪ univ.filter (fun v => ∃ u ∈ hopBall a k, ∃ e, src e = u ∧ tgt e = v)

/-- **Lipschitz potentials bound hop distance.** -/
theorem hopBall_lipschitz (φ : V → ℕ) (hφ : ∀ e, φ (tgt e) ≤ φ (src e) + 1) (a : V) :
    ∀ k, ∀ v ∈ hopBall src tgt a k, φ v ≤ φ a + k := by
  intro k
  induction k with
  | zero => intro v hv; simp [hopBall] at hv; simp [hv]
  | succ k ih =>
    intro v hv
    simp only [hopBall, mem_union, mem_filter, mem_univ, true_and] at hv
    rcases hv with hv | ⟨u, hu, e, rfl, rfl⟩
    · have := ih v hv; omega
    · have := ih _ hu; have := hφ e; omega

/-- Circular distance between boundary indices on `Fin (2n)`. -/
def circ {m : ℕ} (i j : Fin m) : ℕ := min (j - i).val (i - j).val

/-- The isometric boundary condition `d(sᵢ, sⱼ) ≥ circ(i, j)`, hop-distance form. -/
def IsometricBoundary {m : ℕ} (s : Fin m → V) : Prop :=
  ∀ i j k, s j ∈ hopBall src tgt (s i) k → circ i j ≤ k

omit [Fintype V] in
/-- **Menger on the dual graph.** If every cut separating the boundary arcs `A` and `B` has at
least `k` dual edges, there is a unit flow of value at least `k` from `A` to `B`. -/
theorem menger_dual_flow [Finite V] {A B : Finset V} (hAB : Disjoint A B) (k : ℕ)
    (hcut : ∀ X : Finset V, A ⊆ X → Disjoint X B → k ≤ outCut src tgt X) :
    ∃ F : Finset E, IsFlow src tgt A B F ∧ (k : ℤ) ≤ value src tgt A F :=
  menger_edge src tgt hAB k hcut

/-! ### The `6`-cycle counterexample -/

/-- Darts of the `6`-cycle: `(i, true)` is `i → i+1`, `(i, false)` is `i+1 → i`. -/
def c6src : Fin 6 × Bool → Fin 6
  | (i, true) => i
  | (i, false) => i + 1

/-- Heads of the darts of the `6`-cycle. -/
def c6tgt : Fin 6 × Bool → Fin 6
  | (i, true) => i + 1
  | (i, false) => i

/-- The circular distance from `i` grows by at most one along each dart of the `6`-cycle. -/
theorem c6_lip : ∀ (i : Fin 6) (e : Fin 6 × Bool), circ i (c6tgt e) ≤ circ i (c6src e) + 1 := by
  decide

/-- **The `6`-cycle satisfies the isometric boundary condition** with `sᵢ = i`. -/
theorem cycle6_isometric : IsometricBoundary c6src c6tgt (id : Fin 6 → Fin 6) := by
  intro i j k hj
  have := hopBall_lipschitz c6src c6tgt (circ i) (c6_lip i) i k j hj
  have h0 : circ i i = 0 := by simp [circ]
  omega

/-- The half-circle `{0, 1, 2}` of the `6`-cycle is cut off by only two edges. -/
theorem cycle6_halfCut : outCut c6src c6tgt ({0, 1, 2} : Finset (Fin 6)) = 2 := by
  decide

/-- **No three edge-disjoint dual paths** across the half-circle of the `6`-cycle: every unit
flow from `{s₀, s₁, s₂}` to `{s₃, s₄, s₅}` has value at most `2 < 3 = n`. -/
theorem cycle6_flow_le_two (F : Finset (Fin 6 × Bool))
    (hF : IsFlow c6src c6tgt {0, 1, 2} {3, 4, 5} F) :
    value c6src c6tgt {0, 1, 2} F ≤ 2 := by
  have h := value_le_outCut c6src c6tgt hF (subset_refl _) (by decide)
  rwa [cycle6_halfCut] at h

/-- **The distance condition does not force half-circle cuts of size `n`.** -/
theorem isometric_not_imp_halfCut :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (src tgt : E → V)
      (s : Fin 6 → V), IsometricBoundary src tgt s ∧
      outCut src tgt (({0, 1, 2} : Finset (Fin 6)).image s) < 3 :=
  ⟨Fin 6, Fin 6 × Bool, inferInstance, inferInstance, inferInstance, c6src, c6tgt, id,
    cycle6_isometric, by rw [image_id, cycle6_halfCut]; omega⟩

end MengerDiscreteFAC
