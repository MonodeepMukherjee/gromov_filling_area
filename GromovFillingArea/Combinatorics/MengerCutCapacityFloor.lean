/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Menger cut capacity, Cauchy–Schwarz packing and Euler counts for triangulations

Support for Attack #15 (`run_2hr_combinatorial_menger_attack.py`).

* `card_le_of_disjoint_paths_meet_cut`: the easy (weak duality) half of Menger's theorem.
  If `k` pairwise edge-disjoint paths each use an edge of a cut `C`, then `k ≤ |C|`.
* `sq_length_le_card_mul_area`: Cauchy–Schwarz, `(∑ ℓₑ)² ≤ m ∑ ℓₑ²` over `m` edges.
* `packing_area_floor`: `k` paths, each of length at least `π`, packed in `m` edges with
  total squared length `A` force `(kπ)² ≤ m A`.
* `euler_edges_eq`, `euler_faces_eq`: in a closed triangulated surface of genus `g`
  (`3F = 2E`, `V - E + F = 2 - 2g`) one has `E = 3V - 6 + 6g` and `F = 2V - 4 + 4g`.

The full Menger max-flow/min-cut theorem and any filling-area conclusion are not proved here.
-/

@[expose] public section

namespace GromovFillingArea.Combinatorics

open Finset

/-- Weak Menger duality: pairwise edge-disjoint paths that each meet a cut number at most
the size of the cut. -/
theorem card_le_of_disjoint_paths_meet_cut {E ι : Type*} [DecidableEq E]
    (s : Finset ι) (P : ι → Finset E) (C : Finset E)
    (hdisj : (s : Set ι).PairwiseDisjoint P) (hmeet : ∀ i ∈ s, (P i ∩ C).Nonempty) :
    s.card ≤ C.card := by
  have hd : (s : Set ι).PairwiseDisjoint (fun i => P i ∩ C) :=
    hdisj.mono fun i => inter_subset_left
  calc s.card = ∑ _i ∈ s, 1 := by simp
    _ ≤ ∑ i ∈ s, (P i ∩ C).card := sum_le_sum fun i hi => (hmeet i hi).card_pos
    _ = (s.biUnion fun i => P i ∩ C).card := (card_biUnion hd).symm
    _ ≤ C.card := card_le_card (biUnion_subset.2 fun i _ => inter_subset_right)

/-- Cauchy–Schwarz packing: total length squared is at most edge count times area. -/
theorem sq_length_le_card_mul_area {E : Type*} (m : Finset E) (ℓ : E → ℝ) :
    (∑ e ∈ m, ℓ e) ^ 2 ≤ m.card * ∑ e ∈ m, ℓ e ^ 2 :=
  sq_sum_le_card_mul_sum_sq

/-- `k` paths of length at least `π`, edge-disjoint inside `m`, give `(kπ)² ≤ |m| A`. -/
theorem packing_area_floor {E ι : Type*} (s : Finset ι)
    (P : ι → Finset E) (m : Finset E) (ℓ : E → ℝ) (hℓ : ∀ e, 0 ≤ ℓ e)
    (hdisj : (s : Set ι).PairwiseDisjoint P) (hsub : ∀ i ∈ s, P i ⊆ m)
    (hlen : ∀ i ∈ s, Real.pi ≤ ∑ e ∈ P i, ℓ e) :
    (s.card * Real.pi) ^ 2 ≤ m.card * ∑ e ∈ m, ℓ e ^ 2 := by
  classical
  have h1 : (s.card : ℝ) * Real.pi ≤ ∑ e ∈ m, ℓ e := by
    calc (s.card : ℝ) * Real.pi = ∑ _i ∈ s, Real.pi := by simp
      _ ≤ ∑ i ∈ s, ∑ e ∈ P i, ℓ e := sum_le_sum hlen
      _ = ∑ e ∈ s.biUnion P, ℓ e := (sum_biUnion hdisj).symm
      _ ≤ ∑ e ∈ m, ℓ e :=
        sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 hsub) fun e _ _ => hℓ e
  have h0 : 0 ≤ (s.card : ℝ) * Real.pi := by positivity
  calc (s.card * Real.pi) ^ 2 ≤ (∑ e ∈ m, ℓ e) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := sq_length_le_card_mul_area m ℓ

/-- Edge count of a closed triangulated surface of genus `g`. -/
theorem euler_edges_eq (V E F g : ℤ) (htri : 3 * F = 2 * E)
    (heul : V - E + F = 2 - 2 * g) : E = 3 * V - 6 + 6 * g := by
  omega

/-- Face count of a closed triangulated surface of genus `g`. -/
theorem euler_faces_eq (V E F g : ℤ) (htri : 3 * F = 2 * E)
    (heul : V - E + F = 2 - 2 * g) : F = 2 * V - 4 + 4 * g := by
  omega

end GromovFillingArea.Combinatorics
