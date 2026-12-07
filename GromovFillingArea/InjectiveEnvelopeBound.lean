/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Discrete tight span of equidistant anchors on `Circle2Pi`

For `n` equidistant anchors `θ_i = 2π i / n` on the circle of length `2π`, we define the
tight-span polyhedron `T_n ⊆ (Fin n → ℝ, sup)` as the set of `v` with
`v i = sup_j (dist θ_i θ_j - v j)`, i.e. the fixed points of the Isbell envelope
operator `Φ v i = sup_j (dist θ_i θ_j - v j)`.

## Proved here
* `envelope_lipschitzWith`: `Φ` is `1`-Lipschitz for the sup norm.
* `tightSpan_eq_fixedPoints`, `isClosed_tightSpan`.
* `anchorVec_mem_tightSpan` and `anchorVec_isometry`: the anchor embedding
  `i ↦ (dist θ_i θ_j)_j` lands in `T_n` and is an isometry.

## Not proved here (open)
* A `1`-Lipschitz retraction `(Fin n → ℝ) → T_n`. `Φ` itself is **not** idempotent, and
  the existence of a retraction is exactly the injectivity of `T_n`.
* Off the anchors the boundary profile `θ ↦ (dist θ θ_j)_j` is **not** in `T_n`, so a
  retraction can fix only the discrete anchor set pointwise, not the whole curve.
-/

open Metric

@[expose] public section

noncomputable section

/-- The `i`-th equidistant anchor `2π i / n` on `Circle2Pi`. -/
def anchor (n : ℕ) (i : Fin n) : Circle2Pi :=
  ((2 * Real.pi * (i : ℕ) / n : ℝ) : Circle2Pi)

/-- Pairwise circle distance between anchors. -/
def anchorDist (n : ℕ) (i j : Fin n) : ℝ := dist (anchor n i) (anchor n j)

theorem anchorDist_comm (n : ℕ) (i j : Fin n) : anchorDist n i j = anchorDist n j i :=
  dist_comm _ _

theorem anchorDist_self (n : ℕ) (i : Fin n) : anchorDist n i i = 0 := dist_self _

theorem anchorDist_triangle (n : ℕ) (i j k : Fin n) :
    anchorDist n i k ≤ anchorDist n i j + anchorDist n j k :=
  dist_triangle _ _ _

/-- The Isbell envelope operator `Φ v i = sup_j (dist θ_i θ_j - v j)`. -/
def envelope (n : ℕ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ⨆ j, (anchorDist n i j - v j)

/-- The tight-span polyhedron `T_n`. -/
def tightSpan (n : ℕ) : Set (Fin n → ℝ) :=
  {v | ∀ i, v i = ⨆ j, (anchorDist n i j - v j)}

theorem tightSpan_eq_fixedPoints (n : ℕ) : tightSpan n = {v | envelope n v = v} := by
  ext v
  simp only [tightSpan, envelope, Set.mem_ofPred_eq, funext_iff]
  exact forall_congr' fun i => eq_comm

private theorem envelope_le (n : ℕ) (v w : Fin n → ℝ) (i : Fin n) :
    envelope n v i ≤ envelope n w i + dist v w := by
  have : Nonempty (Fin n) := ⟨i⟩
  refine ciSup_le fun j => ?_
  have h1 : anchorDist n i j - w j ≤ envelope n w i :=
    le_ciSup (f := fun j => anchorDist n i j - w j) (Finite.bddAbove_range _) j
  have h2 : dist (v j) (w j) ≤ dist v w := dist_le_pi_dist v w j
  rw [Real.dist_eq] at h2
  have := (abs_le.mp h2).1
  linarith

/-- **`Φ` is `1`-Lipschitz** for the sup norm. -/
theorem envelope_lipschitzWith (n : ℕ) : LipschitzWith 1 (envelope n) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  rw [Real.dist_eq, abs_le]
  have a := envelope_le n v w i
  have b := envelope_le n w v i
  rw [dist_comm w v] at b
  constructor <;> linarith

theorem isClosed_tightSpan (n : ℕ) : IsClosed (tightSpan n) := by
  rw [tightSpan_eq_fixedPoints]
  exact isClosed_eq (envelope_lipschitzWith n).continuous continuous_id

/-- The anchor profile `i ↦ (dist θ_i θ_j)_j`. -/
def anchorVec (n : ℕ) (a : Fin n) : Fin n → ℝ := fun j => anchorDist n a j

/-- Each anchor profile lies in `T_n`. -/
theorem anchorVec_mem_tightSpan (n : ℕ) (a : Fin n) : anchorVec n a ∈ tightSpan n := by
  intro k
  have : Nonempty (Fin n) := ⟨k⟩
  apply le_antisymm
  · refine le_ciSup_of_le (Finite.bddAbove_range _) a ?_
    simp [anchorVec, anchorDist_self, anchorDist_comm n k a]
  · refine ciSup_le fun j => ?_
    have := anchorDist_triangle n k a j
    simp only [anchorVec]
    rw [anchorDist_comm n a k]
    linarith

/-- The anchor embedding into `(Fin n → ℝ, sup)` is an isometry. -/
theorem anchorVec_isometry (n : ℕ) (a b : Fin n) :
    dist (anchorVec n a) (anchorVec n b) = anchorDist n a b := by
  apply le_antisymm
  · refine (dist_pi_le_iff dist_nonneg).mpr fun k => ?_
    simp only [anchorVec, Real.dist_eq]
    have := abs_dist_sub_le (anchor n a) (anchor n b) (anchor n k)
    simpa [anchorDist] using this
  · have := dist_le_pi_dist (anchorVec n a) (anchorVec n b) b
    simpa [anchorVec, anchorDist_self, Real.dist_eq, anchorDist,
      abs_of_nonneg dist_nonneg] using this

end

end
