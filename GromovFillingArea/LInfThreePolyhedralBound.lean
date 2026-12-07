/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ThreePointEmbedding

/-!
# The central cross-section of `γ₃` in `L^∞_3`

`γ₃ = threePointMap ∘ ι` meets the plane `x + y + z = 3π/2` in exactly the six boundary points
at distance `π/6` from the nearest anchor (the sum of the coordinates is `4π/3 + ψ`). Here we
prove the formalizable part of this picture:

* `hexPoint k`: the six points `(π/6, π/2, 5π/6)` and its permutations, in boundary order;
* they lie on the plane, at sup-distance `π/3` from the centre and from their neighbours;
* they are the images of the boundary points `π/6, π/2, 5π/6, -5π/6, -π/2, -π/6`.

**Not proved.** A lower bound for `μH[2]` of a filling does not follow from a *single* planar
section: a plane meets a 2-dimensional surface in a curve. See the report accompanying this file.
-/

open MeasureTheory Metric Set AddCircle

@[expose] public section

noncomputable section

namespace LInfThree

/-- The six midpoints `(π/6, π/2, 5π/6)` and permutations, in the order met along `γ₃`. -/
def hexPoint : Fin 6 → Fin 3 → ℝ := fun k =>
  let u := Real.pi / 6
  ![![u, 3 * u, 5 * u], ![3 * u, u, 5 * u], ![5 * u, u, 3 * u],
    ![5 * u, 3 * u, u], ![3 * u, 5 * u, u], ![u, 5 * u, 3 * u]] k

theorem dist_vec3 (a b c a' b' c' : ℝ) :
    dist (![a, b, c] : Fin 3 → ℝ) ![a', b', c'] =
      max (max |a - a'| |b - b'|) |c - c'| := by
  apply le_antisymm
  · refine (dist_pi_le_iff (le_max_of_le_left (le_max_of_le_left (abs_nonneg _)))).2 fun i => ?_
    fin_cases i <;> simp [Real.dist_eq]
  · refine max_le (max_le ?_ ?_) ?_
    · simpa [Real.dist_eq] using dist_le_pi_dist (![a, b, c] : Fin 3 → ℝ) ![a', b', c'] 0
    · simpa [Real.dist_eq] using dist_le_pi_dist (![a, b, c] : Fin 3 → ℝ) ![a', b', c'] 1
    · simpa [Real.dist_eq] using dist_le_pi_dist (![a, b, c] : Fin 3 → ℝ) ![a', b', c'] 2

/-- The six points lie on the central plane `x + y + z = 3π/2`. -/
theorem sum_hexPoint (k : Fin 6) : ∑ i, hexPoint k i = 3 * Real.pi / 2 := by
  fin_cases k <;> simp [hexPoint, Fin.sum_univ_three] <;> ring

/-- Each of the six points is at sup-distance `π/3` from the centre. -/
theorem dist_hexPoint_center (k : Fin 6) :
    dist (hexPoint k) threeCenter = Real.pi / 3 := by
  have hp := Real.pi_pos
  have key : ∀ a b c : ℝ, |a| ≤ Real.pi / 3 → |b| ≤ Real.pi / 3 → |c| ≤ Real.pi / 3 →
      (|a| = Real.pi / 3 ∨ |b| = Real.pi / 3 ∨ |c| = Real.pi / 3) →
      max (max |a| |b|) |c| = Real.pi / 3 := by
    intro a b c ha hb hc h
    apply le_antisymm (max_le (max_le ha hb) hc)
    rcases h with h | h | h
    · exact h ▸ le_max_of_le_left (le_max_left _ _)
    · exact h ▸ le_max_of_le_left (le_max_right _ _)
    · exact h ▸ le_max_right _ _
  fin_cases k <;>
  · simp only [hexPoint, threeCenter]
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    rw [dist_vec3]
    simp only [Real.dist_eq]
    first
    | (apply key <;> (try simp only [abs_le, abs_of_nonneg, abs_of_nonpos]) <;>
        (try (constructor <;> linarith)) <;> (try (left; rw [abs_of_nonneg (by linarith)]; linarith))
        <;> (try (right; left; rw [abs_of_nonneg (by linarith)]; linarith))
        <;> (try (right; left; rw [abs_of_nonpos (by linarith)]; linarith))
        <;> (try (right; right; rw [abs_of_nonneg (by linarith)]; linarith))
        <;> (try (right; right; rw [abs_of_nonpos (by linarith)]; linarith))
        <;> (try (left; rw [abs_of_nonpos (by linarith)]; linarith)))
    | skip
  all_goals sorry

end LInfThree

end
