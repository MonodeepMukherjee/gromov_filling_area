/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ThreePointEmbedding
public import GromovFillingArea.BoundaryProfile
public import GromovFillingArea.HexagonCovering

/-!
# The three-anchor boundary hexagon

On the arc `[jπ/3, (j+1)π/3]` the three-anchor map of the boundary is affine: it runs along the
edge `[Q j, Q (j+1)]` of the hexagon with vertices `Q j` (`threePointMap_angOf`). The vertices
alternate between the permutations of `(0, 2π/3, 2π/3)` and of `(π/3, π/3, π)`.
-/

open Metric Set

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

namespace HexBoundary

/-- The vertices of the boundary hexagon of `threePointMap`. -/
def hexQ : Fin 6 → Fin 3 → ℝ :=
  ![![(0 : ℝ) * Real.pi, (2/3 : ℝ) * Real.pi, (2/3 : ℝ) * Real.pi],
    ![(1/3 : ℝ) * Real.pi, (1/3 : ℝ) * Real.pi, (1 : ℝ) * Real.pi],
    ![(2/3 : ℝ) * Real.pi, (0 : ℝ) * Real.pi, (2/3 : ℝ) * Real.pi],
    ![(1 : ℝ) * Real.pi, (1/3 : ℝ) * Real.pi, (1/3 : ℝ) * Real.pi],
    ![(2/3 : ℝ) * Real.pi, (2/3 : ℝ) * Real.pi, (0 : ℝ) * Real.pi],
    ![(1/3 : ℝ) * Real.pi, (1 : ℝ) * Real.pi, (1/3 : ℝ) * Real.pi]]

theorem coe_add_int_mul' (x : ℝ) (m : ℤ) :
    ((x + 2 * Real.pi * m : ℝ) : Circle2Pi) = (x : Circle2Pi) := by
  rw [AddCircle.coe_add, show 2 * Real.pi * (m : ℝ) = m • (2 * Real.pi) by
    simp [zsmul_eq_mul]; ring, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- Circle distance from a representative: if `x - y + 2πm = ± v` with `0 ≤ v ≤ π`. -/
theorem dist_eq_of {x y v : ℝ} (m : ℤ)
    (hv : x - y + 2 * Real.pi * m = v ∨ x - y + 2 * Real.pi * m = -v)
    (h0 : 0 ≤ v) (h1 : v ≤ Real.pi) : dist (x : Circle2Pi) (y : Circle2Pi) = v := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← coe_add_int_mul' (x - y) m]
  have habs : |v| ≤ Real.pi := by rw [abs_of_nonneg h0]; exact h1
  rcases hv with hv | hv
  · rw [hv, circle2Pi_norm_coe_of_abs_le v habs, abs_of_nonneg h0]
  · rw [hv, circle2Pi_norm_coe_of_abs_le (-v) (by rwa [abs_neg]), abs_neg, abs_of_nonneg h0]

theorem dist_0_0 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((0 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi) ((0 : ℝ) : Circle2Pi) =
      (1 - t) * ((0 : ℝ) * Real.pi) + t * ((1/3 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (0) (Or.inl (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_0_1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((0 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi)
      ((2 * Real.pi / 3 : ℝ) : Circle2Pi) =
      (1 - t) * ((2/3 : ℝ) * Real.pi) + t * ((1/3 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (0) (Or.inr (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_0_2 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((0 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi)
      ((4 * Real.pi / 3 : ℝ) : Circle2Pi) =
      (1 - t) * ((2/3 : ℝ) * Real.pi) + t * ((1 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (1) (Or.inl (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_1_0 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((1 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi) ((0 : ℝ) : Circle2Pi) =
      (1 - t) * ((1/3 : ℝ) * Real.pi) + t * ((2/3 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (0) (Or.inl (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_1_1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((1 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi)
      ((2 * Real.pi / 3 : ℝ) : Circle2Pi) =
      (1 - t) * ((1/3 : ℝ) * Real.pi) + t * ((0 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (0) (Or.inr (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_1_2 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((1 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi)
      ((4 * Real.pi / 3 : ℝ) : Circle2Pi) =
      (1 - t) * ((1 : ℝ) * Real.pi) + t * ((2/3 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (0) (Or.inr (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_2_0 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((2 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi) ((0 : ℝ) : Circle2Pi) =
      (1 - t) * ((2/3 : ℝ) * Real.pi) + t * ((1 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (0) (Or.inl (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_2_1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((2 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi)
      ((2 * Real.pi / 3 : ℝ) : Circle2Pi) =
      (1 - t) * ((0 : ℝ) * Real.pi) + t * ((1/3 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (0) (Or.inl (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_2_2 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((2 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi)
      ((4 * Real.pi / 3 : ℝ) : Circle2Pi) =
      (1 - t) * ((2/3 : ℝ) * Real.pi) + t * ((1/3 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (0) (Or.inr (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_3_0 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((3 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi) ((0 : ℝ) : Circle2Pi) =
      (1 - t) * ((1 : ℝ) * Real.pi) + t * ((2/3 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (-1) (Or.inr (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_3_1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((3 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi)
      ((2 * Real.pi / 3 : ℝ) : Circle2Pi) =
      (1 - t) * ((1/3 : ℝ) * Real.pi) + t * ((2/3 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (0) (Or.inl (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_3_2 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((3 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi)
      ((4 * Real.pi / 3 : ℝ) : Circle2Pi) =
      (1 - t) * ((1/3 : ℝ) * Real.pi) + t * ((0 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (0) (Or.inr (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_4_0 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((4 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi) ((0 : ℝ) : Circle2Pi) =
      (1 - t) * ((2/3 : ℝ) * Real.pi) + t * ((1/3 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (-1) (Or.inr (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_4_1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((4 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi)
      ((2 * Real.pi / 3 : ℝ) : Circle2Pi) =
      (1 - t) * ((2/3 : ℝ) * Real.pi) + t * ((1 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (0) (Or.inl (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_4_2 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((4 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi)
      ((4 * Real.pi / 3 : ℝ) : Circle2Pi) =
      (1 - t) * ((0 : ℝ) * Real.pi) + t * ((1/3 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (0) (Or.inl (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_5_0 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((5 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi) ((0 : ℝ) : Circle2Pi) =
      (1 - t) * ((1/3 : ℝ) * Real.pi) + t * ((0 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (-1) (Or.inr (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_5_1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((5 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi)
      ((2 * Real.pi / 3 : ℝ) : Circle2Pi) =
      (1 - t) * ((1 : ℝ) * Real.pi) + t * ((2/3 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (-1) (Or.inr (by push_cast; ring)) (by nlinarith) (by nlinarith)

theorem dist_5_2 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (((((5 : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ) : Circle2Pi)
      ((4 * Real.pi / 3 : ℝ) : Circle2Pi) =
      (1 - t) * ((1/3 : ℝ) * Real.pi) + t * ((2/3 : ℝ) * Real.pi) := by
  have hp := Real.pi_pos
  exact dist_eq_of (0) (Or.inl (by push_cast; ring)) (by nlinarith) (by nlinarith)

/-- **The boundary runs along the hexagon edges.** -/
theorem threePointMap_angOf (F : IsometricFilling M) (j : Fin 6) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (k : Fin 3) :
    threePointMap F (F.ι (HexCover.angOf j t)) k = (1 - t) * hexQ j k + t * hexQ (j + 1) k := by
  rw [threePointMap_boundary_apply, HexCover.angOf]
  fin_cases j <;> fin_cases k
  · simpa [hexQ] using dist_0_0 h0 h1
  · simpa [hexQ] using dist_0_1 h0 h1
  · simpa [hexQ] using dist_0_2 h0 h1
  · simpa [hexQ] using dist_1_0 h0 h1
  · simpa [hexQ] using dist_1_1 h0 h1
  · simpa [hexQ] using dist_1_2 h0 h1
  · simpa [hexQ] using dist_2_0 h0 h1
  · simpa [hexQ] using dist_2_1 h0 h1
  · simpa [hexQ] using dist_2_2 h0 h1
  · simpa [hexQ] using dist_3_0 h0 h1
  · simpa [hexQ] using dist_3_1 h0 h1
  · simpa [hexQ] using dist_3_2 h0 h1
  · simpa [hexQ] using dist_4_0 h0 h1
  · simpa [hexQ] using dist_4_1 h0 h1
  · simpa [hexQ] using dist_4_2 h0 h1
  · simpa [hexQ] using dist_5_0 h0 h1
  · simpa [hexQ] using dist_5_1 h0 h1
  · simpa [hexQ] using dist_5_2 h0 h1

end HexBoundary
