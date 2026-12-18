/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.HexBoundary
public import GromovFillingArea.TiltedProjectionDual

/-!
# Boundary curves of the orbit-1 tilted projections

The orbit-1 directions are `dirs 0, dirs 1, dirs 2` (the `S₃`-orbit of `(-5, 3, 3)`). Since the
boundary of the three-anchor map runs along the hexagon `hexQ` (`threePointMap_angOf`), each
projection `projs k` of the boundary is the closed hexagon with vertices `oneV k j =
projs k (hexQ j)`, traversed affinely on every arc `[jπ/3, (j+1)π/3]`
(`projs_threePointMap_angOf`). These hexagons are not convex and self-intersect; their vertices,
in units of `π`, are recorded in `oneV_eq`.
-/

open Metric Set

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

namespace OrbitOneBoundary

open TiltedProjection HexBoundary

/-- The vertices of the projected boundary hexagon of direction `k`. -/
def oneV (k : Fin 9) (j : Fin 6) : Fin 2 → ℝ := projs k (hexQ j)

/-- **Any linear image of the boundary runs along the image hexagon.** -/
theorem clm_threePointMap_angOf (P : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ))
    (F : IsometricFilling M) (j : Fin 6) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    P (threePointMap F (F.ι (HexCover.angOf j t))) =
      (1 - t) • P (hexQ j) + t • P (hexQ (j + 1)) := by
  have h : threePointMap F (F.ι (HexCover.angOf j t)) = (1 - t) • hexQ j + t • hexQ (j + 1) := by
    funext k
    simp [threePointMap_angOf F j h0 h1 k]
  rw [h, map_add, map_smul, map_smul]

/-- The projected boundary runs along the edges `[oneV k j, oneV k (j+1)]`. -/
theorem projs_threePointMap_angOf (k : Fin 9) (F : IsometricFilling M) (j : Fin 6) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    projs k (threePointMap F (F.ι (HexCover.angOf j t))) =
      (1 - t) • oneV k j + t • oneV k (j + 1) :=
  clm_threePointMap_angOf _ F j h0 h1

/-- `projs k v = (c₂ v₀ - c₀ v₂, v₁ - (c₁/c₂) v₂)` with `c = dirs k`. -/
theorem projs_apply (k : Fin 9) (v : Fin 3 → ℝ) :
    projs k v = ![dirs k 2 * v 0 - dirs k 0 * v 2, v 1 - dirs k 1 / dirs k 2 * v 2] := by
  funext i
  fin_cases i <;>
    simp [projs, tiltP, tiltM, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Orbit-1 vertices, in units of `π` (direction `(-5, 3, 3)`). -/
def oneQ0 : Fin 6 → Fin 2 → ℝ :=
  ![![10/3, 0], ![6, -2/3], ![16/3, -2/3], ![14/3, 0], ![2, 2/3], ![8/3, 2/3]]

/-- Orbit-1 vertices, in units of `π` (direction `(3, -5, 3)`). -/
def oneQ1 : Fin 6 → Fin 2 → ℝ :=
  ![![-2, 16/9], ![-2, 2], ![0, 10/9], ![2, 8/9], ![2, 2/3], ![0, 14/9]]

/-- Orbit-1 vertices, in units of `π` (direction `(3, 3, -5)`). -/
def oneQ2 : Fin 6 → Fin 2 → ℝ :=
  ![![-2, 16/15], ![-14/3, 14/15], ![-16/3, 2/5], ![-6, 8/15], ![-10/3, 2/3], ![-8/3, 6/5]]

theorem oneV_zero (j : Fin 6) : oneV 0 j = Real.pi • oneQ0 j := by
  rw [oneV, projs_apply]
  funext i
  fin_cases j <;> fin_cases i <;> simp [hexQ, dirs, oneQ0] <;> ring

theorem oneV_one (j : Fin 6) : oneV 1 j = Real.pi • oneQ1 j := by
  rw [oneV, projs_apply]
  funext i
  fin_cases j <;> fin_cases i <;> simp [hexQ, dirs, oneQ1] <;> ring

theorem oneV_two (j : Fin 6) : oneV 2 j = Real.pi • oneQ2 j := by
  rw [oneV, projs_apply]
  funext i
  fin_cases j <;> fin_cases i <;> simp [hexQ, dirs, oneQ2] <;> ring

end OrbitOneBoundary
