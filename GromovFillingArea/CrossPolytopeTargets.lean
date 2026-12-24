/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.DiamondAreaBound
public import GromovFillingArea.FinslerAreaDensities
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The values `π` and `π³/8` as filling areas

Companion of `CrossPolytopeFloor`.

* `pi_lt_bh_area`: Busemann–Hausdorff area `(π/4) μH[2]` is above `π` for every filling.
* `flat_disc_area`: a flat normed disc wide enough for the circle has area at least `π³/4 > 2π`.
-/

open MeasureTheory PlanarPolar Set Pointwise

@[expose] public section

noncomputable section

namespace CrossPolytope

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-! ### The two target values -/

/-- `π < π³/8`: the second target of the proposal lies below the universal bound. -/
theorem pi_lt_pi_cube_div_eight : Real.pi < Real.pi ^ 3 / 8 := by
  have h := Real.pi_gt_three
  nlinarith [mul_pos Real.pi_pos (by nlinarith : (0 : ℝ) < Real.pi ^ 2 - 8)]

/-- **No filling at all has Busemann–Hausdorff area `π`.** Here the area is `(π/4) μH[2]`. -/
theorem pi_lt_bh_area (F : IsometricFilling M) :
    ENNReal.ofReal Real.pi <
      ENNReal.ofReal (Real.pi / 4) * Measure.hausdorffMeasure 2 (univ : Set M) := by
  refine lt_of_lt_of_le ?_
    (mul_le_mul_right (gromov_universal_pi_sq_div_two_bound F) (ENNReal.ofReal (Real.pi / 4)))
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
  have := pi_lt_pi_cube_div_eight
  linarith [show Real.pi / 4 * (Real.pi ^ 2 / 2) = Real.pi ^ 3 / 8 by ring]

/-- A ball that contains two points at distance `π` has radius at least `π/2`. -/
theorem radius_ge {E : Type*} [SeminormedAddCommGroup E] {r : ℝ} {p q : E}
    (hp : p ∈ Metric.closedBall 0 r) (hq : q ∈ Metric.closedBall 0 r) (h : dist p q = Real.pi) :
    Real.pi / 2 ≤ r := by
  rw [Metric.mem_closedBall] at hp hq
  linarith [dist_triangle_right p q 0]

/-- **A flat disc is too expensive.** The disc of radius `r ≥ π/2` in a normed plane with unit
ball `B` has Busemann–Hausdorff area `π r² ≥ π³/4 > 2π`. -/
theorem flat_disc_area {B : Set (Fin 2 → ℝ)} (h0 : volume B ≠ 0) (h1 : volume B ≠ ⊤) {r : ℝ}
    (hr : Real.pi / 2 ≤ r) :
    2 * Real.pi < Real.pi ^ 3 / 4 ∧
      Real.pi ^ 3 / 4 ≤ FinslerArea.busemannDensity B * (volume (r • B)).toReal := by
  have hπ := Real.pi_gt_three
  have hr0 : 0 ≤ r := by linarith
  refine ⟨by linarith [pi_lt_pi_cube_div_eight], ?_⟩
  have hb : 0 < (volume B).toReal := ENNReal.toReal_pos h0 h1
  rw [Measure.addHaar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [abs_of_nonneg (by positivity), FinslerArea.busemannDensity]
  have e : Real.pi / (volume B).toReal * (r ^ 2 * (volume B).toReal) = Real.pi * r ^ 2 := by
    field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) Real.pi_pos.le]

end CrossPolytope

end

end
