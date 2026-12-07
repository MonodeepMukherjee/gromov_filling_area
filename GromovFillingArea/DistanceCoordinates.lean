/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Basic

/-!
# Antipodal distance coordinates of a filling

For an isometric filling `F` of the circle of length `2π` and an anchor `a : ℝ`, put
`distCoord F a x = (d(x, ι(a + π)) - d(x, ι a)) / 2`. This is the coordinate used by the
Tang / Elliott coarea certificates (hexagon:2611.00218, hexagon:2611.01488).

Proved here: each coordinate is `1`-Lipschitz, `distCoord F (a + π) = - distCoord F a`, and
adjacent anchors differ by at most the circle distance of the anchors.
-/

open MeasureTheory Metric

@[expose] public section

noncomputable section

namespace IsometricFilling

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The anchor point `ι (a)` for a real parameter `a`. -/
def anchor (F : IsometricFilling M) (a : ℝ) : M := F.ι (a : Circle2Pi)

/-- Half the difference of distances to the antipodal anchors `a + π` and `a`. -/
def distCoord (F : IsometricFilling M) (a : ℝ) (x : M) : ℝ :=
  (dist x (F.anchor (a + Real.pi)) - dist x (F.anchor a)) / 2

lemma dist_anchor (F : IsometricFilling M) (a b : ℝ) :
    dist (F.anchor a) (F.anchor b) = dist (a : Circle2Pi) (b : Circle2Pi) :=
  F.isometry_ι.dist_eq _ _

/-- Each distance coordinate is `1`-Lipschitz. -/
lemma abs_distCoord_sub_le (F : IsometricFilling M) (a : ℝ) (x y : M) :
    |F.distCoord a x - F.distCoord a y| ≤ dist x y := by
  unfold distCoord
  have h1 := abs_dist_sub_le x y (F.anchor (a + Real.pi))
  have h2 := abs_dist_sub_le x y (F.anchor a)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma lipschitzWith_distCoord (F : IsometricFilling M) (a : ℝ) :
    LipschitzWith 1 (F.distCoord a) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa [Real.dist_eq] using F.abs_distCoord_sub_le a x y

/-- Changing the anchor by `π` flips the sign of the coordinate. -/
lemma distCoord_add_pi (F : IsometricFilling M) (a : ℝ) (x : M) :
    F.distCoord (a + Real.pi) x = - F.distCoord a x := by
  have h : F.anchor (a + Real.pi + Real.pi) = F.anchor a := by
    unfold anchor
    congr 1
    have : (a + Real.pi + Real.pi : ℝ) = a + 2 * Real.pi := by ring
    rw [this]
    simp
  unfold distCoord
  rw [h]
  ring

/-- Moving the anchor changes the coordinate by at most the circle distance of the anchors. -/
lemma abs_distCoord_anchor_sub_le (F : IsometricFilling M) (a b : ℝ) (x : M) :
    |F.distCoord a x - F.distCoord b x| ≤
      (dist (a : Circle2Pi) (b : Circle2Pi)
        + dist ((a + Real.pi : ℝ) : Circle2Pi) ((b + Real.pi : ℝ) : Circle2Pi)) / 2 := by
  unfold distCoord
  have h1 := abs_dist_sub_le (F.anchor (a + Real.pi)) (F.anchor (b + Real.pi)) x
  have h2 := abs_dist_sub_le (F.anchor a) (F.anchor b) x
  rw [dist_anchor] at h1 h2
  rw [dist_comm x (F.anchor (a + Real.pi)), dist_comm x (F.anchor (b + Real.pi)),
    dist_comm x (F.anchor a), dist_comm x (F.anchor b)]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end IsometricFilling

end

end
