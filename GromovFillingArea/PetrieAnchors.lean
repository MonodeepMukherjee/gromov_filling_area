/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PetrieCalib
public import GromovFillingArea.TorusAnchors

/-!
# Nineteen boundary distance functions

For an isometric embedding `ι` of the circle of length `2π` into `M`, let
`anchor ι k x = 19/(2π) · (d(x, ι(kπ/19)) - d(x, ι(kπ/19 + π)))`. These functions satisfy the
assumptions `PetrieCalib.Anchors` with Lipschitz constant `19/π` (`anchors_anchor`).
-/

@[expose] public section

namespace PetrieAnchors

open PetrieCalib TorusAnchors Set
open scoped NNReal

variable {M : Type*} [MetricSpace M]

/-- The normalized difference of the distances to two antipodal boundary points. -/
noncomputable def anchor (ι : Circle2Pi → M) (k : ℕ) (x : M) : ℝ :=
  19 / 2 / Real.pi *
    (dist x (bpt ι (k * (Real.pi / 19))) - dist x (bpt ι (k * (Real.pi / 19) + Real.pi)))

/-- **The boundary distance functions satisfy the assumptions of the calibration bound.** -/
theorem anchors_anchor {ι : Circle2Pi → M} (hι : Isometry ι) :
    PetrieCalib.Anchors (anchor ι) (Real.toNNReal (19 / Real.pi)) := by
  have hπ := Real.pi_pos
  have h6 : 0 < 19 / 2 / Real.pi := by positivity
  have h19 : |Real.pi / 19| = Real.pi / 19 := abs_of_pos (by positivity)
  have hnear : ∀ (x : M) (s t : ℝ), |dist x (bpt ι s) - dist x (bpt ι t)| ≤ |s - t| :=
    fun x s t => (abs_dist_sub_le' _ _ _).trans (dist_bpt_le hι.rimBiLip s t)
  refine ⟨fun k _ => ?_, fun k _ x => ?_, fun k _ x => ?_, fun x => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, anchor, anchor, ← mul_sub, abs_mul,
      abs_of_pos h6]
    have h1 := abs_dist_sub_le x y (bpt ι (k * (Real.pi / 19)))
    have h2 := abs_dist_sub_le x y (bpt ι (k * (Real.pi / 19) + Real.pi))
    have h3 : |dist x (bpt ι (k * (Real.pi / 19))) -
        dist x (bpt ι (k * (Real.pi / 19) + Real.pi)) -
        (dist y (bpt ι (k * (Real.pi / 19))) - dist y (bpt ι (k * (Real.pi / 19) + Real.pi)))| ≤
        2 * dist x y := by
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc _ ≤ 19 / 2 / Real.pi * (2 * dist x y) := mul_le_mul_of_nonneg_left h3 h6.le
      _ = 19 / Real.pi * dist x y := by ring
  · rw [anchor, abs_mul, abs_of_pos h6]
    have h := hnear x (k * (Real.pi / 19)) (k * (Real.pi / 19) + Real.pi)
    rw [show (k * (Real.pi / 19) - (k * (Real.pi / 19) + Real.pi) : ℝ) = -Real.pi by ring, abs_neg,
      abs_of_pos hπ] at h
    calc _ ≤ 19 / 2 / Real.pi * Real.pi := mul_le_mul_of_nonneg_left h h6.le
      _ ≤ 10 := by
          rw [div_mul_cancel₀ _ hπ.ne']
          norm_num
  · have h1 := hnear x (k * (Real.pi / 19)) ((k + 1 : ℕ) * (Real.pi / 19))
    have h2 := hnear x (k * (Real.pi / 19) + Real.pi) ((k + 1 : ℕ) * (Real.pi / 19) + Real.pi)
    rw [show ((k : ℝ) * (Real.pi / 19) - (k + 1 : ℕ) * (Real.pi / 19)) = -(Real.pi / 19) by
      push_cast; ring, abs_neg, h19] at h1
    rw [show ((k : ℝ) * (Real.pi / 19) + Real.pi - ((k + 1 : ℕ) * (Real.pi / 19) + Real.pi)) =
      -(Real.pi / 19) by push_cast; ring, abs_neg, h19] at h2
    rw [anchor, anchor, ← mul_sub, abs_mul, abs_of_pos h6]
    calc _ ≤ 19 / 2 / Real.pi * (Real.pi / 19 + Real.pi / 19) := by
          refine mul_le_mul_of_nonneg_left ?_ h6.le
          rw [abs_le] at h1 h2 ⊢
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      _ = 1 := by field_simp; norm_num
  · -- `u_19 = -u_0`
    have h1 := hnear x (18 * (Real.pi / 19)) Real.pi
    have h2 := hnear x (18 * (Real.pi / 19) + Real.pi) (2 * Real.pi)
    rw [show 18 * (Real.pi / 19) - Real.pi = -(Real.pi / 19) by ring, abs_neg,
      h19] at h1
    rw [show 18 * (Real.pi / 19) + Real.pi - 2 * Real.pi = -(Real.pi / 19) by ring, abs_neg,
      h19] at h2
    have h0 : bpt ι (2 * Real.pi) = bpt ι 0 := by
      have := bpt_add_two_pi ι 0
      rwa [zero_add] at this
    rw [h0] at h2
    simp only [anchor, Nat.cast_zero, zero_mul, zero_add, Nat.cast_ofNat]
    rw [← mul_add, abs_mul, abs_of_pos h6]
    calc _ ≤ 19 / 2 / Real.pi * (Real.pi / 19 + Real.pi / 19) := by
          refine mul_le_mul_of_nonneg_left ?_ h6.le
          rw [abs_le] at h1 h2 ⊢
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      _ = 1 := by field_simp; norm_num

end PetrieAnchors
