/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Basic
public import GromovFillingArea.TorusCalib

/-!
# The boundary distance functions of an isometric circle

For an isometric embedding `ι` of the circle of length `2π` into `M`, let
`anchor ι k x = (6/π) (d(x, ι(kπ/12)) - d(x, ι(kπ/12 + π)))`. These functions satisfy the
assumptions `TorusCalib.Anchors` with Lipschitz constant `12/π` (`anchors_anchor`), so the
integrated calibration bound applies to them (`lintegral_calForm_anchor_le`).
-/

@[expose] public section

namespace TorusAnchors

open TorusCalib TorusForm RiemannArea Bundle Manifold Set MeasureTheory
open scoped ENNReal NNReal

section Metric

variable {M : Type*} [MetricSpace M]

/-- The boundary point with parameter `t`. -/
noncomputable def bpt (ι : Circle2Pi → M) (t : ℝ) : M := ι (t : Circle2Pi)

/-- The normalized difference of the distances to two antipodal boundary points. -/
noncomputable def anchor (ι : Circle2Pi → M) (k : ℕ) (x : M) : ℝ :=
  6 / Real.pi *
    (dist x (bpt ι (k * (Real.pi / 12))) - dist x (bpt ι (k * (Real.pi / 12) + Real.pi)))

/-- The rim `ι` is not longer than the circle of length `2π`, and its distances in `M` are at
least a fixed fraction of those in the circle. An isometric rim is the special case `K = 1`; a
`δ`-Lipschitz filling has `K = δ⁻¹`. -/
structure RimBiLip (ι : Circle2Pi → M) : Prop where
  /-- The rim is not longer than the circle. -/
  le_dist : ∀ a b, dist (ι a) (ι b) ≤ dist a b
  /-- Shortcuts save at most a fixed factor. -/
  anti : ∃ K : ℝ≥0, ∀ a b, dist a b ≤ K * dist (ι a) (ι b)

theorem _root_.Isometry.rimBiLip {ι : Circle2Pi → M} (hι : Isometry ι) : RimBiLip ι :=
  ⟨fun a b => (hι.dist_eq a b).le, 1, fun a b => by rw [hι.dist_eq, NNReal.coe_one, one_mul]⟩

theorem RimBiLip.lipschitz {ι : Circle2Pi → M} (hι : RimBiLip ι) : LipschitzWith 1 ι :=
  LipschitzWith.of_dist_le_mul fun a b => by simpa using hι.le_dist a b

theorem RimBiLip.injective {ι : Circle2Pi → M} (hι : RimBiLip ι) : Function.Injective ι := by
  obtain ⟨K, hK⟩ := hι.anti
  intro a b hab
  have h := hK a b
  rw [hab, dist_self, mul_zero] at h
  exact dist_le_zero.1 h

theorem dist_bpt_le {ι : Circle2Pi → M} (hι : RimBiLip ι) (s t : ℝ) :
    dist (bpt ι s) (bpt ι t) ≤ |s - t| := by
  refine (hι.le_dist _ _).trans ?_
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem abs_dist_sub_le' (x p q : M) : |dist x p - dist x q| ≤ dist p q := by
  rw [dist_comm x p, dist_comm x q]
  exact abs_dist_sub_le p q x

omit [MetricSpace M] in
theorem bpt_add_two_pi (ι : Circle2Pi → M) (t : ℝ) : bpt ι (t + 2 * Real.pi) = bpt ι t := by
  rw [bpt, bpt, AddCircle.coe_add_period]

/-- **The boundary distance functions satisfy the assumptions of the calibration bound.** -/
theorem anchors_anchor {ι : Circle2Pi → M} (hι : Isometry ι) :
    Anchors (anchor ι) (Real.toNNReal (12 / Real.pi)) := by
  have hπ := Real.pi_pos
  have h6 : 0 < 6 / Real.pi := by positivity
  have h12 : |Real.pi / 12| = Real.pi / 12 := abs_of_pos (by positivity)
  have hnear : ∀ (x : M) (s t : ℝ), |dist x (bpt ι s) - dist x (bpt ι t)| ≤ |s - t| :=
    fun x s t => (abs_dist_sub_le' _ _ _).trans (dist_bpt_le hι.rimBiLip s t)
  refine ⟨fun k _ => ?_, fun k _ x => ?_, fun k _ x => ?_, fun x => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, anchor, anchor, ← mul_sub, abs_mul,
      abs_of_pos h6]
    have h1 := abs_dist_sub_le x y (bpt ι (k * (Real.pi / 12)))
    have h2 := abs_dist_sub_le x y (bpt ι (k * (Real.pi / 12) + Real.pi))
    have h3 : |dist x (bpt ι (k * (Real.pi / 12))) -
        dist x (bpt ι (k * (Real.pi / 12) + Real.pi)) -
        (dist y (bpt ι (k * (Real.pi / 12))) - dist y (bpt ι (k * (Real.pi / 12) + Real.pi)))| ≤
        2 * dist x y := by
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc _ ≤ 6 / Real.pi * (2 * dist x y) := mul_le_mul_of_nonneg_left h3 h6.le
      _ = 12 / Real.pi * dist x y := by ring
  · rw [anchor, abs_mul, abs_of_pos h6]
    have h := hnear x (k * (Real.pi / 12)) (k * (Real.pi / 12) + Real.pi)
    rw [show (k * (Real.pi / 12) - (k * (Real.pi / 12) + Real.pi) : ℝ) = -Real.pi by ring, abs_neg,
      abs_of_pos hπ] at h
    calc _ ≤ 6 / Real.pi * Real.pi := mul_le_mul_of_nonneg_left h h6.le
      _ = 6 := by field_simp
  · have h1 := hnear x (k * (Real.pi / 12)) ((k + 1 : ℕ) * (Real.pi / 12))
    have h2 := hnear x (k * (Real.pi / 12) + Real.pi) ((k + 1 : ℕ) * (Real.pi / 12) + Real.pi)
    rw [show ((k : ℝ) * (Real.pi / 12) - (k + 1 : ℕ) * (Real.pi / 12)) = -(Real.pi / 12) by
      push_cast; ring, abs_neg, h12] at h1
    rw [show ((k : ℝ) * (Real.pi / 12) + Real.pi - ((k + 1 : ℕ) * (Real.pi / 12) + Real.pi)) =
      -(Real.pi / 12) by push_cast; ring, abs_neg, h12] at h2
    rw [anchor, anchor, ← mul_sub, abs_mul, abs_of_pos h6]
    calc _ ≤ 6 / Real.pi * (Real.pi / 12 + Real.pi / 12) := by
          refine mul_le_mul_of_nonneg_left ?_ h6.le
          rw [abs_le] at h1 h2 ⊢
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      _ = 1 := by field_simp; norm_num
  · -- `u_12 = -u_0`
    have h1 := hnear x (11 * (Real.pi / 12)) Real.pi
    have h2 := hnear x (11 * (Real.pi / 12) + Real.pi) (2 * Real.pi)
    rw [show 11 * (Real.pi / 12) - Real.pi = -(Real.pi / 12) by ring, abs_neg,
      h12] at h1
    rw [show 11 * (Real.pi / 12) + Real.pi - 2 * Real.pi = -(Real.pi / 12) by ring, abs_neg,
      h12] at h2
    have h0 : bpt ι (2 * Real.pi) = bpt ι 0 := by
      have := bpt_add_two_pi ι 0
      rwa [zero_add] at this
    rw [h0] at h2
    simp only [anchor, Nat.cast_zero, zero_mul, zero_add, Nat.cast_ofNat]
    rw [← mul_add, abs_mul, abs_of_pos h6]
    calc _ ≤ 6 / Real.pi * (Real.pi / 12 + Real.pi / 12) := by
          refine mul_le_mul_of_nonneg_left ?_ h6.le
          rw [abs_le] at h1 h2 ⊢
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      _ = 1 := by field_simp; norm_num

end Metric

section Surface

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

/-- **The calibration bound for the boundary distance functions**: over a measurable piece `S`
of a chart, the calibration form has total mass at most `1048578 · 144/π²` times the area. -/
theorem lintegral_calForm_anchor_le {ι : Circle2Pi → M} (hι : Isometry ι) (x₀ : M) {S : Set Pl}
    (hS : MeasurableSet S) (hST : S ⊆ interior (extChartAt (𝓡∂ 2) x₀).target) :
    ∫⁻ x in S, ENNReal.ofReal
        |calForm (fun i z => anchor ι i ((extChartAt (𝓡∂ 2) x₀).symm z)) x| ≤
      ENNReal.ofReal (1048578 * (12 / Real.pi) ^ 2) *
        (ENNReal.ofReal (Real.pi / 4) * μH[2] ((extChartAt (𝓡∂ 2) x₀).symm '' S)) := by
  have h := lintegral_calForm_le x₀ (anchors_anchor hι) hS hST
  rwa [Real.coe_toNNReal _ (by have := Real.pi_pos; positivity)] at h

end Surface

end TorusAnchors
