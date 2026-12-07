/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CapExcessThreshold
public import GromovFillingArea.IntegralBound
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Visibility Interval Bounds and the Radial Layer-Cake Identity

* `angularCap F x` (the visibility interval `I(x)`) has Lebesgue length `≤ π`, and any two of
  its points are at circle distance `< π`; the profile `θ ↦ dist x (ι θ)` is `1`-Lipschitz
  and satisfies the antipodal triangle inequality.  (Convexity / unimodality of the profile
  is **not** a consequence of the filling axioms and is not claimed.)
* Layer-cake identity: `∫⁻ (π/2 - dist x (ι θ))⁺ dμH = ∫⁻_{t>0} μH(B(ι θ, π/2 - t)) dt`.
-/

open MeasureTheory Metric Set AddCircle

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The visibility interval `I(x)` has Lebesgue length at most `π`. -/
theorem volume_angularCap_le_pi (F : IsometricFilling M) (x : M) :
    (volume : Measure Circle2Pi) (angularCap F x) ≤ ENNReal.ofReal Real.pi := by
  rw [volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul]
  have h2 : ENNReal.ofReal (2 * Real.pi) = 2 * ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have h := haarAddCircle_angularCap_le_half F x
  calc ENNReal.ofReal (2 * Real.pi) * haarAddCircle (angularCap F x)
      ≤ ENNReal.ofReal (2 * Real.pi) * (1 / 2) := by gcongr
    _ = ENNReal.ofReal Real.pi := by
        rw [h2, mul_assoc, mul_comm, mul_assoc, ENNReal.div_mul_cancel
          (by norm_num) (by norm_num), mul_one]

/-- Any two points of the visibility interval are at circle distance `< π`. -/
theorem dist_lt_pi_of_mem_angularCap (F : IsometricFilling M) (x : M) {θ₁ θ₂ : Circle2Pi}
    (h₁ : θ₁ ∈ angularCap F x) (h₂ : θ₂ ∈ angularCap F x) : dist θ₁ θ₂ < Real.pi := by
  have a : dist x (F.ι θ₁) < Real.pi / 2 := h₁
  have b : dist x (F.ι θ₂) < Real.pi / 2 := h₂
  rw [← F.isometry_ι.dist_eq]
  linarith [dist_triangle (F.ι θ₁) x (F.ι θ₂), dist_comm (F.ι θ₁) x]

/-- **Layer-cake identity** for the boundary half-ball. -/
theorem lintegral_halfBallProfile_eq (F : IsometricFilling M)
    [SFinite (MeasureTheory.Measure.hausdorffMeasure 2 : Measure M)] (θ : Circle2Pi) :
    (∫⁻ x : M, ENNReal.ofReal (max (Real.pi / 2 - dist x (F.ι θ)) 0)
      ∂MeasureTheory.Measure.hausdorffMeasure 2) =
    ∫⁻ t in Ioi (0 : ℝ),
      MeasureTheory.Measure.hausdorffMeasure 2 (Metric.ball (F.ι θ) (Real.pi / 2 - t)) := by
  have hm : Measurable fun x : M => max (Real.pi / 2 - dist x (F.ι θ)) 0 :=
    (measurable_const.sub (measurable_id.dist measurable_const)).max measurable_const
  rw [lintegral_eq_lintegral_meas_lt
    (f := fun x : M => max (Real.pi / 2 - dist x (F.ι θ)) 0) _
    (ae_of_all _ fun _ => le_max_right _ _) hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  congr 1
  ext y
  simp only [mem_ofPred_eq, Metric.mem_ball]
  have : (0 : ℝ) < t := ht
  constructor
  · intro h
    rcases le_total (Real.pi / 2 - dist y (F.ι θ)) 0 with h0 | h0
    · rw [max_eq_right h0] at h; linarith
    · rw [max_eq_left h0] at h; linarith
  · intro h
    exact lt_max_of_lt_left (by linarith)

end

end
