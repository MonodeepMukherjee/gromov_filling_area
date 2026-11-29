/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CapExcessThreshold

/-!
# Handle-Excess Area Decomposition

Split a filling `M` into a boundary collar `U` and a disjoint handle core `H` with
`U ∪ H = univ` and `H` measurable.

* `hausdorffMeasure_handle_decomposition`: `μH[2] univ = μH[2] U + μH[2] H`.
* `gromov_eight_add_handle_excess`: if the collar already carries `8 ≤ μH[2] U` and the
  core carries `ofReal c ≤ μH[2] H`, then `8 + ofReal c ≤ μH[2] univ`.
* `gromov_eight_lt_of_handle_excess`: for `0 < c` this is strictly above `8`.
* `collar_add_core_eq_two_mul_boundaryBall_add_deficit`: the split combined with the
  cap-deficit identity of `CapDeficitIdentity`.
* `mean_ball_add_deficit_ge_of_handle_excess`: in the `ℝ`-valued conservation law of
  `CapExcessThreshold`, a collar of area `≥ 8` and a core of area `≥ c` force
  `4 + c / 2 ≤ mean boundary ball + total cap deficit`.

**Scope.** These are measure-theoretic bookkeeping results. The collar hypothesis
`8 ≤ μH[2] U` is itself Gromov's bound restricted to the collar and is not proved here.
-/

open MeasureTheory Metric Set AddCircle

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] in
/-- **Theorem 1 (Collar/handle split of the area):** for a disjoint cover `U ∪ H = univ`
with `H` measurable, `μH[2] univ = μH[2] U + μH[2] H`. -/
theorem hausdorffMeasure_handle_decomposition {U H : Set M} (hH : MeasurableSet H)
    (hdisj : Disjoint U H) (hcover : U ∪ H = univ) :
    MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) =
      MeasureTheory.Measure.hausdorffMeasure 2 U +
        MeasureTheory.Measure.hausdorffMeasure 2 H := by
  rw [← hcover, measure_union hdisj hH]

omit [CompactSpace M] in
/-- **Theorem 2 (Handle excess on top of a hemisphere collar):** if `8 ≤ μH[2] U` and
`ofReal c ≤ μH[2] H` for a measurable disjoint split `U ∪ H = univ`, then
`8 + ofReal c ≤ μH[2] univ`. -/
theorem gromov_eight_add_handle_excess {U H : Set M} (hH : MeasurableSet H)
    (hdisj : Disjoint U H) (hcover : U ∪ H = univ) {c : ℝ}
    (hU : (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 U)
    (hHc : ENNReal.ofReal c ≤ MeasureTheory.Measure.hausdorffMeasure 2 H) :
    (8 : ENNReal) + ENNReal.ofReal c ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  rw [hausdorffMeasure_handle_decomposition hH hdisj hcover]
  exact add_le_add hU hHc

omit [CompactSpace M] in
/-- **Corollary (Strict improvement):** with `0 < c`, the same hypotheses give
`8 < μH[2] univ`. -/
theorem gromov_eight_lt_of_handle_excess {U H : Set M} (hH : MeasurableSet H)
    (hdisj : Disjoint U H) (hcover : U ∪ H = univ) {c : ℝ} (hc : 0 < c)
    (hU : (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 U)
    (hHc : ENNReal.ofReal c ≤ MeasureTheory.Measure.hausdorffMeasure 2 H) :
    (8 : ENNReal) < MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  have h := gromov_eight_add_handle_excess hH hdisj hcover hU hHc
  have hpos : (0 : ENNReal) < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
  exact lt_of_lt_of_le (ENNReal.lt_add_right (by norm_num) hpos.ne') h

/-- **Lemma (Split combined with the cap-deficit identity):** the collar and core areas add
up to `2 · (boundary half-ball lintegral) + 2 · (cap-deficit lintegral)`. -/
theorem collar_add_core_eq_two_mul_boundaryBall_add_deficit (F : IsometricFilling M)
    [SFinite (MeasureTheory.Measure.hausdorffMeasure 2 : Measure M)]
    {U H : Set M} (hH : MeasurableSet H) (hdisj : Disjoint U H) (hcover : U ∪ H = univ) :
    MeasureTheory.Measure.hausdorffMeasure 2 U +
        MeasureTheory.Measure.hausdorffMeasure 2 H =
      2 * (∫⁻ θ : Circle2Pi,
        MeasureTheory.Measure.hausdorffMeasure 2 (Metric.ball (F.ι θ) (Real.pi / 2))
        ∂haarAddCircle) +
      2 * (∫⁻ x : M, ((1 / 2 : ENNReal) - haarAddCircle (angularCap F x))
        ∂MeasureTheory.Measure.hausdorffMeasure 2) := by
  rw [← hausdorffMeasure_handle_decomposition hH hdisj hcover]
  exact hausdorffMeasure_eq_two_mul_boundaryBall_add_deficit F

/-- **Theorem 3 (Handle excess in the conservation law):** for a finite-area filling with
a measurable split `U ∪ H = univ`, `8 ≤ μH[2] U` and `ofReal c ≤ μH[2] H` with `0 ≤ c`
force `4 + c / 2 ≤ (∫ θ, boundaryBallMeasureReal F θ) + totalCapDeficit F`. -/
theorem mean_ball_add_deficit_ge_of_handle_excess (F : IsometricFilling M)
    [SFinite (MeasureTheory.Measure.hausdorffMeasure 2 : Measure M)]
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤)
    {U H : Set M} (hH : MeasurableSet H) (hdisj : Disjoint U H) (hcover : U ∪ H = univ)
    {c : ℝ} (hc : 0 ≤ c)
    (hU : (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 U)
    (hHc : ENNReal.ofReal c ≤ MeasureTheory.Measure.hausdorffMeasure 2 H) :
    4 + c / 2 ≤ (∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂haarAddCircle) +
      totalCapDeficit F := by
  have h := gromov_eight_add_handle_excess hH hdisj hcover hU hHc
  rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_add (by norm_num) hc,
    ENNReal.ofReal_le_iff_le_toReal h_fin,
    hausdorffMeasure_toReal_eq_two_mul_add_deficit F h_fin] at h
  linarith

end

end
