/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierCoverageTopology
public import GromovFillingArea.FourierCurveWindingBound

/-!
# Coverage (M4) with the winding bound required only off the curve

* `volume_range_curve`: the trigonometric curve has planar measure zero. It is the image of
  `p ↦ curve (p 0)`, whose Jacobian `jac2` vanishes, so `volume_le_lintegral_abs_jac2` applies.
* `curveArea_le_integral_abs_jac2_of_off`: `coverage` needs `|w| ≤ 1` only off the curve.
* `curveArea_le_integral_abs_jac2_of_gap`: for `gap > 0` that bound is automatic
  (`abs_windNumber_curve_le`), leaving only image containment of `{w ≠ 0}`.
-/

@[expose] public section

open MeasureTheory Set

namespace GromovFillingArea.FourierCoverage

open FourierJordan

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The trigonometric curve has measure zero in the plane. -/
theorem volume_range_curve (a : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) :
    volume (range (curve a m N)) = 0 := by
  set P : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  set G' : E2 → E2 →L[ℝ] ℂ := fun p =>
    ((1 : ℝ →L[ℝ] ℝ).smulRight (dcurve a m N (p 0))).comp P
  have hG : ∀ p ∈ (univ : Set E2), HasFDerivWithinAt (fun p : E2 => curve a m N (p 0))
      (G' p) univ p := fun p _ => by
    have h1 : HasFDerivAt (curve a m N)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (dcurve a m N (P p))) (P p) :=
      (hasDerivAt_curve a m N (P p)).hasFDerivAt
    exact (h1.comp p P.hasFDerivAt).hasFDerivWithinAt
  have hsub : range (curve a m N) ⊆ (fun p : E2 => curve a m N (p 0)) '' univ := by
    rintro _ ⟨s, rfl⟩
    exact ⟨EuclideanSpace.single 0 s, trivial, by simp⟩
  have h := volume_le_lintegral_abs_jac2 MeasurableSet.univ hG hsub
  have hj : ∀ p, jac2 (G' p) = 0 := fun p => by simp [G', P, jac2]
  simp only [hj, abs_zero, ENNReal.ofReal_zero, lintegral_zero] at h
  exact nonpos_iff_eq_zero.1 h

/-- A.e. form: if `|w| ≤ 1` almost everywhere then `∫ |w| ≤ volume {w ≠ 0}`. -/
theorem ofReal_integral_abs_le_volume_ne_zero_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w : α → ℝ} (hw : ∀ᵐ y ∂μ, |w y| ≤ 1) :
    ENNReal.ofReal (∫ y, |w y| ∂μ) ≤ μ {y | w y ≠ 0} := by
  by_cases hi : Integrable (fun y => |w y|) μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => abs_nonneg _)]
    calc ∫⁻ y, ENNReal.ofReal |w y| ∂μ ≤ ∫⁻ y, {y | w y ≠ 0}.indicator 1 y ∂μ := by
          refine lintegral_mono_ae (hw.mono fun y hy => ?_)
          by_cases h0 : w y = 0
          · simp [h0]
          · simpa [Set.indicator_of_mem (show y ∈ {y | w y ≠ 0} from h0)] using hy
      _ ≤ μ {y | w y ≠ 0} := lintegral_indicator_one_le _
  · simp [integral_undef hi]

/-- **Coverage, winding bound only off the curve.** -/
theorem curveArea_le_integral_abs_jac2_of_off (a : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ)
    {G : E2 → ℂ} {G' : E2 → E2 →L[ℝ] ℂ} {D : Set E2} (hD : MeasurableSet D)
    (hG : ∀ x ∈ D, HasFDerivWithinAt G (G' x) D x)
    (hint : IntegrableOn (fun x => |jac2 (G' x)|) D)
    (hw : ∀ y ∉ range (curve a m N), |windNumber (curve a m N) (dcurve a m N) y| ≤ 1)
    (hcover : {y | windNumber (curve a m N) (dcurve a m N) y ≠ 0} ⊆ G '' D) :
    curveArea a m N ≤ ∫ x in D, |jac2 (G' x)| := by
  have hae : ∀ᵐ y ∂(volume : Measure ℂ),
      |windNumber (curve a m N) (dcurve a m N) y| ≤ 1 := by
    refine (measure_eq_zero_iff_ae_notMem.1 (volume_range_curve a m N)).mono fun y hy => ?_
    exact hw y hy
  have h1 := ofReal_integral_abs_le_volume_ne_zero_ae hae
  have h2 := volume_le_lintegral_abs_jac2 hD hG hcover
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => abs_nonneg _)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => abs_nonneg _)).1
    (h1.trans h2)

/-- **Coverage for dominated curves.** With `gap > 0`, only image containment remains. -/
theorem curveArea_le_integral_abs_jac2_of_gap {a : ℕ → ℂ} {m : ℕ → ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hm0 : m 0 = 1) (hgap : 0 < gap a m N)
    {G : E2 → ℂ} {G' : E2 → E2 →L[ℝ] ℂ} {D : Set E2} (hD : MeasurableSet D)
    (hG : ∀ x ∈ D, HasFDerivWithinAt G (G' x) D x)
    (hint : IntegrableOn (fun x => |jac2 (G' x)|) D)
    (hcover : {y | windNumber (curve a m N) (dcurve a m N) y ≠ 0} ⊆ G '' D) :
    curveArea a m N ≤ ∫ x in D, |jac2 (G' x)| :=
  curveArea_le_integral_abs_jac2_of_off a m N hD hG hint
    (fun _ hy => abs_windNumber_curve_le hN hm0 hgap fun s hs => hy ⟨s, hs⟩) hcover

end GromovFillingArea.FourierCoverage
