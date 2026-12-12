/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierCoverageArea
public import GromovFillingArea.FourierCurveWinding
public import GromovFillingArea.TopologicalSurfaceFilling

/-!
# Coverage step (M4), topological and measure-theoretic halves

* `even_windingNumber_map_boundaryClass`: if the boundary class is a product of squares, every
  continuous map to the circle sends the boundary loop to an **even** winding number. (This is
  the mod-2 form of `no_retraction_of_mem_squares`; applied to `arg (G - y)` it shows that a
  point about which the boundary trace winds an odd number of times lies in the image of `G`.)
* `ofReal_integral_abs_le_volume_ne_zero`: if `|w| ≤ 1` then `∫ |w| ≤ volume {w ≠ 0}`.
* `curveArea_le_integral_abs_jac2`: if the trace winds at most once around every point and
  the image of `G` covers `{windNumber ≠ 0}`, then `curveArea ≤ ∫_D |jac2 G'|`: the `coverage`
  field of `FourierJordanData` with `I n U j = ∫_D |jac2|`.
-/

@[expose] public section

open MeasureTheory

namespace GromovFillingArea.FourierCoverage

open FourierJordan TopologicalSurfaceFilling

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **Mod-2 degree of the boundary.** If `∂ ∈ squares π₁(N)`, any map `N → S¹` sends the
boundary loop to an even winding number. -/
theorem even_windingNumber_map_boundaryClass {N : Type*} [TopologicalSpace N]
    (ι : Circle2Pi → N) (hι : Continuous ι)
    (hrel : boundaryClass ι hι ∈ squares (FundamentalGroup N (ι 0))) (r : C(N, Circle2Pi)) :
    Even (AddCircle.windingNumber (FundamentalGroup.map r (ι 0) (boundaryClass ι hι))) := by
  set φ : FundamentalGroup N (ι 0) →* Multiplicative ℤ :=
    (AddCircle.windingNumberIso (r (ι 0))).toMonoidHom.comp (FundamentalGroup.map r (ι 0))
  have hker := squares_le_ker φ hrel
  rw [MonoidHom.mem_ker] at hker
  have h0 : ((AddCircle.windingNumber
      (FundamentalGroup.map r (ι 0) (boundaryClass ι hι)) : ℤ) : ZMod 2) = 0 := hker
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact even_iff_two_dvd.2 (by exact_mod_cast h0)

/-- If `|w| ≤ 1` everywhere then `∫ |w| ≤ volume {w ≠ 0}`. -/
theorem ofReal_integral_abs_le_volume_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} (hw : ∀ y, |w y| ≤ 1) :
    ENNReal.ofReal (∫ y, |w y| ∂μ) ≤ μ {y | w y ≠ 0} := by
  by_cases hi : Integrable (fun y => |w y|) μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => abs_nonneg _)]
    calc ∫⁻ y, ENNReal.ofReal |w y| ∂μ ≤ ∫⁻ y, {y | w y ≠ 0}.indicator 1 y ∂μ := by
          refine lintegral_mono fun y => ?_
          by_cases hy : w y = 0
          · simp [hy]
          · simpa [Set.indicator_of_mem (show y ∈ {y | w y ≠ 0} from hy)] using hw y
      _ ≤ μ {y | w y ≠ 0} := lintegral_indicator_one_le _
  · simp [integral_undef hi]

/-- **Coverage (M4) from image containment.** If the boundary trace winds at most once around
each point and `G '' D` contains every point with nonzero winding number, then
`curveArea ≤ ∫_D |jac2 G'|`. -/
theorem curveArea_le_integral_abs_jac2 (a : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ)
    {G : E2 → ℂ} {G' : E2 → E2 →L[ℝ] ℂ} {D : Set E2} (hD : MeasurableSet D)
    (hG : ∀ x ∈ D, HasFDerivWithinAt G (G' x) D x)
    (hint : IntegrableOn (fun x => |jac2 (G' x)|) D)
    (hw : ∀ y, |windNumber (curve a m N) (dcurve a m N) y| ≤ 1)
    (hcover : {y | windNumber (curve a m N) (dcurve a m N) y ≠ 0} ⊆ G '' D) :
    curveArea a m N ≤ ∫ x in D, |jac2 (G' x)| := by
  have h1 := ofReal_integral_abs_le_volume_ne_zero (μ := volume) hw
  have h2 := volume_le_lintegral_abs_jac2 hD hG hcover
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => abs_nonneg _)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => abs_nonneg _)).1
    (h1.trans h2)

end GromovFillingArea.FourierCoverage
