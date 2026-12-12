/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RiemannianParamFilling

/-!
# The Chen–Li–Zhong bound for Riemannian-parametrized fillings

Steps M4–M5 of `plans/clz_unconditional_route.md`, in the "named field" style. A
`RiemannianCLZFilling` is a `RiemannianParamFilling` together with the covering inequality
(Lemma 3.4: `curveArea ≤ ∫ |J₂ Gⱼ|`, the degree/area-formula step). The `jacobian` field of
`FourierJordanData` is a theorem (`sum_integral_le`). Result:
`56 ζ(3) / π² ≤ μH[2](M)` (Riemannian `14 ζ(3) / π`).
-/

open MeasureTheory

@[expose] public section

noncomputable section

namespace FourierJordan

/-- A Riemannian-parametrized filling satisfying the covering inequality of Lemma 3.4. -/
structure RiemannianCLZFilling (M : Type*) [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] extends RiemannianParamFilling M where
  /-- Lemma 3.4 (assumed): the mixed map covers the enclosed region with multiplicity. -/
  coverage : ∀ (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
    U ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ → ∀ j : Fin (n + 1),
      0 < gap (mixCoeff (U j)) oddFreq (n + 1) →
        curveArea (mixCoeff (U j)) oddFreq (n + 1) ≤
          ∫ x in dom, |jac2 (fderiv ℝ (mixMap toRiemannianParamFilling.distFun U j) x)|

namespace RiemannianCLZFilling

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The data of `FourierJordanData` with `Area = ∫_dom dens`. -/
def toData (F : RiemannianCLZFilling M) : FourierJordanData (∫ x in F.dom, F.dens x) where
  I _ U j := ∫ x in F.dom,
    |jac2 (fderiv ℝ (mixMap F.toRiemannianParamFilling.distFun U j) x)|
  area_nonneg := integral_nonneg fun x => (F.dens_spec x).1
  jacobian n U hU := F.toRiemannianParamFilling.sum_integral_le (n + 1) U hU
  coverage := F.coverage

/-- **Chen–Li–Zhong in Riemannian form**: `14 ζ(3) / π ≤ ∫_dom dens`. -/
theorem riemannian_bound (F : RiemannianCLZFilling M) :
    14 * (riemannZeta 3).re / Real.pi ≤ ∫ x in F.dom, F.dens x :=
  area_ge_fourier_constant_of_data F.toData

/-- **Chen–Li–Zhong in `μH[2]` form**: `56 ζ(3) / π² ≤ μH[2](M)`. -/
theorem hausdorff_bound (F : RiemannianCLZFilling M) :
    ENNReal.ofReal (56 * (riemannZeta 3).re / Real.pi ^ 2) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (Set.univ : Set M) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) F.toRiemannianParamFilling.area_formula
  have h := mul_le_mul_of_nonneg_left F.riemannian_bound (by positivity : (0 : ℝ) ≤ 4 / Real.pi)
  calc 56 * (riemannZeta 3).re / Real.pi ^ 2
      = 4 / Real.pi * (14 * (riemannZeta 3).re / Real.pi) := by
        field_simp
        ring
    _ ≤ _ := h

end RiemannianCLZFilling

end FourierJordan

end

end
