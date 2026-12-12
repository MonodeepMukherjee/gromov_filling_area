/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierJacobianIntegral

/-!
# Coverage step (M4): covered area is bounded by the Jacobian integral

If `G : E2 → ℂ` has derivative `G' x` within `D` at every point of `D` and `G '' D ⊇ S`, then
`volume S ≤ ∫⁻ x in D, |jac2 (G' x)|`. This is the area-formula inequality
`MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv`, transported along the linear
isometry `ℂ ≃ ℝ²` given by the basis `(1, I)`; under it `det = jac2`.

This is the analytic half of the `coverage` field of `FourierJordanData`: the remaining half is
topological (winding number `≠ 0` ⇒ point in the image).
-/

@[expose] public section

open MeasureTheory

namespace GromovFillingArea.FourierCoverage

open FourierJordan

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The linear isometry `ℂ ≃ ℝ²`, `z ↦ (re z, im z)`. -/
noncomputable def cplxE2 : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

theorem cplxE2_apply (z : ℂ) : cplxE2 z = !₂[z.re, z.im] := by
  ext i; fin_cases i <;> simp [cplxE2]

/-- The determinant of `cplxE2 ∘ f` as an endomorphism of `ℝ²` is `jac2 f`. -/
theorem det_comp_eq_jac2 (f : E2 →L[ℝ] ℂ) :
    ((cplxE2.toContinuousLinearEquiv.toContinuousLinearMap.comp f :
      E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2).det = jac2 f := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, cplxE2_apply, jac2]
  ring

/-- Area-formula inequality for maps into `ℂ`: a set covered by `G '' D` has measure at most
the integral of `|jac2 G'|` over `D`. -/
theorem volume_le_lintegral_abs_jac2 {G : E2 → ℂ} {G' : E2 → E2 →L[ℝ] ℂ} {D : Set E2}
    (hD : MeasurableSet D) (hG : ∀ x ∈ D, HasFDerivWithinAt G (G' x) D x) {S : Set ℂ}
    (hS : S ⊆ G '' D) :
    volume S ≤ ∫⁻ x in D, ENNReal.ofReal |jac2 (G' x)| := by
  set L := cplxE2.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ∀ x ∈ D, HasFDerivWithinAt (fun y => cplxE2 (G y)) (L.comp (G' x)) D x :=
    fun x hx => L.hasFDerivAt.comp_hasFDerivWithinAt x (hG x hx)
  have himg := addHaar_image_le_lintegral_abs_det_fderiv volume hD hL
  calc volume S ≤ volume (G '' D) := measure_mono hS
    _ = volume (cplxE2 '' (G '' D)) := by
        rw [LinearIsometryEquiv.image_eq_preimage_symm]
        exact (cplxE2.symm.measurePreserving.measure_preimage_emb
          cplxE2.symm.toHomeomorph.measurableEmbedding _).symm
    _ = volume ((fun y => cplxE2 (G y)) '' D) := by rw [Set.image_image]
    _ ≤ _ := by
        convert himg using 4 with x
        rw [← det_comp_eq_jac2 (G' x)]

end GromovFillingArea.FourierCoverage
