/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Green's theorem on a box for `C²` maps

For `F₁ F₂ : ℝ × ℝ → ℝ` of class `C²`, the Jacobian determinant is a divergence:
`∂₁F₁ ∂₂F₂ - ∂₂F₁ ∂₁F₂ = ∂₁(F₁ ∂₂F₂) + ∂₂(-F₁ ∂₁F₂)` (symmetry of the second derivative
cancels the `F₁ ∂₁∂₂F₂` terms). The divergence theorem on a rectangle then gives
`∫∫ det DF = ∮ F₁ dF₂` (`GreenBox.integral_jac_eq`). This is step 2 of the oriented calibration
plan (`plans/hypercompute_next_bound.md`) in the smooth case; the Lipschitz case is by
approximation and is not done here.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral

namespace GreenBox

/-- The Jacobian determinant of `(F₁, F₂)`. -/
noncomputable def jac (F₁ F₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ F₁ x (1, 0) * fderiv ℝ F₂ x (0, 1) - fderiv ℝ F₁ x (0, 1) * fderiv ℝ F₂ x (1, 0)

/-- First component of the vector field with divergence `jac`. -/
noncomputable def fieldP (F₁ F₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  F₁ x * fderiv ℝ F₂ x (0, 1)

/-- Second component of the vector field with divergence `jac`. -/
noncomputable def fieldQ (F₁ F₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  -(F₁ x * fderiv ℝ F₂ x (1, 0))

variable {F₁ F₂ : ℝ × ℝ → ℝ}

theorem hasFDerivAt_fderiv_apply (h₂ : ContDiff ℝ 2 F₂) (v : ℝ × ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (fun y => fderiv ℝ F₂ y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F₂) x)) x := by
  have : DifferentiableAt ℝ (fderiv ℝ F₂) x :=
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x this.hasFDerivAt

/-- The derivative of `fieldP`. -/
noncomputable def fieldP' (F₁ F₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  F₁ x • (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ F₂) x) +
    fderiv ℝ F₂ x (0, 1) • fderiv ℝ F₁ x

/-- The derivative of `fieldQ`. -/
noncomputable def fieldQ' (F₁ F₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  -(F₁ x • (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ F₂) x) +
    fderiv ℝ F₂ x (1, 0) • fderiv ℝ F₁ x)

theorem hasFDerivAt_fieldP (h₁ : ContDiff ℝ 2 F₁) (h₂ : ContDiff ℝ 2 F₂) (x : ℝ × ℝ) :
    HasFDerivAt (fieldP F₁ F₂) (fieldP' F₁ F₂ x) x :=
  ((h₁.differentiable (by norm_num) x).hasFDerivAt.mul
    (hasFDerivAt_fderiv_apply h₂ (0, 1) x))

theorem hasFDerivAt_fieldQ (h₁ : ContDiff ℝ 2 F₁) (h₂ : ContDiff ℝ 2 F₂) (x : ℝ × ℝ) :
    HasFDerivAt (fieldQ F₁ F₂) (fieldQ' F₁ F₂ x) x :=
  ((h₁.differentiable (by norm_num) x).hasFDerivAt.mul
    (hasFDerivAt_fderiv_apply h₂ (1, 0) x)).neg

theorem div_eq_jac (h₂ : ContDiff ℝ 2 F₂) (x : ℝ × ℝ) :
    fieldP' F₁ F₂ x (1, 0) + fieldQ' F₁ F₂ x (0, 1) = jac F₁ F₂ x := by
  have hs : IsSymmSndFDerivAt ℝ F₂ x :=
    h₂.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have := hs (1, 0) (0, 1)
  simp only [fieldP', fieldQ', jac, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [this]; ring

theorem continuous_jac (h₁ : ContDiff ℝ 2 F₁) (h₂ : ContDiff ℝ 2 F₂) :
    Continuous (jac F₁ F₂) := by
  have c₁ := h₁.continuous_fderiv_apply (by norm_num)
  have c₂ := h₂.continuous_fderiv_apply (by norm_num)
  unfold jac
  fun_prop

/-- **Green's theorem on a box** for `C²` maps. -/
theorem integral_jac_eq (h₁ : ContDiff ℝ 2 F₁) (h₂ : ContDiff ℝ 2 F₂) (a₁ a₂ b₁ b₂ : ℝ) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, jac F₁ F₂ (x, y)) =
      (((∫ x in a₁..b₁, fieldQ F₁ F₂ (x, b₂)) - ∫ x in a₁..b₁, fieldQ F₁ F₂ (x, a₂)) +
        ∫ y in a₂..b₂, fieldP F₁ F₂ (b₁, y)) - ∫ y in a₂..b₂, fieldP F₁ F₂ (a₁, y) := by
  have key := integral2_divergence_prod_of_hasFDerivAt (fieldP F₁ F₂) (fieldQ F₁ F₂)
    (fieldP' F₁ F₂) (fieldQ' F₁ F₂) a₁ a₂ b₁ b₂
    (fun x _ => (hasFDerivAt_fieldP h₁ h₂ x).continuousAt.continuousWithinAt)
    (fun x _ => (hasFDerivAt_fieldQ h₁ h₂ x).continuousAt.continuousWithinAt)
    (fun x _ => hasFDerivAt_fieldP h₁ h₂ x) (fun x _ => hasFDerivAt_fieldQ h₁ h₂ x)
    (by
      simp_rw [div_eq_jac h₂]
      exact (continuous_jac h₁ h₂).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc))
  simp_rw [div_eq_jac h₂] at key
  exact key

end GreenBox
