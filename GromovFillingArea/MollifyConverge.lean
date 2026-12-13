/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.MollifyDeriv
public import GromovFillingArea.GreenBox

/-!
# A.e. convergence of mollified derivatives and Jacobians (step C)

For `K`-Lipschitz `f : ℝ × ℝ → ℝ` and the mollifiers `φ_k` of radius `ε_k = 1/(k+1)`,
`D(φ_k ⋆ f)(x) v → Df(x) v` for a.e. `x`: by step B (`fderiv_moll_apply`) the left side is
`(φ_k ⋆ Df(·) v)(x)`, and `Df(·) v` is bounded and measurable, hence locally integrable, so
the Lebesgue differentiation theorem for bump mollifiers
(`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`) applies. Consequently the
Jacobians `GreenBox.jac` of the mollified maps converge a.e. to the Jacobian of `(F₁, F₂)`:
this is the `hae` hypothesis of `GreenBox.integral_jac_eq_of_tendsto` (Ivanov route, M3b).
-/

@[expose] public section

namespace LipschitzMollify

open MeasureTheory Filter Topology

local instance volume_isAddHaar'' : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The radii `ε_k = 1/(k+1)`. -/
noncomputable def eps (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem eps_pos (k : ℕ) : 0 < eps k := by unfold eps; positivity

/-- The `k`-th mollification. -/
noncomputable def mollk (k : ℕ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := moll (eps k) (eps_pos k) f

variable {f : ℝ × ℝ → ℝ} {K : NNReal}

/-- `Df(·) v` is locally integrable for Lipschitz `f`. -/
theorem locallyIntegrable_fderiv_apply (hf : LipschitzWith K f) (v : ℝ × ℝ) :
    LocallyIntegrable (fun y => fderiv ℝ f y v) volume := by
  refine (locallyIntegrable_const ((K : ℝ) * ‖v‖)).mono
    (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg v) : (0 : ℝ) ≤ K * ‖v‖)]
  exact ((fderiv ℝ f y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg v))

/-- **Step C.** `D(φ_k ⋆ f)(x) v → Df(x) v` for a.e. `x`. -/
theorem ae_tendsto_fderiv_mollk (hf : LipschitzWith K f) (v : ℝ × ℝ) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)),
      Tendsto (fun k => fderiv ℝ (mollk k f) x v) atTop (𝓝 (fderiv ℝ f x v)) := by
  have hrOut : Tendsto (fun k => (bump (eps k) (eps_pos k)).rOut) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ k in atTop,
      (bump (eps k) (eps_pos k)).rOut ≤ 2 * (bump (eps k) (eps_pos k)).rIn :=
    Eventually.of_forall fun k => by
      change eps k ≤ 2 * (eps k / 2)
      linarith
  have key := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (ℝ × ℝ))) hrOut hratio (locallyIntegrable_fderiv_apply hf v)
  filter_upwards [key] with x hx
  refine hx.congr fun k => ?_
  rw [mollk, fderiv_moll_apply hf]
  simp [convolution_def]

/-- **Jacobians converge a.e.** for Lipschitz `(F₁, F₂)`: the `hae` hypothesis of
`GreenBox.integral_jac_eq_of_tendsto`. -/
theorem ae_tendsto_jac_mollk {F₁ F₂ : ℝ × ℝ → ℝ} {K₁ K₂ : NNReal}
    (h₁ : LipschitzWith K₁ F₁) (h₂ : LipschitzWith K₂ F₂) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)),
      Tendsto (fun k => GreenBox.jac (mollk k F₁) (mollk k F₂) x) atTop
        (𝓝 (GreenBox.jac F₁ F₂ x)) := by
  filter_upwards [ae_tendsto_fderiv_mollk h₁ (1, 0), ae_tendsto_fderiv_mollk h₁ (0, 1),
    ae_tendsto_fderiv_mollk h₂ (1, 0), ae_tendsto_fderiv_mollk h₂ (0, 1)]
    with x a b c d
  exact (a.mul d).sub (b.mul c)

end LipschitzMollify

end
