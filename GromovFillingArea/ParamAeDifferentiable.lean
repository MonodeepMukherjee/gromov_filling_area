/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Almost every point is a differentiability point for almost every parameter

Step M2b-B2 of `plans/clz_unconditional_route.md`. If `(x, θ) ↦ A x θ` is jointly Lipschitz on
`E × ℝ` (`E` finite-dimensional), Rademacher's theorem on the product plus Fubini gives: for
almost every `x`, for almost every `θ`, the slice `y ↦ A y θ` is differentiable at `x`.
-/

open MeasureTheory

@[expose] public section

noncomputable section

namespace FourierJordan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Rademacher + Fubini.** For a jointly Lipschitz `A`, almost every `x` has
`y ↦ A y θ` differentiable at `x` for almost every `θ`. -/
theorem ae_ae_differentiableAt_slice (μ : Measure E) [μ.IsAddHaarMeasure] {A : E → ℝ → ℝ}
    {K : NNReal} (h : LipschitzWith K (fun p : E × ℝ => A p.1 p.2)) :
    ∀ᵐ x ∂μ, ∀ᵐ θ ∂(volume : Measure ℝ), DifferentiableAt ℝ (fun y => A y θ) x := by
  have h1 : ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)),
      DifferentiableAt ℝ (fun p : E × ℝ => A p.1 p.2) p := h.ae_differentiableAt
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx
  filter_upwards [hx] with θ hθ
  have hc : DifferentiableAt ℝ (fun y : E => (y, θ)) x :=
    differentiableAt_id.prodMk (differentiableAt_const θ)
  exact DifferentiableAt.comp x (g := fun p : E × ℝ => A p.1 p.2) hθ hc

end FourierJordan

end

end
