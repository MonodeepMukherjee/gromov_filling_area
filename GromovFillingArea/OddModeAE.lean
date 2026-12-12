/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.OddModeDerivative
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Fourier coefficients of a Lipschitz family are differentiable a.e. (step M2c)

Step M2c of `plans/clz_unconditional_route.md`. For a jointly continuous family `u_θ` of
1-Lipschitz functions on a finite-dimensional space `H`:

* `ae_ae_differentiableAt`: for Haar-a.e. `x`, `u_θ` is differentiable at `x` for a.e. `θ`
  (Rademacher for each `θ`, then Fubini via `ae_ae_comm`);
* `ae_hasFDerivAt_integral_smul`: hence for a.e. `x` the weighted coefficient
  `x ↦ ∫ u_θ(x) • w θ dθ` has derivative `∫ (fderiv (u_θ) x).smulRight (w θ) dθ`
  (combining with M2b, `hasFDerivAt_integral_smul_of_lipschitz`).

So at a.e. point the gradient of every Fourier mode is the Fourier coefficient of the
gradients `∇u_θ(x)`, the input of the pointwise energy bound M2a.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure

namespace FourierJordan

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {μ : Measure α}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [IsAddHaarMeasure ν]

/-- Rademacher + Fubini: for a.e. `x`, a.e. member of the family is differentiable at `x`. -/
theorem ae_ae_differentiableAt [SFinite μ] (u : α → H → ℝ)
    (hc : Continuous (Function.uncurry u)) (hlip : ∀ a, LipschitzWith 1 (u a)) :
    ∀ᵐ x ∂ν, ∀ᵐ a ∂μ, DifferentiableAt ℝ (u a) x := by
  have hS : MeasurableSet {p : α × H | DifferentiableAt ℝ (u p.1) p.2} :=
    measurableSet_of_differentiableAt_with_param ℝ hc
  exact (ae_ae_comm hS).1 (ae_of_all _ fun a => (hlip a).ae_differentiableAt)

/-- **M2c.** For a.e. `x`, the weighted coefficient of the family is differentiable at `x`
with derivative the weighted coefficient of the gradients. -/
theorem ae_hasFDerivAt_integral_smul [IsFiniteMeasure μ] (u : α → H → ℝ) (w : α → ℂ)
    (hc : Continuous (Function.uncurry u)) (hlip : ∀ a, LipschitzWith 1 (u a))
    (hint : ∀ x, Integrable (fun a => u a x) μ)
    (hw_meas : AEStronglyMeasurable w μ) (hw : ∀ a, ‖w a‖ ≤ 1) :
    ∀ᵐ x ∂ν, HasFDerivAt (fun y => ∫ a, u a y • w a ∂μ)
      (∫ a, (fderiv ℝ (u a) x).smulRight (w a) ∂μ) x := by
  filter_upwards [ae_ae_differentiableAt (μ := μ) u hc hlip] with x hx
  have hu_cont : ∀ y, Continuous fun a => u a y := fun y =>
    hc.comp (Continuous.prodMk continuous_id continuous_const)
  have hL : AEStronglyMeasurable (fun a => fderiv ℝ (u a) x) μ :=
    ((measurable_fderiv_with_param ℝ hc).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  exact (hasFDerivAt_integral_smul_of_lipschitz u w (fun a => fderiv ℝ (u a) x) x
    (fun y => (hu_cont y).aestronglyMeasurable) (hint x) hw_meas hw hL hlip
    (hx.mono fun a ha => ha.hasFDerivAt)).2

end FourierJordan
