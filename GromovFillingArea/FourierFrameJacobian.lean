/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierGradientJacobian

/-!
# The pointwise Jacobian bound in a measurable frame (Riemannian case)

Step M3-A of `plans/clz_unconditional_route.md`. For a Riemannian-type parametrization the
slices `y ↦ A y θ = d(param y, γ θ)` have gradient of `g_x`-norm at most one. If `S x` is a
linear frame with `g_x (S x u, S x v) = ⟨u, v⟩` this reads `‖dA_θ(x) ∘ S x‖ ≤ 1`. We prove
that for almost every `x` the Jacobians of the mixed Fourier maps, computed in the frame `S x`,
sum to at most one. With `S = id` this is `ae_mixMap_jacobian_le`; the change of frame is the
determinant identity `jac_frame_eq`.
-/

open MeasureTheory

@[expose] public section

noncomputable section

namespace FourierJordan

/-- Changing the frame multiplies the Jacobian by the determinant of the change of basis. -/
theorem jac_frame_eq (f₀ f₁ : ℂ) (a b c d : ℝ) :
    (starRingEnd ℂ ((a : ℂ) * f₀ + (c : ℂ) * f₁) * ((b : ℂ) * f₀ + (d : ℂ) * f₁)).im =
      (a * d - b * c) * (starRingEnd ℂ f₀ * f₁).im := by
  simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Prop. 2.4 in a frame, almost everywhere.** -/
theorem ae_mixMap_jacobian_le_frame (A : E2 → ℝ → ℝ) {K C : NNReal}
    (hK : LipschitzWith K fun p : E2 × ℝ => A p.1 p.2)
    (h1 : ∀ θ, LipschitzWith C fun y => A y θ) (S : E2 → E2 →L[ℝ] E2)
    (hS : ∀ᵐ x ∂(volume : Measure E2), ∀ θ, DifferentiableAt ℝ (fun y => A y θ) x →
      ‖(fderiv ℝ (fun y => A y θ) x).comp (S x)‖ ≤ 1) :
    ∀ᵐ x ∂(volume : Measure E2), ∀ (N : ℕ) (U : Matrix (Fin N) (Fin N) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin N) ℝ →
      (∀ j, DifferentiableAt ℝ (mixMap A U j) x) ∧
      ∑ j, |(starRingEnd ℂ (fderiv ℝ (mixMap A U j) x (S x (EuclideanSpace.single 0 1))) *
          fderiv ℝ (mixMap A U j) x (S x (EuclideanSpace.single 1 1))).im| ≤ 1 := by
  have hc : Continuous fun p : E2 × ℝ => A p.1 p.2 := hK.continuous
  have hcont : ∀ y, Continuous fun θ => A y θ := fun y =>
    hc.comp (continuous_const.prodMk continuous_id)
  have hae1 := ae_ae_differentiableAt_slice volume hK
  have hae2 : ∀ᵐ x ∂(volume : Measure E2), ∀ m : ℤ, DifferentiableAt ℝ (coeffMap A m) x :=
    ae_all_iff.2 fun m => (lipschitzWith_fourierCoeffOn A hcont h1 m).ae_differentiableAt
  filter_upwards [hae1, hae2, hS] with x hx hd hSx N U hU
  have key : ∀ (m : ℤ) (w : E2), fderiv ℝ (coeffMap A m) x w =
      fourierCoeffOn Real.two_pi_pos (fun θ => ((fderiv ℝ (fun y => A y θ) x w : ℝ) : ℂ)) m := by
    intro m w
    have hl : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have hf : HasFDerivAt (coeffMap A m) (fderiv ℝ (coeffMap A m) x) (x + (0 : ℝ) • w) := by
      simpa using (hd m).hasFDerivAt
    have h2 : HasDerivAt (coeffMap A m ∘ fun t : ℝ => x + t • w)
        (fderiv ℝ (coeffMap A m) x w) 0 := hf.comp_hasDerivAt (0 : ℝ) hl
    exact h2.unique (hasDerivAt_fourierCoeffOn_line A hc h1 x w hx m)
  have hG : ∀ j, HasFDerivAt (mixMap A U j) ((2 : ℂ) • ∑ k : Fin N, (U j k : ℂ) •
      fderiv ℝ (coeffMap A (2 * ((k : ℕ) : ℤ) + 1)) x) x := fun j =>
    (HasFDerivAt.fun_sum fun k _ => ((hd _).hasFDerivAt.const_mul (U j k : ℂ))).const_mul (2 : ℂ)
  have hmeas : ∀ w : E2, Measurable fun θ : ℝ => fderiv ℝ (fun y => A y θ) x w := fun w =>
    (measurable_fderiv_apply_const_with_param ℝ
      (f := fun (θ : ℝ) (y : E2) => A y θ) (hc.comp continuous_swap) w).comp
      (measurable_id.prodMk measurable_const)
  set w₁ : E2 := S x (EuclideanSpace.single 0 1)
  set w₂ : E2 := S x (EuclideanSpace.single 1 1)
  set v₁ : ℝ → ℝ := fun θ => fderiv ℝ (fun y => A y θ) x w₁
  set v₂ : ℝ → ℝ := fun θ => fderiv ℝ (fun y => A y θ) x w₂
  have hv : ∀ θ, v₁ θ ^ 2 + v₂ θ ^ 2 ≤ 1 := fun θ => by
    by_cases hθ : DifferentiableAt ℝ (fun y => A y θ) x
    · exact grad_sq_le_one _ (hSx θ hθ)
    · simp [v₁, v₂, fderiv_zero_of_not_differentiableAt hθ]
  set c₁ : ℕ → ℂ := fun k => fourierCoeffOn Real.two_pi_pos (fun θ => (v₁ θ : ℂ)) (2 * (k : ℤ) + 1)
  set c₂ : ℕ → ℂ := fun k => fourierCoeffOn Real.two_pi_pos (fun θ => (v₂ θ : ℂ)) (2 * (k : ℤ) + 1)
  have hder : ∀ (j : Fin N) (w : E2) (c : ℕ → ℂ),
      (∀ k : ℕ, fderiv ℝ (coeffMap A (2 * (k : ℤ) + 1)) x w = c k) →
      fderiv ℝ (mixMap A U j) x w = ∑ k : Fin N, (U j k : ℂ) * (2 * c k) := by
    intro j w c hc'
    rw [(hG j).fderiv]
    simp only [smul_apply, sum_apply, hc', smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hd1 := fun j => hder j w₁ c₁ fun k => key _ _
  have hd2 := fun j => hder j w₂ c₂ fun k => key _ _
  refine ⟨fun j => (hG j).differentiableAt, ?_⟩
  simp only [hd1, hd2]
  have hM1 := sum_abs_jac_mix_le hU (fun k : Fin N => 2 * c₁ k) (fun k : Fin N => 2 * c₂ k)
  have hE := sum_range_odd_gradient_le v₁ v₂ (hmeas _) (hmeas _) hv N
  have e : ∀ c : ℂ, ‖(2 : ℂ) * c‖ ^ 2 = 4 * ‖c‖ ^ 2 := fun c => by
    rw [norm_mul, mul_pow]
    norm_num
  refine hM1.trans ?_
  simp only [e, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => ‖c₁ k‖ ^ 2) N,
    Fin.sum_univ_eq_sum_range (fun k => ‖c₂ k‖ ^ 2) N]
  linarith

end FourierJordan

end

end
