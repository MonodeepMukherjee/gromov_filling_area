/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierCoeffLipschitz
public import GromovFillingArea.ParamAeDifferentiable
public import GromovFillingArea.FourierJacobianPointwise
public import GromovFillingArea.FourierGradientEnergy

/-!
# The pointwise Jacobian bound `∑ⱼ |J₂ Gⱼ| ≤ 1` (Chen–Li–Zhong Prop. 2.4, Euclidean case)

Step M2b-C of `plans/clz_unconditional_route.md`. Let `A : ℝ² × ℝ → ℝ` be jointly Lipschitz with
every slice `y ↦ A y θ` 1-Lipschitz (for `A x θ = d(param x, γ θ)` with a Euclidean metric
derivative). For `U` orthogonal put
`Gⱼ = 2 ∑ₖ Uⱼₖ ĉ_{2k+1}(A · ·)`, a map `ℝ² → ℂ`. Then for almost every `x`, each `Gⱼ` is
differentiable at `x` and `∑ⱼ |Im (conj ∂₁Gⱼ · ∂₂Gⱼ)| ≤ 1`.
-/

open MeasureTheory

@[expose] public section

noncomputable section

namespace FourierJordan

/-- The Euclidean plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The `m`-th Fourier coefficient of `θ ↦ A x θ`. -/
def coeffMap (A : E2 → ℝ → ℝ) (m : ℤ) (x : E2) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun θ => (A x θ : ℂ)) m

/-- The mixed map `Gⱼ = 2 ∑ₖ Uⱼₖ f_{2k+1}`. -/
def mixMap (A : E2 → ℝ → ℝ) {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) (x : E2) : ℂ :=
  2 * ∑ k : Fin N, (U j k : ℂ) * coeffMap A (2 * ((k : ℕ) : ℤ) + 1) x

/-- Finite version of the odd energy bound for a unit-bounded gradient pair. -/
theorem sum_range_odd_gradient_le (v₁ v₂ : ℝ → ℝ) (m₁ : Measurable v₁) (m₂ : Measurable v₂)
    (hv : ∀ θ, v₁ θ ^ 2 + v₂ θ ^ 2 ≤ 1) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        ‖fourierCoeffOn Real.two_pi_pos (fun x => (v₁ x : ℂ)) (2 * (k : ℤ) + 1)‖ ^ 2 +
      ∑ k ∈ Finset.range N,
        ‖fourierCoeffOn Real.two_pi_pos (fun x => (v₂ x : ℂ)) (2 * (k : ℤ) + 1)‖ ^ 2
        ≤ 1 / 2 := by
  have b1 : ∀ θ, v₁ θ ^ 2 ≤ 1 := fun θ => by nlinarith [hv θ, sq_nonneg (v₂ θ)]
  have b2 : ∀ θ, v₂ θ ^ 2 ≤ 1 := fun θ => by nlinarith [hv θ, sq_nonneg (v₁ θ)]
  obtain ⟨s1, -⟩ := odd_pos_energy_le (hasSum_sq_of_sq_le_one v₁ m₁ b1)
    (norm_fourierCoeffOn_neg v₁ Real.two_pi_pos)
  obtain ⟨s2, -⟩ := odd_pos_energy_le (hasSum_sq_of_sq_le_one v₂ m₂ b2)
    (norm_fourierCoeffOn_neg v₂ Real.two_pi_pos)
  exact (add_le_add (s1.sum_le_tsum _ (fun _ _ => by positivity))
    (s2.sum_le_tsum _ (fun _ _ => by positivity))).trans (odd_energy_gradient_le v₁ v₂ m₁ m₂ hv)

/-- A linear functional of norm at most one has coordinate vector of length at most one. -/
theorem grad_sq_le_one (L : E2 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    (L (EuclideanSpace.single 0 1)) ^ 2 + (L (EuclideanSpace.single 1 1)) ^ 2 ≤ 1 := by
  set a := L (EuclideanSpace.single 0 1)
  set b := L (EuclideanSpace.single 1 1)
  set w : E2 := a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 with hw
  have hLw : L w = a ^ 2 + b ^ 2 := by
    simp only [hw, map_add, map_smul, smul_eq_mul]
    ring
  have hn : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, hw]
  have h1 : a ^ 2 + b ^ 2 ≤ ‖L‖ * ‖w‖ := by
    rw [← hLw]
    exact (Real.le_norm_self _).trans (L.le_opNorm w)
  have h2 : ‖w‖ ^ 2 ≤ ‖w‖ := by
    nlinarith [norm_nonneg w, norm_nonneg L, mul_le_mul_of_nonneg_right hL (norm_nonneg w)]
  nlinarith [norm_nonneg w]

/-- **Prop. 2.4 (Euclidean case), almost everywhere.** For almost every `x`, every mixed map
`Gⱼ` is differentiable and the Jacobians of the rows of an orthogonal mixing sum to at most `1`
in absolute value. -/
theorem ae_mixMap_jacobian_le (A : E2 → ℝ → ℝ) {K : NNReal}
    (hK : LipschitzWith K fun p : E2 × ℝ => A p.1 p.2)
    (h1 : ∀ θ, LipschitzWith 1 fun y => A y θ) :
    ∀ᵐ x ∂(volume : Measure E2), ∀ (N : ℕ) (U : Matrix (Fin N) (Fin N) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin N) ℝ →
      (∀ j, DifferentiableAt ℝ (mixMap A U j) x) ∧
      ∑ j, |(starRingEnd ℂ (fderiv ℝ (mixMap A U j) x (EuclideanSpace.single 0 1)) *
          fderiv ℝ (mixMap A U j) x (EuclideanSpace.single 1 1)).im| ≤ 1 := by
  have hc : Continuous fun p : E2 × ℝ => A p.1 p.2 := hK.continuous
  have hcont : ∀ y, Continuous fun θ => A y θ := fun y =>
    hc.comp (continuous_const.prodMk continuous_id)
  have hae1 := ae_ae_differentiableAt_slice volume hK
  have hae2 : ∀ᵐ x ∂(volume : Measure E2), ∀ m : ℤ, DifferentiableAt ℝ (coeffMap A m) x :=
    ae_all_iff.2 fun m => (lipschitzWith_fourierCoeffOn A hcont h1 m).ae_differentiableAt
  filter_upwards [hae1, hae2] with x hx hd N U hU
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
  set v₁ : ℝ → ℝ := fun θ => fderiv ℝ (fun y => A y θ) x (EuclideanSpace.single 0 1)
  set v₂ : ℝ → ℝ := fun θ => fderiv ℝ (fun y => A y θ) x (EuclideanSpace.single 1 1)
  have hv : ∀ θ, v₁ θ ^ 2 + v₂ θ ^ 2 ≤ 1 := fun θ =>
    grad_sq_le_one _ (by simpa using norm_fderiv_le_of_lipschitz ℝ (h1 θ))
  set c₁ : ℕ → ℂ := fun k => fourierCoeffOn Real.two_pi_pos (fun θ => (v₁ θ : ℂ)) (2 * (k : ℤ) + 1)
  set c₂ : ℕ → ℂ := fun k => fourierCoeffOn Real.two_pi_pos (fun θ => (v₂ θ : ℂ)) (2 * (k : ℤ) + 1)
  have hder : ∀ (j : Fin N) (w : E2) (c : ℕ → ℂ),
      (∀ k : ℕ, fderiv ℝ (coeffMap A (2 * (k : ℤ) + 1)) x w = c k) →
      fderiv ℝ (mixMap A U j) x w = ∑ k : Fin N, (U j k : ℂ) * (2 * c k) := by
    intro j w c hc'
    rw [(hG j).fderiv]
    simp only [smul_apply, sum_apply, hc', smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hd1 := fun j => hder j (EuclideanSpace.single 0 1) c₁ fun k => key _ _
  have hd2 := fun j => hder j (EuclideanSpace.single 1 1) c₂ fun k => key _ _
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
