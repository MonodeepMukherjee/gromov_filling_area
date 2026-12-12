/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierFrameJacobian

/-!
# Integrating the pointwise Jacobian bound (Riemannian case)

Step M3-B of `plans/clz_unconditional_route.md`. With `frameDet S x` the determinant of the
frame `S x` and a density `ρ ≥ 0` with `1 ≤ ρ x * |frameDet S x|` (for the frame `g_x^{-1/2}`
one has `ρ = √det g_x`), the coordinate Jacobians satisfy `∑ⱼ|J₂ Gⱼ| ≤ ρ` almost everywhere, so
the integrals `I n U j = ∫_D |J₂ Gⱼ|` sum to at most `∫_D ρ`. This is the `jacobian` field of
`FourierJordanData`, with `Area = ∫_D ρ`.
-/

open MeasureTheory

@[expose] public section

noncomputable section

namespace FourierJordan

/-- The determinant of the frame `S` as a real `2 × 2` determinant. -/
def frameDet (S : E2 →L[ℝ] E2) : ℝ :=
  (S (EuclideanSpace.single 0 1)) 0 * (S (EuclideanSpace.single 1 1)) 1 -
    (S (EuclideanSpace.single 1 1)) 0 * (S (EuclideanSpace.single 0 1)) 1

/-- The coordinate Jacobian of a real-linear map `E2 → ℂ`. -/
def jac2 (f : E2 →L[ℝ] ℂ) : ℝ :=
  (starRingEnd ℂ (f (EuclideanSpace.single 0 1)) * f (EuclideanSpace.single 1 1)).im

theorem apply_eq_coord (f : E2 →L[ℝ] ℂ) (w : E2) :
    f w = (w 0 : ℂ) * f (EuclideanSpace.single 0 1) +
      (w 1 : ℂ) * f (EuclideanSpace.single 1 1) := by
  have hw : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hw]
  simp only [map_add, map_smul, Complex.real_smul]

/-- The frame Jacobian is the determinant times the coordinate Jacobian. -/
theorem jac_frame (f : E2 →L[ℝ] ℂ) (S : E2 →L[ℝ] E2) :
    (starRingEnd ℂ (f (S (EuclideanSpace.single 0 1))) *
      f (S (EuclideanSpace.single 1 1))).im = frameDet S * jac2 f := by
  rw [apply_eq_coord f (S (EuclideanSpace.single 0 1)),
    apply_eq_coord f (S (EuclideanSpace.single 1 1))]
  exact jac_frame_eq _ _ _ _ _ _

/-- **Pointwise density bound**, a.e. -/
theorem ae_sum_abs_jac2_le (A : E2 → ℝ → ℝ) {K C : NNReal}
    (hK : LipschitzWith K fun p : E2 × ℝ => A p.1 p.2)
    (h1 : ∀ θ, LipschitzWith C fun y => A y θ) (S : E2 → E2 →L[ℝ] E2)
    (hS : ∀ᵐ x ∂(volume : Measure E2), ∀ θ, DifferentiableAt ℝ (fun y => A y θ) x →
      ‖(fderiv ℝ (fun y => A y θ) x).comp (S x)‖ ≤ 1)
    (ρ : E2 → ℝ) (hρ : ∀ x, 0 ≤ ρ x ∧ 1 ≤ ρ x * |frameDet (S x)|) :
    ∀ᵐ x ∂(volume : Measure E2), ∀ (N : ℕ) (U : Matrix (Fin N) (Fin N) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin N) ℝ →
      ∑ j, |jac2 (fderiv ℝ (mixMap A U j) x)| ≤ ρ x := by
  filter_upwards [ae_mixMap_jacobian_le_frame A hK h1 S hS] with x hx N U hU
  obtain ⟨-, hle⟩ := hx N U hU
  obtain ⟨h0, h2⟩ := hρ x
  have hfd : 0 < |frameDet (S x)| := by
    rcases (abs_nonneg (frameDet (S x))).lt_or_eq with h | h
    · exact h
    · rw [← h] at h2; simp at h2; linarith
  have e : ∀ j, |(starRingEnd ℂ (fderiv ℝ (mixMap A U j) x (S x (EuclideanSpace.single 0 1))) *
      fderiv ℝ (mixMap A U j) x (S x (EuclideanSpace.single 1 1))).im| =
      |frameDet (S x)| * |jac2 (fderiv ℝ (mixMap A U j) x)| := fun j => by
    rw [jac_frame, abs_mul]
  simp only [e, ← Finset.mul_sum] at hle
  by_contra hlt0
  have hlt := not_le.1 hlt0
  nlinarith [mul_lt_mul_of_pos_left hlt hfd]

/-- **The `jacobian` field, Riemannian case.** -/
theorem sum_integral_jac2_le (A : E2 → ℝ → ℝ) {K C : NNReal}
    (hK : LipschitzWith K fun p : E2 × ℝ => A p.1 p.2)
    (h1 : ∀ θ, LipschitzWith C fun y => A y θ) (S : E2 → E2 →L[ℝ] E2)
    (hS : ∀ᵐ x ∂(volume : Measure E2), ∀ θ, DifferentiableAt ℝ (fun y => A y θ) x →
      ‖(fderiv ℝ (fun y => A y θ) x).comp (S x)‖ ≤ 1)
    (ρ : E2 → ℝ) (hρ : ∀ x, 0 ≤ ρ x ∧ 1 ≤ ρ x * |frameDet (S x)|)
    (D : Set E2) (hρi : IntegrableOn ρ D) (N : ℕ) (U : Matrix (Fin N) (Fin N) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    ∑ j, ∫ x in D, |jac2 (fderiv ℝ (mixMap A U j) x)| ≤ ∫ x in D, ρ x := by
  have hae := ae_sum_abs_jac2_le A hK h1 S hS ρ hρ
  have hae' : ∀ᵐ x ∂(volume.restrict D), ∑ j, |jac2 (fderiv ℝ (mixMap A U j) x)| ≤ ρ x :=
    ae_restrict_of_ae (hae.mono fun x hx => hx N U hU)
  have hm : ∀ j, Measurable fun x => |jac2 (fderiv ℝ (mixMap A U j) x)| := fun j => by
    have h0 := measurable_fderiv_apply_const ℝ (mixMap A U j) (EuclideanSpace.single 0 1)
    have h1' := measurable_fderiv_apply_const ℝ (mixMap A U j) (EuclideanSpace.single 1 1)
    exact continuous_abs.measurable.comp (Complex.measurable_im.comp
      ((Complex.continuous_conj.measurable.comp h0).mul h1'))
  have hint : ∀ j, Integrable (fun x => |jac2 (fderiv ℝ (mixMap A U j) x)|)
      (volume.restrict D) := fun j =>
    hρi.mono' (hm j).aestronglyMeasurable (hae'.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact (Finset.single_le_sum (f := fun j => |jac2 (fderiv ℝ (mixMap A U j) x)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans hx)
  rw [← integral_finsetSum _ fun j _ => hint j]
  exact integral_mono_ae (integrable_finsetSum _ fun j _ => hint j) hρi hae'

end FourierJordan

end

end
