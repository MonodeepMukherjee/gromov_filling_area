/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Algebra.BigOperators.Field

/-!
# Pointwise linear algebra behind Prop. 2.4 of Chen–Li–Zhong

For a map `G = ∑ₖ uₖ fₖ : ℝ² → ℂ` whose partial derivatives at a point are
`∂₁ G = ∑ₖ uₖ pₖ` and `∂₂ G = ∑ₖ uₖ qₖ` (`pₖ, qₖ ∈ ℂ`), the Jacobian is
`J₂ G = Im (conj (∂₁ G) * ∂₂ G)`. This file proves the two pointwise facts used to bound
`∑ⱼ J₂ Gⱼ` over the rows of an orthogonal matrix:

* `abs_im_conj_mul_le`: `|J₂| ≤ (|∂₁|² + |∂₂|²) / 2`;
* `sum_norm_sq_mulVec`: orthogonal matrices preserve `∑ ‖·‖²` of complex vectors.

Together (`sum_abs_jac_mix_le`): `∑ⱼ |J₂ Gⱼ| ≤ (∑ₖ ‖pₖ‖² + ‖qₖ‖²) / 2`, independent of `U`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace FourierJordan

/-- The Jacobian `Im (conj p * q)` of a real-linear map `ℝ² → ℂ` is at most half its
Hilbert–Schmidt norm squared. -/
theorem abs_im_conj_mul_le (p q : ℂ) :
    |(starRingEnd ℂ p * q).im| ≤ (‖p‖ ^ 2 + ‖q‖ ^ 2) / 2 := by
  have h : (starRingEnd ℂ p * q).im = p.re * q.im - p.im * q.re := by
    simp [Complex.mul_im]
    ring
  rw [h, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (p.re + q.im), sq_nonneg (p.im - q.re),
    sq_nonneg (p.re - q.im), sq_nonneg (p.im + q.re)]

/-- An orthogonal real matrix preserves the sum of squares of a real vector. -/
theorem sum_sq_mulVec {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin N) ℝ) (x : Fin N → ℝ) :
    ∑ j, (U.mulVec x j) ^ 2 = ∑ k, x k ^ 2 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hU
  have h1 : ∑ j, (U.mulVec x j) ^ 2 = (U.mulVec x) ⬝ᵥ (U.mulVec x) := by
    simp [dotProduct, sq]
  have h2 : (U.mulVec x) ⬝ᵥ (U.mulVec x) = x ⬝ᵥ ((Uᵀ * U).mulVec x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      dotProduct_comm]
  have h3 : Uᵀ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using h
  rw [h1, h2, h3, Matrix.one_mulVec]
  simp [dotProduct, sq]

/-- An orthogonal real matrix preserves the sum of squared norms of a complex vector. -/
theorem sum_norm_sq_mulVec {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin N) ℝ) (a : Fin N → ℂ) :
    ∑ j, ‖∑ k, (U j k : ℂ) * a k‖ ^ 2 = ∑ k, ‖a k‖ ^ 2 := by
  have hre : ∀ j, (∑ k, (U j k : ℂ) * a k).re = U.mulVec (fun k => (a k).re) j := by
    intro j
    simp [Matrix.mulVec, dotProduct, Complex.re_sum]
  have him : ∀ j, (∑ k, (U j k : ℂ) * a k).im = U.mulVec (fun k => (a k).im) j := by
    intro j
    simp [Matrix.mulVec, dotProduct, Complex.im_sum]
  have e1 := sum_sq_mulVec hU (fun k => (a k).re)
  have e2 := sum_sq_mulVec hU (fun k => (a k).im)
  simp only [Complex.sq_norm, Complex.normSq_apply, ← sq]
  simp_rw [hre, him]
  rw [Finset.sum_add_distrib, e1, e2, ← Finset.sum_add_distrib]

/-- **Pointwise reduction of Prop. 2.4.** For gradient components `pₖ, qₖ ∈ ℂ` and any
orthogonal `U`, the rows' Jacobians satisfy
`∑ⱼ |Im (conj (∑ₖ Uⱼₖ pₖ) * ∑ₖ Uⱼₖ qₖ)| ≤ (∑ₖ ‖pₖ‖² + ‖qₖ‖²) / 2`. -/
theorem sum_abs_jac_mix_le {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin N) ℝ) (p q : Fin N → ℂ) :
    ∑ j, |(starRingEnd ℂ (∑ k, (U j k : ℂ) * p k) * ∑ k, (U j k : ℂ) * q k).im| ≤
      (∑ k, ‖p k‖ ^ 2 + ∑ k, ‖q k‖ ^ 2) / 2 := by
  calc _ ≤ ∑ j, (‖∑ k, (U j k : ℂ) * p k‖ ^ 2 + ‖∑ k, (U j k : ℂ) * q k‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun j _ => abs_im_conj_mul_le _ _
    _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, sum_norm_sq_mulVec hU p,
          sum_norm_sq_mulVec hU q]

end FourierJordan

end

end
