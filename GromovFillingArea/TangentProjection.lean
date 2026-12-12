/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.EmbeddedAreaFormula

/-!
# Area formula for embedded parametrizations, step 2: tangent projections

For a linear map `A₀ : E2 → F` into an inner product space and `η > 0` there is a linear
contraction `P : F → E2` (the orthogonal projection onto `range A₀`, read in an orthonormal frame)
such that for all `A` near `A₀`

    √det(AᵀA) - η ≤ |det (P ∘ A)|.

At a nondegenerate `A₀` the frame is `u₁ = a/‖a‖`, `u₂ = (‖a‖² b - ⟪a,b⟫ a)/(‖a‖ √D)` with
`a = A₀ e₀`, `b = A₀ e₁`, `D = det G₀ > 0`, and `det (P ∘ A₀) = √D`; the bound near `A₀` is
continuity. At a degenerate `A₀`, `√det G₀ = 0` and `P = 0` works.

* `det_E2`: the coordinate formula for `det` on `E2`;
* `exists_tangentProjection`: the statement above.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace FourierJordan

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Coordinate formula for the determinant of a linear endomorphism of `E2`. -/
theorem det_E2 (f : E2 →L[ℝ] E2) : f.det = f e₀ 0 * f e₁ 1 - f e₁ 0 * f e₀ 1 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, e₀, e₁]

/-- The projection `w ↦ (⟪u₁, w⟫, ⟪u₂, w⟫)`. -/
def pairProjection (u₁ u₂ : F) : F →L[ℝ] E2 :=
  (innerSL ℝ u₁).smulRight e₀ + (innerSL ℝ u₂).smulRight e₁

theorem pairProjection_apply (u₁ u₂ w : F) :
    pairProjection u₁ u₂ w 0 = inner ℝ u₁ w ∧ pairProjection u₁ u₂ w 1 = inner ℝ u₂ w := by
  simp [pairProjection, e₀, e₁]

theorem det_pairProjection_comp (u₁ u₂ : F) (A : E2 →L[ℝ] F) :
    ((pairProjection u₁ u₂).comp A).det =
      inner ℝ u₁ (A e₀) * inner ℝ u₂ (A e₁) - inner ℝ u₁ (A e₁) * inner ℝ u₂ (A e₀) := by
  rw [det_E2]
  simp only [ContinuousLinearMap.comp_apply, (pairProjection_apply _ _ _).1,
    (pairProjection_apply _ _ _).2]

/-- Bessel: for an orthonormal pair the projection is a contraction. -/
theorem norm_pairProjection_le {u₁ u₂ : F} (h : Orthonormal ℝ ![u₁, u₂]) (w : F) :
    ‖pairProjection u₁ u₂ w‖ ≤ ‖w‖ := by
  have hb := h.sum_inner_products_le (x := w) (s := Finset.univ)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs] at hb
  have hsq : ‖pairProjection u₁ u₂ w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_E2, (pairProjection_apply _ _ _).1, (pairProjection_apply _ _ _).2]
    simpa using hb
  nlinarith [norm_nonneg (pairProjection u₁ u₂ w), norm_nonneg w]

theorem lipschitzWith_of_norm_le {P : F →L[ℝ] E2} (h : ∀ w, ‖P w‖ ≤ ‖w‖) :
    LipschitzWith 1 P := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  exact h _

/-- The tangent frame at a nondegenerate `A₀`. -/
def tanU₁ (A : E2 →L[ℝ] F) : F := (‖A e₀‖⁻¹ : ℝ) • A e₀
/-- The tangent frame at a nondegenerate `A₀`. -/
def tanU₂ (A : E2 →L[ℝ] F) : F :=
  ((‖A e₀‖ * Real.sqrt (gramD 0 A))⁻¹ : ℝ) • (‖A e₀‖ ^ 2 • A e₁ - gramQ A • A e₀)

theorem gramD_zero_eq (A : E2 →L[ℝ] F) :
    gramD 0 A = ‖A e₀‖ ^ 2 * ‖A e₁‖ ^ 2 - gramQ A ^ 2 := by
  simp [gramD, gramP, gramR]

theorem norm_ne_zero_of_gramD_pos {A : E2 →L[ℝ] F} (h : 0 < gramD 0 A) : ‖A e₀‖ ≠ 0 := by
  intro h0
  rw [gramD_zero_eq, h0] at h
  nlinarith [sq_nonneg (gramQ A)]

/-- Inner products of the frame with `a = A e₀`, `b = A e₁`. -/
theorem tan_inner {A : E2 →L[ℝ] F} (h : 0 < gramD 0 A) :
    inner ℝ (tanU₁ A) (A e₀) = ‖A e₀‖ ∧ inner ℝ (tanU₁ A) (A e₁) = gramQ A / ‖A e₀‖ ∧
    inner ℝ (tanU₂ A) (A e₀) = 0 ∧
    inner ℝ (tanU₂ A) (A e₁) = Real.sqrt (gramD 0 A) / ‖A e₀‖ ∧
    inner ℝ (tanU₁ A) (tanU₁ A) = 1 ∧ inner ℝ (tanU₁ A) (tanU₂ A) = 0 ∧
    inner ℝ (tanU₂ A) (tanU₂ A) = 1 := by
  have ha := norm_ne_zero_of_gramD_pos h
  have hs := Real.sqrt_pos.2 h
  have sD := Real.sq_sqrt h.le
  have hD := gramD_zero_eq A
  have qa : inner ℝ (A e₀) (A e₁) = gramQ A := rfl
  have qb : inner ℝ (A e₁) (A e₀) = gramQ A := by rw [real_inner_comm]; rfl
  have aa : inner ℝ (A e₀) (A e₀) = ‖A e₀‖ ^ 2 := real_inner_self_eq_norm_sq _
  have bb : inner ℝ (A e₁) (A e₁) = ‖A e₁‖ ^ 2 := real_inner_self_eq_norm_sq _
  simp only [tanU₁, tanU₂, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    conj_trivial, qa, qb, aa, bb]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · ring
  · field_simp
    try (rw [sD, hD]; ring)
  · field_simp
  · ring
  · field_simp; rw [sD, hD]; ring

theorem orthonormal_tan {A : E2 →L[ℝ] F} (h : 0 < gramD 0 A) :
    Orthonormal ℝ ![tanU₁ A, tanU₂ A] := by
  obtain ⟨-, -, -, -, h11, h12, h22⟩ := tan_inner h
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.mk_one, h11, h22, h12, real_inner_comm (tanU₁ A)] <;> simp

theorem det_tan_comp {A : E2 →L[ℝ] F} (h : 0 < gramD 0 A) :
    ((pairProjection (tanU₁ A) (tanU₂ A)).comp A).det = gramDens 0 A := by
  obtain ⟨h1, h2, h3, h4, -, -, -⟩ := tan_inner h
  rw [det_pairProjection_comp, h1, h2, h3, h4, gramDens]
  field_simp [norm_ne_zero_of_gramD_pos h]
  ring

theorem continuous_det_pairProjection_comp (u₁ u₂ : F) :
    Continuous fun A : E2 →L[ℝ] F => ((pairProjection u₁ u₂).comp A).det := by
  simp only [det_pairProjection_comp]
  fun_prop

/-- **Tangent projection.** Near any `A₀`, some linear contraction `P` satisfies
`√det(AᵀA) - η ≤ |det (P ∘ A)|`. -/
theorem exists_tangentProjection (A₀ : E2 →L[ℝ] F) {η : ℝ} (hη : 0 < η) :
    ∃ P : F →L[ℝ] E2, (∀ w, ‖P w‖ ≤ ‖w‖) ∧
      ∀ᶠ A in 𝓝 A₀, gramDens 0 A - η ≤ |(P.comp A).det| := by
  have hc : Continuous fun A : E2 →L[ℝ] F => gramDens 0 A := continuous_gramDens 0
  by_cases h : 0 < gramD 0 A₀
  · refine ⟨pairProjection (tanU₁ A₀) (tanU₂ A₀),
      norm_pairProjection_le (orthonormal_tan h), ?_⟩
    have hφ : Continuous fun A : E2 →L[ℝ] F =>
        |((pairProjection (tanU₁ A₀) (tanU₂ A₀)).comp A).det| - gramDens 0 A :=
      (continuous_det_pairProjection_comp _ _).abs.sub hc
    have h0 : |((pairProjection (tanU₁ A₀) (tanU₂ A₀)).comp A₀).det| - gramDens 0 A₀ = 0 := by
      rw [det_tan_comp h, abs_of_nonneg (gramDens_nonneg _ _), sub_self]
    have hlt : -η < |((pairProjection (tanU₁ A₀) (tanU₂ A₀)).comp A₀).det| - gramDens 0 A₀ := by
      rw [h0]; linarith
    have := hφ.continuousAt.eventually (lt_mem_nhds hlt)
    filter_upwards [this] with A hA
    linarith
  · refine ⟨0, fun w => by simp, ?_⟩
    have h0 : gramDens 0 A₀ = 0 := Real.sqrt_eq_zero'.2 (not_lt.1 h)
    have := hc.continuousAt.eventually (gt_mem_nhds (show gramDens 0 A₀ < η by rw [h0]; exact hη))
    filter_upwards [this] with A hA
    have : 0 ≤ |((0 : F →L[ℝ] E2).comp A).det| := abs_nonneg _
    linarith

end FourierJordan
