/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RiemannSharp
public import GromovFillingArea.RiemannChart

/-!
# Normalizing the chart at a point

At `x₀` the Gram matrix `G₀ = gram x₀ x₀` is symmetric and positive definite. Let `A₀` be the
inverse of the Cholesky factor of `G₀`; then `A₀ᵀ G₀ A₀ = I` (`cholInv_normalizes`). Replacing
the coordinates by `A₀`-coordinates turns the Gram matrix into the identity at `x₀`, and near
`x₀` the quadratic form is within a factor `1 ± ε` of the Euclidean one
(`chart_normalized`).

* `transf A G = Aᵀ G A` and `lin A u = A u`, with `quadForm (transf A G) u = quadForm G (A u)`;
* `gram_pos`: `G₀` is positive definite, from the injectivity of the trivialization's `symmL`.
-/

@[expose] public section

namespace RiemannNormal

open RiemannSharp RiemannChart Bundle Manifold Set Filter Topology

/-- The transformed matrix `Aᵀ G A`. -/
def transf (A G : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j => ∑ k, ∑ l, A k i * G k l * A l j

/-- The linear change of coordinates `u ↦ A u`. -/
def lin (A : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun k => ∑ i, A k i * u i

theorem quadForm_transf (A G : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ) :
    quadForm (transf A G) u = quadForm G (lin A u) := by
  simp only [quadForm, transf, lin, Fin.sum_univ_two]
  ring

/-- The inverse Cholesky factor of `[[a, b], [b, c]]`, with `p = √a` and `r = √((ac - b²)/a)`. -/
noncomputable def cholInvPR (a b p r : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![1 / p, -(b / (a * r))], ![0, 1 / r]]

theorem chol_identity {a b c p r : ℝ} (ha : a ≠ 0) (hp0 : p ≠ 0) (hr0 : r ≠ 0)
    (hp : p ^ 2 = a) (hr : r ^ 2 * a = a * c - b ^ 2) :
    transf (cholInvPR a b p r) ![![a, b], ![b, c]] = one2 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [transf, cholInvPR, Fin.sum_univ_two, one2] <;>
    field_simp <;>
    first
    | (ring_nf; done)
    | linear_combination hp + hr
    | linear_combination (-1 : ℝ) * hp
    | linear_combination (-1 : ℝ) * hr

/-- The inverse Cholesky factor of a positive definite `[[a, b], [b, c]]`. -/
noncomputable def cholInv (a b c : ℝ) : Fin 2 → Fin 2 → ℝ :=
  cholInvPR a b (Real.sqrt a) (Real.sqrt ((a * c - b ^ 2) / a))

theorem cholInv_normalizes {a b c : ℝ} (ha : 0 < a) (hd : 0 < a * c - b ^ 2) :
    transf (cholInv a b c) ![![a, b], ![b, c]] = one2 := by
  have hp : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hr : Real.sqrt ((a * c - b ^ 2) / a) ^ 2 = (a * c - b ^ 2) / a :=
    Real.sq_sqrt (div_nonneg hd.le ha.le)
  have hr' : Real.sqrt ((a * c - b ^ 2) / a) ^ 2 * a = a * c - b ^ 2 := by
    rw [hr]; field_simp
  exact chol_identity ha.ne' (Real.sqrt_pos.2 ha).ne'
    (Real.sqrt_pos.2 (div_pos hd ha)).ne' hp hr'

section Riemann

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
  (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
theorem gram_symm (x y : M) (i j : Fin 2) : gram x y i j = gram x y j i :=
  real_inner_comm _ _

omit [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
  (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
/-- The trivialization's `symmL` is injective at points of the chart domain. -/
theorem symmL_injective (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    Function.Injective ((trivializationAt (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡∂ 2)) x₀).symmL ℝ y₀) := by
  intro v w h
  have hb : y₀ ∈
      (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hy₀
  have := congrArg ((trivializationAt (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (𝓡∂ 2)) x₀).continuousLinearMapAt ℝ y₀) h
  rwa [Trivialization.continuousLinearMapAt_symmL _ hb,
    Trivialization.continuousLinearMapAt_symmL _ hb] at this

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
  (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
/-- The Gram matrix at a point is positive definite. -/
theorem quadForm_gram_pos (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < quadForm (gram x₀ y₀) v := by
  set w : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm v with hw
  have hcoord : (fun i => w i) = v := by
    funext i
    rw [hw]
    rfl
  have hw0 : w ≠ 0 := by
    intro h
    apply hv
    rw [← hcoord]
    funext i
    simp [h]
  have hL : (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀).symmL ℝ y₀ w
      ≠ 0 := by
    intro h0
    apply hw0
    apply symmL_injective x₀ hy₀
    rw [map_zero]
    exact h0
  rw [← hcoord, ← inner_symmL_eq_quadForm x₀ y₀ w]
  exact real_inner_self_pos.2 hL

/-- The matrix `A₀` normalizing the chart at `x₀`, at the point `y₀` of its domain. -/
noncomputable def A0 (x₀ y₀ : M) : Fin 2 → Fin 2 → ℝ :=
  cholInv (gram x₀ y₀ 0 0) (gram x₀ y₀ 0 1) (gram x₀ y₀ 1 1)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
  (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
theorem gram_det_pos (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    0 < gram x₀ y₀ 0 0 ∧ 0 < gram x₀ y₀ 0 0 * gram x₀ y₀ 1 1 - gram x₀ y₀ 0 1 ^ 2 := by
  have ha : 0 < gram x₀ y₀ 0 0 := by
    have h := quadForm_gram_pos x₀ hy₀ (v := ![1, 0]) (by
      intro h
      have := congrFun h 0
      simp at this)
    simpa [quadForm, Fin.sum_univ_two] using h
  refine ⟨ha, ?_⟩
  have hv : (![-(gram x₀ y₀ 0 1), gram x₀ y₀ 0 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 1
    simp only [Matrix.cons_val_one, Pi.zero_apply] at this
    exact ha.ne' this
  have h := quadForm_gram_pos x₀ hy₀ hv
  have hsym := gram_symm x₀ y₀ 1 0
  simp only [quadForm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h2 : 0 < gram x₀ y₀ 0 0 * (gram x₀ y₀ 0 0 * gram x₀ y₀ 1 1 - gram x₀ y₀ 0 1 ^ 2) := by
    rw [hsym] at h
    nlinarith [h]
  exact (pos_iff_pos_of_mul_pos h2).1 ha

theorem continuousAt_transf (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) (A : Fin 2 → Fin 2 → ℝ) :
    ContinuousAt (fun y : M ↦ transf A (gram x₀ y)) y₀ := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  unfold transf
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => ?_
  exact (tendsto_const_nhds.mul (continuousAt_gram x₀ hy₀ k l)).mul tendsto_const_nhds

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
  (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
/-- In the coordinates given by `A₀`, the Gram matrix at `y₀` is the identity. -/
theorem transf_A0_gram (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    transf (A0 x₀ y₀) (gram x₀ y₀) = one2 := by
  obtain ⟨ha, hd⟩ := gram_det_pos x₀ hy₀
  have hmat : (![![gram x₀ y₀ 0 0, gram x₀ y₀ 0 1], ![gram x₀ y₀ 0 1, gram x₀ y₀ 1 1]] :
      Fin 2 → Fin 2 → ℝ) = gram x₀ y₀ := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [gram_symm x₀ y₀ 1 0]
  have h := cholInv_normalizes ha hd
  rw [hmat] at h
  exact h

/-- **Normalized chart.** Near `y₀`, in the coordinates given by `A₀`, the Riemannian metric is
within a factor `1 ± ε` of the Euclidean one. -/
theorem chart_normalized (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀, ∀ u : Fin 2 → ℝ,
      (1 - ε) * RiemannSharp.sq u ≤ quadForm (transf (A0 x₀ y₀) (gram x₀ y)) u ∧
      quadForm (transf (A0 x₀ y₀) (gram x₀ y)) u ≤ (1 + ε) * RiemannSharp.sq u := by
  exact eventually_quadForm_sandwich (continuousAt_transf x₀ hy₀ (A0 x₀ y₀))
    (transf_A0_gram x₀ hy₀) hε

end Riemann

end RiemannNormal
