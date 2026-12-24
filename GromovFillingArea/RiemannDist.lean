/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RiemannNormal

/-!
# Distance comparison in a normalized chart

Let `A₀` be the normalizing matrix of `RiemannNormal` and `B₀ = A₀⁻¹` (explicit). The normalized
coordinates of a tangent vector `v ∈ T_y M` are `z = B₀ (d φ_y v)`. Near `x₀`, the Riemannian
norm of `v` is at least `√(1 - ε) |z|` (`norm_ge_normalized`). This module starts the
distance comparison from this pointwise bound.
-/

@[expose] public section

namespace RiemannDist

open RiemannSharp RiemannChart RiemannNormal Bundle Manifold Set Filter Topology

/-- The inverse of `cholInvPR a b p r`, i.e. `[[p, b/p], [0, r]]`. -/
noncomputable def cholBPR (b p r : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![p, b / p], ![0, r]]

theorem lin_cholInvPR_cholBPR {a b p r : ℝ} (hp0 : p ≠ 0) (hr0 : r ≠ 0)
    (hp : p ^ 2 = a) (u : Fin 2 → ℝ) :
    lin (cholInvPR a b p r) (lin (cholBPR b p r) u) = u := by
  subst hp
  funext k
  fin_cases k <;> first
    | (simp [lin, cholInvPR, cholBPR, Fin.sum_univ_two]; done)
    | (simp [lin, cholInvPR, cholBPR, Fin.sum_univ_two]; field_simp; done)
    | (simp [lin, cholInvPR, cholBPR, Fin.sum_univ_two]; field_simp; ring)

/-- The explicit inverse `B₀` of `A₀`. -/
noncomputable def Bmat {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    (x₀ y₀ : M) : Fin 2 → Fin 2 → ℝ :=
  cholBPR (gram x₀ y₀ 0 1)
    (Real.sqrt (gram x₀ y₀ 0 0))
    (Real.sqrt ((gram x₀ y₀ 0 0 * gram x₀ y₀ 1 1 - gram x₀ y₀ 0 1 ^ 2) / gram x₀ y₀ 0 0))

section Riemann

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]

/-- The coordinate vector of `v ∈ T_y M` in the chart at `x₀`. -/
noncomputable def chartVec (x₀ y : M) (v : TangentSpace (𝓡∂ 2) y) : EuclideanSpace ℝ (Fin 2) :=
  mfderiv% (extChartAt (𝓡∂ 2) x₀) y v

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
  (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
theorem lin_A0_Bmat (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) (u : Fin 2 → ℝ) :
    lin (A0 x₀ y₀) (lin (Bmat x₀ y₀) u) = u := by
  obtain ⟨ha, hd⟩ := gram_det_pos x₀ hy₀
  exact lin_cholInvPR_cholBPR (Real.sqrt_pos.2 ha).ne' (Real.sqrt_pos.2 (div_pos hd ha)).ne'
    (Real.sq_sqrt ha.le) u

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
  (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
/-- **Pointwise comparison.** In the normalized coordinates `z = B₀ (dφ_y v)` of a tangent vector
`v` at a point `y` where the normalization sandwich holds, `‖v‖ ≥ √(1-ε) |z|`. -/
theorem norm_ge_normalized (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source)
    (y : M) (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x₀).source)
    {ε : ℝ} (hε1 : ε < 1)
    (hsand : ∀ u : Fin 2 → ℝ, (1 - ε) * RiemannSharp.sq u ≤
        quadForm (transf (A0 x₀ y₀) (gram x₀ y)) u ∧
      quadForm (transf (A0 x₀ y₀) (gram x₀ y)) u ≤ (1 + ε) * RiemannSharp.sq u)
    (v : TangentSpace (𝓡∂ 2) y) :
    Real.sqrt (1 - ε) * Real.sqrt (RiemannSharp.sq
        (lin (Bmat x₀ y₀) (fun i => chartVec x₀ y v i))) ≤ ‖v‖ := by
  set w := chartVec x₀ y v with hw
  have hb : y ∈
      (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hy
  have hcl :
      (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀).continuousLinearMapAt
        ℝ y = mfderiv% (extChartAt (𝓡∂ 2) x₀) y :=
    TangentBundle.continuousLinearMapAt_trivializationAt hy
  have hvw : v = (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀).symmL
      ℝ y w := by
    rw [hw, chartVec, ← hcl]
    exact (Trivialization.symmL_continuousLinearMapAt _ hb v).symm
  have hnorm : ‖v‖ ^ 2 = quadForm (gram x₀ y) (fun i => w i) := by
    rw [← inner_symmL_eq_quadForm x₀ y w, ← hvw, real_inner_self_eq_norm_sq]
  set z := lin (Bmat x₀ y₀) (fun i => w i) with hz
  have hAz : lin (A0 x₀ y₀) z = fun i => w i := lin_A0_Bmat x₀ hy₀ _
  have key : (1 - ε) * RiemannSharp.sq z ≤ quadForm (gram x₀ y) (fun i => w i) := by
    have := (hsand z).1
    rw [quadForm_transf, hAz] at this
    exact this
  have hn : 0 ≤ ‖v‖ := norm_nonneg _
  calc Real.sqrt (1 - ε) * Real.sqrt (RiemannSharp.sq z)
      = Real.sqrt ((1 - ε) * RiemannSharp.sq z) := (Real.sqrt_mul (by linarith) _).symm
    _ ≤ Real.sqrt (‖v‖ ^ 2) := Real.sqrt_le_sqrt (by rw [hnorm]; exact key)
    _ = ‖v‖ := Real.sqrt_sq hn

end Riemann

end RiemannDist
