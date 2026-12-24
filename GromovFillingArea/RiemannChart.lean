/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RiemannSharp
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# The bundle metric in a chart

Let `M` be a `C¹` Riemannian surface with boundary, with the tangent bundle over the model
`𝓡∂ 2` (closed half-plane). The trivialization of the tangent bundle at `x₀` identifies the
fibre `T_y M` with `ℝ²` through the chart. Writing `frame x₀ i y` for the image of the basis
vector `e_i` under the inverse of this identification, the bundle metric in the chart is the
symmetric matrix

  `gram x₀ y i j = ⟪frame x₀ i y, frame x₀ j y⟫`.

This file proves:

* `symmL_eq_mfderiv`: the inverse of the chart derivative at `y` is the trivialization's `symmL`;
* `inner_symmL_eq_quadForm`: the Riemannian norm of `(d φ⁻¹)_y v` is the quadratic form of `gram`;
* `continuousAt_gram`: `gram x₀` is continuous on the chart domain, because the bundle metric
  varies continuously.
-/

@[expose] public section

namespace RiemannChart

open Bundle Manifold Set Filter Topology RiemannSharp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]

/-- The coordinate vector `e_i` transported to the fibre `T_y M` by the trivialization at `x₀`. -/
noncomputable def frame (x₀ : M) (i : Fin 2) (y : M) : TangentSpace (𝓡∂ 2) y :=
  (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀).symmL ℝ y
    (EuclideanSpace.single i 1)

/-- The Riemannian Gram matrix of the chart at `x₀`, at the point `y`. -/
noncomputable def gram (x₀ y : M) : Fin 2 → Fin 2 → ℝ :=
  fun i j => inner ℝ (frame x₀ i y) (frame x₀ j y)

omit [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
/-- The derivative of the inverse chart is the trivialization's `symmL`. -/
theorem symmL_eq_mfderiv {x₀ y : M} (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x₀).source)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) x₀).symm (extChartAt (𝓡∂ 2) x₀ y) v =
      (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀).symmL ℝ y v := by
  rw [TangentBundle.symmL_trivializationAt hy]
  rfl

theorem vec_eq_sum (v : EuclideanSpace ℝ (Fin 2)) :
    v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_two]

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
  (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
/-- The bundle metric in the chart is the quadratic form of `gram`. -/
theorem inner_symmL_eq_quadForm (x₀ y : M) (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ ((trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀).symmL ℝ y v)
      ((trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀).symmL ℝ y v) =
      quadForm (gram x₀ y) (fun i => v i) := by
  set L := (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀).symmL ℝ y
  have hv : ∀ w : EuclideanSpace ℝ (Fin 2), L w = ∑ i, w i • L (EuclideanSpace.single i 1) := by
    intro w
    conv_lhs => rw [vec_eq_sum w]
    rw [map_sum]
    simp only [map_smul]
  rw [hv v]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  unfold quadForm gram frame
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm]
  ring

omit [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
/-- The frame, as a section of the tangent bundle, is continuous on the chart domain at `x₀`. -/
theorem continuousAt_frame (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) (i : Fin 2) :
    ContinuousAt (fun y : M ↦ (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) y (frame x₀ i y) :
      TotalSpace (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)))) y₀ := by
  set e := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀ with he
  have hbase : e.baseSet ∈ 𝓝 y₀ := e.open_baseSet.mem_nhds (by
    rw [he, TangentBundle.trivializationAt_baseSet]
    exact hy₀)
  have hc : ContinuousOn (fun y : M ↦ (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) y
      (e.symm y (EuclideanSpace.single i (1 : ℝ))))) e.baseSet :=
    e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      (fun y hy => ⟨hy, mem_univ _⟩)
  refine (hc.continuousAt hbase).congr ?_
  filter_upwards [hbase] with y hy
  simp only [frame]
  rw [Trivialization.symmL_apply _ hy]

/-- The Gram matrix is continuous on the chart domain. -/
theorem continuousAt_gram (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) (i j : Fin 2) :
    ContinuousAt (fun y : M ↦ gram x₀ y i j) y₀ :=
  ContinuousAt.inner_bundle (continuousAt_frame x₀ hy₀ i) (continuousAt_frame x₀ hy₀ j)

end RiemannChart
