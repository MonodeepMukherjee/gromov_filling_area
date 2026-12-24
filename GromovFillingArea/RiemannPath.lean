/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RiemannDist
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The chart derivative along a path

For a `C¹` path `γ : ℝ → M` and a time `t` where `γ` is differentiable, the derivative of the
chart representative `s ↦ φ (γ s)` at `t` is the chart image of the tangent vector
`mfderiv γ t 1`.
-/

@[expose] public section

namespace RiemannPath

open RiemannChart Bundle Manifold Set Filter Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M]

/-- The derivative of the chart representative of a path is the chart derivative applied to
the tangent vector of the path. -/
theorem deriv_extChartAt_comp (x₀ : M) (γ : ℝ → M) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) γ t)
    (hx : γ t ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    deriv (fun s => extChartAt (𝓡∂ 2) x₀ (γ s)) t =
      RiemannDist.chartVec x₀ (γ t) (mfderiv% γ t 1) := by
  have hφ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (extChartAt (𝓡∂ 2) x₀) (γ t) := mdifferentiableAt_extChartAt hx
  have h1 := mfderiv_comp t hφ hγ
  have h2 : fderiv ℝ (fun s => extChartAt (𝓡∂ 2) x₀ (γ s)) t =
      mfderiv% (extChartAt (𝓡∂ 2) x₀ ∘ γ) t := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← fderiv_apply_one_eq_deriv, h2, h1]
  rfl

end RiemannPath
