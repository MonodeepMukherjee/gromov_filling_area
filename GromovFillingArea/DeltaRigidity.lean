/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.DeltaSurfaceBound
public import GromovFillingArea.BoundedCurvatureCollapse

/-!
# Quantitative no-go statements for low-area `δ`-fillings

This file combines two existing results:

* `DeltaSurfaceBound.riemannianArea_ge`: every compact orientable surface with a `δ`-Lipschitz
  rim has area at least `6.0289 δ²`.
* `BoundedCurvatureCollapse.area_ge_of_curvature_ge`: Gauss-Bonnet with curvature at least `-lam`
  gives `2π(2g - 1) + k ≤ lam · Area`.

From these we prove:

* `threshold_le_of_area_le`: if `Area ≤ (2π + ε) δ²`, then `6.0289 ≤ 2π + ε`.
  So no threshold
  below `6.0289 δ²` can be reached by a `δ`-filling surface.
* `genus_price_le_of_area_le`: under a curvature lower bound and Gauss-Bonnet, a near-threshold
  area forces `2π(2g - 1) + k ≤ lam (2π + ε) δ²`.

Nothing here proves Gromov's conjecture. The curvature bound, Gauss-Bonnet identity and
integrability are hypotheses. The file does not use the `ShortLoop` or `StabilityOptimal`
results: their hypotheses (local CAT(1), nullhomotopic short loops, profile closeness)
are not connected to a
`δ`-filling here.
-/

@[expose] public section

open MeasureTheory Set Bundle Manifold RiemannianArea SurfaceOrientation
open scoped ENNReal

namespace DeltaRigidity

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

/-- **Threshold no-go.** If an orientable compact surface with a `δ`-Lipschitz rim has Riemannian
area at most `(2π + ε) δ²`, then `6.0289 ≤ 2π + ε`. Equivalently `ε ≥ 6.0289 - 2π`. -/
theorem threshold_le_of_area_le {δ : ℝ} {ι : Circle2Pi → M} {ε : ℝ}
    (hor : IsOrientable M) (hδ : 0 < δ)
    (h1 : ∀ a b, dist (ι a) (ι b) ≤ dist a b)
    (h2 : ∀ a b, δ * dist a b ≤ dist (ι a) (ι b))
    (hbd : (𝓡∂ 2).boundary M = range ι)
    (hA : riemannianArea M ≤ ENNReal.ofReal ((2 * Real.pi + ε) * δ ^ 2)) :
    6.0289 ≤ 2 * Real.pi + ε := by
  have hlow := DeltaSurfaceBound.riemannianArea_ge hor hδ h1 h2 hbd
  have hle := hlow.trans hA
  have hp : 0 < δ ^ 2 := by positivity
  rcases ENNReal.ofReal_le_ofReal_iff'.1 hle with h | h
  · have h3 : δ ^ 2 * 6.0289 ≤ δ ^ 2 * (2 * Real.pi + ε) := by
      linarith [mul_comm (2 * Real.pi + ε) (δ ^ 2)]
    exact le_of_mul_le_mul_left h3 hp
  · nlinarith [hp]

end DeltaRigidity

/-- **Genus price under a near-threshold area.** If `K ≥ -lam` almost everywhere, Gauss-Bonnet
holds for genus `g` with boundary term `k`, and the measure of the surface is at most
`(2π + ε) δ²`, then `2π(2g - 1) + k ≤ lam (2π + ε) δ²`. -/
theorem DeltaRigidity.genus_price_le_of_area_le {N : Type*} [MeasurableSpace N] (μ : Measure N)
    [IsFiniteMeasure μ] {K : N → ℝ} (hK : Integrable K μ) {lam k ε δ : ℝ} {g : ℕ}
    (h0 : 0 < lam) (hlam : ∀ᵐ x ∂μ, -lam ≤ K x)
    (gaussBonnet : ∫ x, K x ∂μ + k = 2 * Real.pi * (1 - 2 * g))
    (hA : μ.real univ ≤ (2 * Real.pi + ε) * δ ^ 2) :
    2 * Real.pi * (2 * g - 1) + k ≤ lam * ((2 * Real.pi + ε) * δ ^ 2) := by
  have h := BoundedCurvatureCollapse.area_ge_of_curvature_ge (k := k) (g := g) μ hK hlam
    gaussBonnet
  exact h.trans (mul_le_mul_of_nonneg_left hA h0.le)

#print axioms DeltaRigidity.threshold_le_of_area_le
#print axioms DeltaRigidity.genus_price_le_of_area_le
