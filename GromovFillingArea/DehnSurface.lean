/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.DeltaSurfaceBound

/-!
# Filling a loop of a metric space by surfaces of any genus

`M` is a compact oriented Riemannian surface whose boundary `ι` is a circle of length at most `2π`,
and `f : M → X` is a `1`-Lipschitz map into a metric space with `f ∘ ι = c`.

* `riemannianArea_ge`: if the loop `c` has shortcut factor at least `δ` in `X`, then the area of
  `M` is at least `6.0289 δ²`, for every genus.
* `exists_shortcut`: so one such surface of area less than `6.0289 δ²` gives a shortcut of factor
  `δ` in `c`. For loops of length `ℓ` the constant is `6.0289 / (4π²) ≈ 0.1527` times `ℓ²`.

The filling area conjecture for surfaces predicts `2π` in place of `6.0289`.
-/

@[expose] public section

namespace DehnSurface

open MeasureTheory Set Bundle Manifold RiemannianArea SurfaceOrientation

variable {X : Type*} [MetricSpace X]
  {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] {δ : ℝ} {ι : Circle2Pi → M} {f : M → X}

/-- **Any genus:** a surface mapped into `X` that fills a loop with shortcut factor at least `δ`
has area at least `6.0289 δ²`. -/
theorem riemannianArea_ge (hor : IsOrientable M) (hδ : 0 < δ)
    (hrim : ∀ a b, dist (ι a) (ι b) ≤ dist a b) (hbd : (𝓡∂ 2).boundary M = range ι)
    (hf : LipschitzWith 1 f) (hc : ∀ a b, δ * dist a b ≤ dist (f (ι a)) (f (ι b))) :
    ENNReal.ofReal (δ ^ 2 * 6.0289) ≤ riemannianArea M := by
  refine DeltaSurfaceBound.riemannianArea_ge hor hδ hrim (fun a b => (hc a b).trans ?_) hbd
  simpa using hf.dist_le_mul (ι a) (ι b)

/-- **A cheap surface of any genus gives a shortcut** in the loop that it fills. -/
theorem exists_shortcut (hor : IsOrientable M) (hδ : 0 < δ)
    (hrim : ∀ a b, dist (ι a) (ι b) ≤ dist a b) (hbd : (𝓡∂ 2).boundary M = range ι)
    (hf : LipschitzWith 1 f) (hM : riemannianArea M < ENNReal.ofReal (δ ^ 2 * 6.0289)) :
    ∃ a b, dist (f (ι a)) (f (ι b)) < δ * dist a b := by
  by_contra! H
  exact absurd (riemannianArea_ge hor hδ hrim hbd hf H) (not_le.2 hM)

end DehnSurface
