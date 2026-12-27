/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CompactSurfaceSU2
public import GromovFillingArea.SU2Filling

/-!
# Surfaces filling a great circle of the round `SU(2)`

In the round metric every great circle keeps its distances (`SU2Filling.angle_greatCircle`). So the
distance hypothesis of `CompactSurfaceSU2.eight_le_muH_of_great_circle` is automatic, and the bound
needs no condition on the filling map: every compact `C¹` surface, orientable or not, whose
boundary is an isometric circle of length `2π`, and which maps to the round `SU(2)` without
increasing distances with boundary a great circle, has area at least `2π`.
-/

@[expose] public section

noncomputable section

namespace RoundSurfaceSU2

open Set MeasureTheory LeftInvariantSU2 LeftInvariantSU2.SU2 SU2Filling RiemannArea
open scoped ENNReal NNReal Manifold Quaternion Bundle

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] {ι : Circle2Pi → M}

/-- **Every great circle of the round `SU(2)` fills with area at least `2π`, in every genus.** The
map `f` need not satisfy any condition on distances along the boundary. -/
theorem eight_le_muH_of_round_great_circle (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι)
    {x : Round} {u : V3} (hu : ‖u‖ = 1) {f : M → Round} (hf : LipschitzWith 1 f)
    (hbdf : ∀ θ, f (ι θ) = greatCircle x hu θ) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  refine (eight_le_muH_range_round hu hf.continuous ι hbdf
    (CompactSurface.no_retraction hι.rimBiLip hbd)).trans ?_
  rw [← image_univ]
  simpa using hf.hausdorffMeasure_image_le (d := 2) zero_le_two univ

end RoundSurfaceSU2

end

end
