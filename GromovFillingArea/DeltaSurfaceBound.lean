/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CompactSurface
public import GromovFillingArea.DeltaLipschitzFilling
public import GromovFillingArea.Petrie21Bound

/-!
# `δ`-Lipschitz fillings by surfaces: `6.0289 δ²`

`M` is a compact `C¹` surface with a continuous Riemannian metric. Its boundary is a circle `ι` of
length at most `2π` that may have shortcuts, but `δ * dist a b ≤ dist (ι a) (ι b)`.

* `isDeltaFilling`: the boundary is not a retract of `M`, so `M` is a `δ`-Lipschitz filling. This
  holds for every genus, orientable or not.
* `riemannianArea_ge_pi_cube`: the area is at least `π³/6 * δ² ≈ 5.1677 δ²`.
* `riemannianArea_ge`: if `M` is orientable, the area is at least `6.0289 δ²`.

No surface is glued. The profile map of `DeltaLipschitzFilling` is `δ⁻¹`-Lipschitz and makes the
rim an isometric circle, so `Petrie21Bound.filling_area_ge_of_map` applies to it.
-/

@[expose] public section

namespace DeltaSurfaceBound

open MeasureTheory Set TorusAnchors DeltaLipschitzFilling Bundle Manifold RiemannianArea
  SurfaceOrientation
open scoped ENNReal NNReal

section Rim

variable {M : Type*} [MetricSpace M] {δ : ℝ} {ι : Circle2Pi → M}

/-- A rim whose shortcuts save at most the factor `δ` is bi-Lipschitz. -/
theorem rimBiLip (hδ : 0 < δ) (h1 : ∀ a b, dist (ι a) (ι b) ≤ dist a b)
    (h2 : ∀ a b, δ * dist a b ≤ dist (ι a) (ι b)) : RimBiLip ι := by
  refine ⟨h1, Real.toNNReal δ⁻¹, fun a b => ?_⟩
  rw [Real.coe_toNNReal _ (inv_pos.2 hδ).le, inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]
  exact h2 a b

end Rim

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] {δ : ℝ} {ι : Circle2Pi → M}

/-- **A compact surface with a `δ`-Lipschitz rim is a `δ`-Lipschitz filling.** The surface may be
non-orientable and may have any genus. -/
theorem isDeltaFilling (hδ : 0 < δ) (h1 : ∀ a b, dist (ι a) (ι b) ≤ dist a b)
    (h2 : ∀ a b, δ * dist a b ≤ dist (ι a) (ι b)) (hbd : (𝓡∂ 2).boundary M = range ι) :
    IsDeltaFilling δ ι :=
  ⟨h1, h2, CompactSurface.no_retraction (rimBiLip hδ h1 h2) hbd⟩

/-- **`π³/6 * δ²` for every compact surface**, orientable or not. -/
theorem riemannianArea_ge_pi_cube (hδ : 0 < δ) (h1 : ∀ a b, dist (ι a) (ι b) ≤ dist a b)
    (h2 : ∀ a b, δ * dist a b ≤ dist (ι a) (ι b)) (hbd : (𝓡∂ 2).boundary M = range ι) :
    ENNReal.ofReal (δ ^ 2 * (Real.pi ^ 3 / 6)) ≤ riemannianArea M :=
  pi_cube_div_six_le hδ (isDeltaFilling hδ h1 h2 hbd)

/-- **`6.0289 δ²` for every compact orientable surface**, for the Hausdorff measure. -/
theorem muH_ge (hor : IsOrientable M) (hδ : 0 < δ) (h1 : ∀ a b, dist (ι a) (ι b) ≤ dist a b)
    (h2 : ∀ a b, δ * dist a b ≤ dist (ι a) (ι b)) (hbd : (𝓡∂ 2).boundary M = range ι) :
    ENNReal.ofReal (δ ^ 2 * (4 / Real.pi * 6.0289)) ≤ μH[2] (univ : Set M) := by
  have hi : 0 < δ⁻¹ := inv_pos.2 hδ
  have h := Petrie21Bound.filling_area_ge_of_map hor (rimBiLip hδ h1 h2) hbd
    (Real.toNNReal_pos.2 hi) (lipschitzWith_profile (ι := ι) hδ)
    (Isometry.of_dist_eq fun b c => dist_profile_rim hδ h2 b c)
  rw [Real.coe_toNNReal _ hi.le] at h
  rw [ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ENNReal.ofReal (δ ^ 2) * (ENNReal.ofReal (δ⁻¹ ^ 2) * μH[2] (univ : Set M)) := by gcongr
    _ = μH[2] (univ : Set M) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hδ.ne',
        one_pow, ENNReal.ofReal_one, one_mul]

/-- **`6.0289 δ²` for every compact orientable surface.** Gromov's conjecture for surfaces predicts
`2π δ² ≈ 6.2832 δ²`. -/
theorem riemannianArea_ge (hor : IsOrientable M) (hδ : 0 < δ)
    (h1 : ∀ a b, dist (ι a) (ι b) ≤ dist a b) (h2 : ∀ a b, δ * dist a b ≤ dist (ι a) (ι b))
    (hbd : (𝓡∂ 2).boundary M = range ι) :
    ENNReal.ofReal (δ ^ 2 * 6.0289) ≤ riemannianArea M := by
  rw [riemannianArea_eq, ← le_muH_iff,
    show 4 / Real.pi * (δ ^ 2 * 6.0289) = δ ^ 2 * (4 / Real.pi * 6.0289) by ring]
  exact muH_ge hor hδ h1 h2 hbd

end DeltaSurfaceBound
