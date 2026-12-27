/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CompactSurface
public import GromovFillingArea.GimbalLock

/-!
# Surfaces in `SU(2)` that need not be orientable

`SU2Filling`, `SU2AreaBound` and `GimbalLock` prove their results for compact orientable Riemannian
surfaces. Orientability was only used to show that the boundary circle is not a retract.
`CompactSurface.no_retraction` shows this for every compact surface, so here the same results are
stated for all compact `C¹` surfaces with a continuous Riemannian metric whose boundary is an
isometric copy of the circle of length `2π`, orientable or not.
-/

@[expose] public section

namespace CompactSurfaceSU2

open Set MeasureTheory LeftInvariantSU2 LeftInvariantSU2.SU2 SU2Filling SU2AreaBound RiemannArea
open scoped ENNReal NNReal Manifold Quaternion Bundle

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] {ι : Circle2Pi → M} {A : V3 ≃L[ℝ] V3} {e₁ e₂ : ℍ}

/-- **Gromov's bound inside `SU(2)`, orientable or not.** If `f : M → SU(2)` does not increase
distances and takes the boundary to a great circle that `SU(2)` does not shorten, then the area of
`M` is at least `2π`. -/
theorem eight_le_muH_of_great_circle (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι)
    {f : M → SU2 A} (hf : LipschitzWith 1 f) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h : inner ℝ e₁ e₂ = 0)
    (hc : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hd : ∀ θ φ, dist θ φ ≤ dist (f (ι θ)) (f (ι φ))) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  refine (eight_le_muH_range_of_great_circle h₁ h₂ h hc hd hf.continuous ι (fun _ => rfl)
    (CompactSurface.no_retraction hι.rimBiLip hbd)).trans ?_
  rw [← image_univ]
  simpa using hf.hausdorffMeasure_image_le (d := 2) zero_le_two univ

variable {l : Fin 3 → ℝ} {hl : ∀ i, 0 < l i}

/-- **The area bound `2π min (l i * l j)`, orientable or not,** for surfaces that map to `SU(2)`
with a squashed metric without increasing distances and with a great circle as boundary. -/
theorem ofReal_min_le_muH (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι) (h₁ : ‖e₁‖ = 1)
    (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0) {f : M → SU2 (squash l hl)} (hf : LipschitzWith 1 f)
    (hc : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂) :
    ENNReal.ofReal (8 * min (l 0 * l 1) (min (l 0 * l 2) (l 1 * l 2))) ≤
      μH[2] (univ : Set M) :=
  ofReal_le_muH_of_lipschitz min_mul_norm_cross_le h₁ h₂ h hf ι hc
    (CompactSurface.no_retraction hι.rimBiLip hbd)

/-- **Gromov's bound for `l i * l j ≥ 1`, orientable or not.** The great circle may have shortcuts
in `SU(2)`. -/
theorem eight_le_muH (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι)
    (hl1 : ∀ i j, i ≠ j → 1 ≤ l i * l j) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0)
    {f : M → SU2 (squash l hl)} (hf : LipschitzWith 1 f)
    (hc : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  simpa using ofReal_le_muH_of_lipschitz
    ((forall_mul_norm_cross_le_squash_iff zero_le_one).2 hl1) h₁ h₂ h hf ι hc
    (CompactSurface.no_retraction hι.rimBiLip hbd)

variable {β₀ : ℝ}

/-- **Every filling crosses gimbal lock, orientable or not.** If `f : M → SU(2)` is continuous with
the loop `α ↦ (α, β₀, 0)` as boundary values, then `f M` meets both circles `β = 0` and `β = π`. -/
theorem crosses_gimbal_lock (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι)
    {f : M → SU2 A} (hf : Continuous f)
    (hc : ∀ t : ℝ, f (ι (t : Circle2Pi)) = euler (2 * t) β₀ 0) :
    (∃ s α γ, f s = euler α 0 γ) ∧ ∃ s α γ, f s = euler α Real.pi γ :=
  GimbalLock.crosses_gimbal_lock hf (fun t => by rw [hc, GimbalLock.val_euler_two_mul])
    (CompactSurface.no_retraction hι.rimBiLip hbd)

/-- **No Euler chart covers a filling, orientable or not,** whatever the axes. -/
theorem not_range_subset_image_euler (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι)
    {f : M → SU2 A} (hf : Continuous f)
    (hc : ∀ t : ℝ, f (ι (t : Circle2Pi)) = euler (2 * t) β₀ 0) (p q : SU2 A)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hinj : InjOn (fun a : ℝ × ℝ × ℝ => (euler a.1 a.2.1 a.2.2 : SU2 A)) U) :
    ¬ range f ⊆ (fun a : ℝ × ℝ × ℝ => p * euler a.1 a.2.1 a.2.2 * q) '' U :=
  GimbalLock.not_range_subset_image_euler p q hf
    (fun t => by rw [hc, GimbalLock.val_euler_two_mul])
    (CompactSurface.no_retraction hι.rimBiLip hbd) hU hinj

end CompactSurfaceSU2

end
