/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ChartIndependentArea
public import GromovFillingArea.CompactSurfaceSU2
public import GromovFillingArea.RiemannianSurfaceFilling

/-!
# Filling bounds in terms of Riemannian area

`riemannianArea M` is the area of a compact `C¹` Riemannian surface, the integral of the density
`√(det Gram)` over a partition of `M` into chart pieces. It does not depend on the partition or
the charts (`tsum_eq_riemannianArea`) and equals `(π / 4) μH[2]` (`riemannianArea_eq`).

* `eight_le_muH_iff`: `8 ≤ μH[2]` says exactly that the area is at least `2π`, so Gromov's bound
  for `μH[2]` is his bound for the area.
* `pi_cube_div_six_le`: **every** compact `C¹` Riemannian surface, of any genus, orientable or not,
  whose boundary is an isometric circle of length `2π` has area at least `π³ / 6 ≈ 5.17`.
* `two_pi_le_of_great_circle`: Gromov's sharp bound `2π` for the area inside `SU(2)`.
* `riemannianArea_mobiusBand`: the flat Möbius band has area `π²`.
-/

@[expose] public section

namespace RiemannianArea

open RiemannArea ChartIndependentArea Bundle Manifold Set MeasureTheory
open LeftInvariantSU2 LeftInvariantSU2.SU2
open scoped ENNReal NNReal Quaternion

theorem le_muH_iff {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {a : ℝ} :
    ENNReal.ofReal (4 / Real.pi * a) ≤ μH[2] (univ : Set X) ↔
      ENNReal.ofReal a ≤ ENNReal.ofReal (Real.pi / 4) * μH[2] (univ : Set X) := by
  have h1 := RiemannAreaIntegral.pi_div_four_mul
  rw [ENNReal.ofReal_mul (by positivity)]
  constructor <;> intro h
  · calc ENNReal.ofReal a = ENNReal.ofReal (Real.pi / 4) *
          (ENNReal.ofReal (4 / Real.pi) * ENNReal.ofReal a) := by rw [← mul_assoc, h1, one_mul]
      _ ≤ _ := by gcongr
  · calc _ ≤ ENNReal.ofReal (4 / Real.pi) *
          (ENNReal.ofReal (Real.pi / 4) * μH[2] (univ : Set X)) := by gcongr
      _ = _ := by rw [← mul_assoc, mul_comm (ENNReal.ofReal (4 / Real.pi)), h1, one_mul]

section Def

variable (M : Type*) [EMetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]

/-- **The Riemannian area** of a compact surface: the integral of `√(det Gram)` over the pieces of
some finite partition into measurable subsets of charts. -/
noncomputable def riemannianArea : ℝ≥0∞ :=
  let h := RiemannAreaIntegral.exists_chart_partition (M := M)
  ∑ k, ∫⁻ x in coords (chartAt (EuclideanHalfSpace 2) (h.choose_spec.choose k))
      (h.choose_spec.choose_spec.choose k),
    ENNReal.ofReal (chartDens (chartAt (EuclideanHalfSpace 2) (h.choose_spec.choose k)) x)

variable [IsManifold (𝓡∂ 2) 1 M]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

/-- The Riemannian area is `(π / 4) μH[2]`. -/
theorem riemannianArea_eq :
    riemannianArea M = ENNReal.ofReal (Real.pi / 4) * μH[2] (univ : Set M) := by
  have h := RiemannAreaIntegral.exists_chart_partition (M := M)
  obtain ⟨hA, hAz, hd, hU⟩ := h.choose_spec.choose_spec.choose_spec
  rw [← tsum_lintegral_chartDens (fun k => IsManifold.chart_mem_maximalAtlas
    (h.choose_spec.choose k)) hA (fun k => (hAz k).trans_eq (extChartAt_source _ _)) hd hU,
    tsum_fintype]
  rfl

variable {M}

/-- The Riemannian area can be computed with any countable partition and any `C¹` charts. -/
theorem tsum_eq_riemannianArea {κ : Type*} [Countable κ]
    {e : κ → OpenPartialHomeomorph M (EuclideanHalfSpace 2)} {A : κ → Set M}
    (he : ∀ k, e k ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M) (hA : ∀ k, MeasurableSet (A k))
    (hAe : ∀ k, A k ⊆ (e k).source) (hd : Pairwise (Function.onFun Disjoint A))
    (hU : ⋃ k, A k = univ) :
    ∑' k, ∫⁻ x in coords (e k) (A k), ENNReal.ofReal (chartDens (e k) x) = riemannianArea M :=
  (tsum_lintegral_chartDens he hA hAe hd hU).trans (riemannianArea_eq M).symm

/-- `8 ≤ μH[2]` is the same as area at least `2π`. -/
theorem eight_le_muH_iff : (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) ↔
    ENNReal.ofReal (2 * Real.pi) ≤ riemannianArea M := by
  rw [riemannianArea_eq, ← le_muH_iff,
    show 4 / Real.pi * (2 * Real.pi) = 8 by field_simp; norm_num]
  simp

end Def

section Bounds

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] {ι : Circle2Pi → M}

/-- **An area bound for every genus, orientable or not.** A compact `C¹` Riemannian surface whose
boundary is an isometric circle of length `2π` has area at least `π³ / 6`, which is `82%` of the
conjectured `2π`. -/
theorem pi_cube_div_six_le (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι) :
    ENNReal.ofReal (Real.pi ^ 3 / 6) ≤ riemannianArea M := by
  rw [riemannianArea_eq, ← le_muH_iff,
    show 4 / Real.pi * (Real.pi ^ 3 / 6) = 2 * Real.pi ^ 2 / 3 by field_simp; norm_num]
  exact RiemannianSurfaceFilling.gromov_two_pi_sq_div_three
    (CompactSurface.isometricFilling hι hbd)

/-- **Gromov's sharp area bound inside `SU(2)`,** orientable or not. -/
theorem two_pi_le_of_great_circle {A : V3 ≃L[ℝ] V3} {e₁ e₂ : ℍ} (hι : Isometry ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) {f : M → SU2 A} (hf : LipschitzWith 1 f)
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0)
    (hc : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hd : ∀ θ φ, dist θ φ ≤ dist (f (ι θ)) (f (ι φ))) :
    ENNReal.ofReal (2 * Real.pi) ≤ riemannianArea M :=
  eight_le_muH_iff.1 (CompactSurfaceSU2.eight_le_muH_of_great_circle hι hbd hf h₁ h₂ h hc hd)

end Bounds

/-- The flat Möbius band has area `π²`. -/
theorem riemannianArea_mobiusBand :
    riemannianArea MobiusBand.Band = ENNReal.ofReal (Real.pi ^ 2) :=
  (riemannianArea_eq _).trans MobiusBand.area_eq

end RiemannianArea

end
