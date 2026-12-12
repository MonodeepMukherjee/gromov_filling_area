/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnFilling
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# From fibre width to area: the coarea step

* `ofReal_dist_le_hausdorffMeasure_one`: a preconnected set containing `x, y` has
  `dist x y ≤ μH[1] S`. (Project `S` by the `1`-Lipschitz `dist x ·`: the image is an
  interval containing `[0, dist x y]`, and `μH[1] = volume` on `ℝ`.)
* `lintegral_le_of_connected_fibre_pieces`: **width-based coarea bound.** If, for every level
  `t ∈ s`, the fibre `f ⁻¹' {t}` contains a preconnected piece joining two points at distance
  `≥ ℓ t`, and the coarea (Eilenberg) inequality `∫⁻ t in s, μH[1] (f ⁻¹' {t}) ≤ C · μH[2] M`
  holds, then `∫⁻ t in s, ℓ t ≤ C · μH[2] M`.
* `ofReal_pi_le_hausdorffMeasure_one_of_antipodal_piece`: in a filling, a preconnected set
  through an antipodal boundary pair (such as the connected piece of the fibre provided by
  `UrysohnFilling.exists_antipodal_eq`, when it exists) has `μH[1] ≥ π`.

## Hypotheses that remain hypotheses

* The coarea inequality is not in Mathlib; it enters as `hcoarea`, exactly as in
  `SliceCoareaBound`.
* Connectedness of fibre pieces is a topological input (for disks it follows from
  separation/unicoherence arguments that are not formalized). `DiscreteCoarea` proves the
  discrete analogue unconditionally.
-/

open Set MeasureTheory Metric
open scoped ENNReal

@[expose] public section

noncomputable section

namespace UrysohnCoarea

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Connected sets are at least as long as they are wide.** -/
theorem ofReal_dist_le_hausdorffMeasure_one {S : Set M} (hS : IsPreconnected S) {x y : M}
    (hx : x ∈ S) (hy : y ∈ S) : ENNReal.ofReal (dist x y) ≤ μH[1] S := by
  have hg : LipschitzWith 1 (dist x) := LipschitzWith.dist_right x
  have hIcc : Icc (dist x x) (dist x y) ⊆ dist x '' S :=
    (hS.image _ hg.continuous.continuousOn).Icc_subset (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy)
  calc ENNReal.ofReal (dist x y) = volume (Icc (dist x x) (dist x y)) := by
        rw [Real.volume_Icc, dist_self, sub_zero]
    _ ≤ volume (dist x '' S) := measure_mono hIcc
    _ = μH[1] (dist x '' S) := by rw [hausdorffMeasure_real]
    _ ≤ ((1 : NNReal) : ℝ≥0∞) ^ (1 : ℝ) * μH[1] S := hg.hausdorffMeasure_image_le zero_le_one S
    _ = μH[1] S := by simp

/-- A fibre piece bound: if `S ⊆ f ⁻¹' {t}` is preconnected and contains `x, y`, then
`dist x y ≤ μH[1] (f ⁻¹' {t})`. -/
theorem ofReal_dist_le_hausdorffMeasure_fibre {Y : Type*} {f : M → Y} {t : Y} {S : Set M}
    (hSf : S ⊆ f ⁻¹' {t}) (hS : IsPreconnected S) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    ENNReal.ofReal (dist x y) ≤ μH[1] (f ⁻¹' {t}) :=
  (ofReal_dist_le_hausdorffMeasure_one hS hx hy).trans (measure_mono hSf)

/-- **Width-based coarea bound.** -/
theorem lintegral_le_of_connected_fibre_pieces (f : M → ℝ) (ℓ : ℝ → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s)
    (hpiece : ∀ t ∈ s, ∃ S ⊆ f ⁻¹' {t}, IsPreconnected S ∧
      ∃ x ∈ S, ∃ y ∈ S, ℓ t ≤ dist x y)
    {C : ℝ≥0∞} (hcoarea : ∫⁻ t in s, μH[1] (f ⁻¹' {t}) ≤ C * μH[2] (univ : Set M)) :
    ∫⁻ t in s, ENNReal.ofReal (ℓ t) ≤ C * μH[2] (univ : Set M) := by
  refine le_trans (setLIntegral_mono' hs fun t ht => ?_) hcoarea
  obtain ⟨S, hSf, hS, x, hx, y, hy, hℓ⟩ := hpiece t ht
  exact (ENNReal.ofReal_le_ofReal hℓ).trans (ofReal_dist_le_hausdorffMeasure_fibre hSf hS hx hy)

/-- In a filling, a preconnected set through an antipodal boundary pair has `μH[1] ≥ π`. -/
theorem ofReal_pi_le_hausdorffMeasure_one_of_antipodal_piece [CompactSpace M]
    (F : IsometricFilling M) {S : Set M} (hS : IsPreconnected S) {θ : Circle2Pi}
    (h1 : F.ι θ ∈ S) (h2 : F.ι (θ + (Real.pi : Circle2Pi)) ∈ S) :
    ENNReal.ofReal Real.pi ≤ μH[1] S := by
  have h := ofReal_dist_le_hausdorffMeasure_one hS h1 h2
  rwa [F.isometry_ι.dist_eq, circle2Pi_dist_add_pi] at h

end UrysohnCoarea

end

end
