/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PuFullDiskBound
public import GromovFillingArea.FundamentalDiskBound

/-!
# Bridging Riemannian `2π` to `8 ≤ μH[2]`

Mathlib's `μH[2]` is unnormalized. On the sup-norm plane `Fin 2 → ℝ` it equals Lebesgue
measure (`hausdorffMeasure_pi_real`); on Euclidean `ℂ` it is classically `(4/π) · volume`.
The inequality `(4/π) · volume ≤ μH[2]` on `ℂ` is the **planar isodiametric inequality**
(`volume s ≤ (π/4) diam(s)²`), which Mathlib does not yet contain. It is therefore isolated
here as the explicit proposition `PlanarIsodiametricInequality`, not assumed as an axiom.

1. `muH_ge_eight_of_riemannian_area_ge_two_pi`: assuming `PlanarIsodiametricInequality`, a
   `1`-Lipschitz map `φ : M → ℂ` whose image has Lebesgue area `≥ 2π` gives `8 ≤ μH[2] univ`.
2. `muH_ge_eight_of_sup_plane_area_ge_eight`: unconditionally, a `1`-Lipschitz map into the
   sup-norm plane whose image has area `≥ 8` gives `8 ≤ μH[2] univ`.
3. `conformal_disk_muH_ge_eight`: under the radial tail-inradius condition of
   `PuFullDiskBound`, `8 ≤ (4/π) · Area(lam)`. This is a statement about the real number
   `Area(lam)`; turning it into `8 ≤ μH[2]` of a metric space needs (1) and a chart.
-/

open MeasureTheory Metric Set

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The planar isodiametric inequality in Mathlib's units: `(4/π) · volume s ≤ μH[2] s` for
every `s ⊆ ℂ`. True classically; not (yet) in Mathlib, so it is a hypothesis below. -/
def PlanarIsodiametricInequality : Prop :=
  ∀ s : Set ℂ, ENNReal.ofReal (4 / Real.pi) * volume s ≤
    MeasureTheory.Measure.hausdorffMeasure 2 s

/-- `8 = (4/π) · 2π` in `ℝ≥0∞`. -/
theorem eight_eq_four_div_pi_mul_two_pi :
    (8 : ENNReal) = ENNReal.ofReal (4 / Real.pi) * ENNReal.ofReal (2 * Real.pi) := by
  have hπ := Real.pi_pos
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [show 4 / Real.pi * (2 * Real.pi) = (8 : ℝ) by field_simp; ring]
  simp

/-- `μH[2]` of the image of a `1`-Lipschitz map is at most `μH[2] univ`. -/
theorem hausdorffMeasure_range_le_of_lipschitz {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (φ : M → X) (hφ : LipschitzWith 1 φ) :
    MeasureTheory.Measure.hausdorffMeasure 2 (range φ) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  rw [← image_univ]
  simpa using hφ.hausdorffMeasure_image_le (d := 2) (by norm_num) univ

/-- **Theorem 1 (Riemannian `2π` ⇒ `8 ≤ μH[2]`, given the isodiametric inequality):** if
`φ : M → ℂ` is `1`-Lipschitz and its image has Lebesgue area at least `2π`, then
`8 ≤ μH[2] univ`. -/
theorem muH_ge_eight_of_riemannian_area_ge_two_pi (h_iso : PlanarIsodiametricInequality)
    (φ : M → ℂ) (hφ : LipschitzWith 1 φ)
    (h_area : ENNReal.ofReal (2 * Real.pi) ≤ volume (range φ)) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  calc (8 : ENNReal)
      = ENNReal.ofReal (4 / Real.pi) * ENNReal.ofReal (2 * Real.pi) :=
        eight_eq_four_div_pi_mul_two_pi
    _ ≤ ENNReal.ofReal (4 / Real.pi) * volume (range φ) := by gcongr
    _ ≤ MeasureTheory.Measure.hausdorffMeasure 2 (range φ) := h_iso _
    _ ≤ _ := hausdorffMeasure_range_le_of_lipschitz φ hφ

/-- **Theorem 1' (Unconditional sup-plane version):** if `φ : M → (Fin 2 → ℝ)` is
`1`-Lipschitz for the sup metric and its image has Lebesgue area at least `8`, then
`8 ≤ μH[2] univ`. (On the sup-norm plane `μH[2] = volume`, so no `4/π` factor appears.) -/
theorem muH_ge_eight_of_sup_plane_area_ge_eight (φ : M → (Fin 2 → ℝ))
    (hφ : LipschitzWith 1 φ) (h_area : (8 : ENNReal) ≤ volume (range φ)) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  have h : (volume : Measure (Fin 2 → ℝ)) = MeasureTheory.Measure.hausdorffMeasure 2 := by
    rw [← hausdorffMeasure_pi_real]
    norm_num
  calc (8 : ENNReal) ≤ volume (range φ) := h_area
    _ = MeasureTheory.Measure.hausdorffMeasure 2 (range φ) := by rw [h]
    _ ≤ _ := hausdorffMeasure_range_le_of_lipschitz φ hφ

/-- The conformal area `2π ∫₀¹ r · mean_θ λ(r, θ)² dr` of a disk metric `λ² |dz|²`. -/
def conformalArea (lam : ℝ → ℝ → ℝ) : ℝ :=
  2 * Real.pi * (∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean (fun θ => (lam r θ) ^ 2))

/-- **Theorem 2 (Conformal Disk in `μH` Units):** under the radial tail-inradius condition of
`conformal_disk_two_pi_of_tail_inradius`, `8 ≤ (4/π) · Area(lam)`. -/
theorem conformal_disk_muH_ge_eight (lam : ℝ → ℝ → ℝ)
    (hlam_cont : Continuous (Function.uncurry lam))
    (h_tail : ∀ r ∈ Icc (0 : ℝ) 1,
      Real.pi / 2 - 2 * Real.arctan r ≤ ∫ s in r..(1 : ℝ), angularMean (lam s)) :
    (8 : ENNReal) ≤ ENNReal.ofReal ((4 / Real.pi) * conformalArea lam) := by
  have hπ := Real.pi_pos
  have h := conformal_disk_two_pi_of_tail_inradius lam hlam_cont h_tail
  rw [show (8 : ENNReal) = ENNReal.ofReal (4 / Real.pi * (2 * Real.pi)) by
    rw [show 4 / Real.pi * (2 * Real.pi) = (8 : ℝ) by field_simp; ring]; simp]
  unfold conformalArea
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (by positivity))

end

end
