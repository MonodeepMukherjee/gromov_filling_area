/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IsodiametricPlane
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The exact normalization `μH[2] = (4/π) · volume` on `ℂ`

Mathlib's Hausdorff measure is unnormalized: `μH[d] s` is built from `diam(t)^d` with no
`ω_d / 2^d` factor. On `ℂ` with its Euclidean metric, the 2-dimensional Hausdorff measure is
therefore `(4/π)` times Lebesgue measure. `IsodiametricPlane` proves `≥`; this module proves `≤`
and so the equality.

## Proof of `μH[2] ≤ (4/π) · volume`

1. **Absolute continuity** (`muH_le_four_mul_volume`). The map `(Fin 2 → ℝ) → ℂ`,
   `p ↦ p 0 + p 1 · i`, is `2`-Lipschitz from the sup metric, and on `Fin 2 → ℝ` Mathlib has
   `μH[2] = volume` (`hausdorffMeasure_pi_real`). Hence `μH[2] ≤ 4 · volume` on `ℂ`: Lebesgue-null
   sets are `μH[2]`-null.
2. **Open sets** (`muH_le_of_isOpen`). Fix an open `U` and a scale `r > 0`. The Besicovitch
   covering theorem (`Besicovitch.exists_disjoint_closedBall_covering_ae`) gives countably many
   disjoint closed balls `B(x, ρₓ) ⊆ U` of diameter `≤ r` covering `U` up to a Lebesgue-null set
   `N`. The `r`-level Hausdorff outer measure is countably subadditive, bounded by `diam²` on
   each ball, and vanishes on `N` by step 1, so it is at most
   `Σ (2ρₓ)² = (4/π) Σ λ(B(x, ρₓ)) = (4/π) λ(⋃ B(x, ρₓ)) ≤ (4/π) λ(U)`.
   Letting `r → 0` gives `μH[2] U ≤ (4/π) λ(U)`.
3. **All sets** (`muH_le_four_div_pi_mul_volume`) by outer regularity of Lebesgue measure.

## Main results

* `muH_le_four_div_pi_mul_volume`: `μH[2] s ≤ (4/π) · volume s` for every `s ⊆ ℂ`.
* `hausdorffMeasure_two_eq`: `μH[2] = (4/π) • volume` as measures on `ℂ`.
* `hausdorffMeasure_two_apply`: `μH[2] s = (4/π) · volume s` for every `s ⊆ ℂ`.
-/

open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace HausdorffNormalization

/-! ### The `r`-level Hausdorff outer measures -/

/-- The gauge `t ↦ diam(t)²` of the 2-dimensional Hausdorff measure. -/
def gauge (t : Set ℂ) : ℝ≥0∞ := ediam t ^ (2 : ℝ)

/-- The Hausdorff outer measure at scale `r`: covers by sets of diameter `≤ r`. -/
def pre (r : ℝ≥0∞) : OuterMeasure ℂ := OuterMeasure.mkMetric'.pre gauge r

theorem muH_eq_iSup_pre (s : Set ℂ) : μH[2] s = ⨆ r > 0, pre r s := by
  rw [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric, OuterMeasure.mkMetric,
    OuterMeasure.mkMetric', OuterMeasure.iSup_apply]
  simp only [OuterMeasure.iSup_apply]
  rfl

theorem muH_le_of_pre {s : Set ℂ} {B : ℝ≥0∞} (h : ∀ r : ℝ≥0∞, 0 < r → pre r s ≤ B) :
    μH[2] s ≤ B := by
  rw [muH_eq_iSup_pre]
  exact iSup₂_le h

theorem pre_le_muH {r : ℝ≥0∞} (hr : 0 < r) (s : Set ℂ) : pre r s ≤ μH[2] s := by
  rw [muH_eq_iSup_pre]
  exact le_iSup₂ (f := fun r (_ : 0 < r) => pre r s) r hr

/-! ### Step 1: `μH[2] ≤ 4 · volume` -/

/-- `p ↦ p 0 + p 1 · i` is `2`-Lipschitz from the sup metric on `Fin 2 → ℝ`. -/
theorem lipschitzWith_equivPi_symm :
    LipschitzWith 2 (Complex.measurableEquivPi.symm : (Fin 2 → ℝ) → ℂ) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  simp only [Complex.measurableEquivPi_symm_apply, dist_eq_norm]
  have h0 : ‖p 0 - q 0‖ ≤ ‖p - q‖ := by
    simpa using norm_le_pi_norm (p - q) 0
  have h1 : ‖p 1 - q 1‖ ≤ ‖p - q‖ := by
    simpa using norm_le_pi_norm (p - q) 1
  have heq : (↑(p 0) + ↑(p 1) * Complex.I) - (↑(q 0) + ↑(q 1) * Complex.I) =
      ((p 0 - q 0 : ℝ) : ℂ) + ((p 1 - q 1 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq]
  calc ‖((p 0 - q 0 : ℝ) : ℂ) + ((p 1 - q 1 : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((p 0 - q 0 : ℝ) : ℂ)‖ + ‖((p 1 - q 1 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = ‖p 0 - q 0‖ + ‖p 1 - q 1‖ := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    _ ≤ ((2 : ℝ≥0) : ℝ) * ‖p - q‖ := by
        push_cast
        linarith

theorem muH_pi_eq_volume : (μH[2] : Measure (Fin 2 → ℝ)) = volume := by
  simpa using hausdorffMeasure_pi_real (ι := Fin 2)

/-- **`μH[2] ≤ 4 · volume` on `ℂ`.** -/
theorem muH_le_four_mul_volume (s : Set ℂ) : μH[2] s ≤ 4 * volume s := by
  set e := Complex.measurableEquivPi
  have himage : (e.symm : (Fin 2 → ℝ) → ℂ) '' (e.symm ⁻¹' s) = s :=
    image_preimage_eq s e.symm.surjective
  have hvol : volume (e.symm ⁻¹' s) = volume s :=
    Complex.volume_preserving_equiv_pi.symm.measure_preimage_equiv s
  have h := lipschitzWith_equivPi_symm.hausdorffMeasure_image_le (d := 2) zero_le_two
    (e.symm ⁻¹' s)
  rw [himage, muH_pi_eq_volume, hvol] at h
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.rpow_two]
  norm_num

theorem muH_eq_zero_of_volume_eq_zero {s : Set ℂ} (hs : volume s = 0) : μH[2] s = 0 :=
  le_antisymm ((muH_le_four_mul_volume s).trans (by rw [hs, mul_zero])) zero_le

/-! ### Step 2: open sets, by the Besicovitch covering theorem -/

/-- A closed ball of radius `ρ` has `diam² ≤ (4/π) · volume`. -/
theorem gauge_closedBall_le (x : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    gauge (closedBall x ρ) ≤ ENNReal.ofReal (4 / π) * volume (closedBall x ρ) := by
  have hd : ediam (closedBall x ρ) ≤ ENNReal.ofReal (2 * ρ) := by
    refine Metric.ediam_le_of_forall_dist_le fun y hy z hz => ?_
    have := dist_triangle_right y z x
    linarith [mem_closedBall.1 hy, mem_closedBall.1 hz]
  have hpi : ((NNReal.pi : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal π := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  calc gauge (closedBall x ρ) ≤ ENNReal.ofReal (2 * ρ) ^ (2 : ℝ) := by
        unfold gauge
        gcongr
    _ = ENNReal.ofReal (4 / π) * volume (closedBall x ρ) := by
        rw [Complex.volume_closedBall, ENNReal.rpow_two, hpi, ← ENNReal.ofReal_pow (by linarith),
          ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity [pi_pos])]
        congr 1
        field_simp
        ring

/-- **The Hausdorff bound on open sets.** -/
theorem muH_le_of_isOpen {U : Set ℂ} (hU : IsOpen U) :
    μH[2] U ≤ ENNReal.ofReal (4 / π) * volume U := by
  refine muH_le_of_pre fun r hr => ?_
  obtain ⟨η, -, hη0, hηr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
  have hη : 0 < η := ENNReal.ofReal_pos.1 hη0
  -- admissible radii: balls inside `U` of diameter `≤ η`
  set f : ℂ → Set ℝ := fun x => {ρ | closedBall x ρ ⊆ U ∧ 2 * ρ ≤ η} with hf_def
  have hf : ∀ x ∈ U, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    refine ⟨min (ε / 2) (min (δ / 2) (η / 2)), ⟨?_, ?_⟩, ?_, ?_⟩
    · refine (closedBall_subset_ball ?_).trans hball
      exact (min_le_left _ _).trans_lt (by linarith)
    · linarith [min_le_right (ε / 2) (min (δ / 2) (η / 2)), min_le_right (δ / 2) (η / 2)]
    · positivity
    · exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  obtain ⟨t, ρ, ht, htU, hρ, hnull, hdisj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae volume f U hf (fun _ => 1)
      fun _ _ => one_pos
  set B : Set ℂ := ⋃ x ∈ t, closedBall x (ρ x) with hB_def
  have hBU : B ⊆ U := iUnion₂_subset fun x hx => (hρ x hx).1.1
  have hcover : U ⊆ B ∪ (U \ B) := fun y hy => by
    by_cases hyB : y ∈ B
    · exact Or.inl hyB
    · exact Or.inr ⟨hy, hyB⟩
  have hN : pre r (U \ B) = 0 :=
    le_antisymm ((pre_le_muH hr _).trans (muH_eq_zero_of_volume_eq_zero hnull).le) zero_le
  have hball : ∀ x ∈ t, pre r (closedBall x (ρ x)) ≤
      ENNReal.ofReal (4 / π) * volume (closedBall x (ρ x)) := by
    intro x hx
    have hρ0 : 0 ≤ ρ x := (hρ x hx).2.1.le
    have hdiam : ediam (closedBall x (ρ x)) ≤ r := by
      refine (Metric.ediam_le_of_forall_dist_le fun y hy z hz => ?_).trans hηr.le
      have := dist_triangle_right y z x
      linarith [mem_closedBall.1 hy, mem_closedBall.1 hz, (hρ x hx).1.2]
    exact (OuterMeasure.mkMetric'.pre_le hdiam).trans (gauge_closedBall_le x hρ0)
  calc pre r U ≤ pre r (B ∪ (U \ B)) := measure_mono hcover
    _ ≤ pre r B + pre r (U \ B) := measure_union_le _ _
    _ = pre r B := by rw [hN, add_zero]
    _ ≤ ∑' x : t, pre r (closedBall x (ρ x)) := measure_biUnion_le _ ht _
    _ ≤ ∑' x : t, ENNReal.ofReal (4 / π) * volume (closedBall (x : ℂ) (ρ x)) :=
        tsum_le_tsum fun x => hball x x.2
    _ = ENNReal.ofReal (4 / π) * volume B := by
        rw [ENNReal.tsum_mul_left, measure_biUnion ht hdisj fun x _ => measurableSet_closedBall]
    _ ≤ ENNReal.ofReal (4 / π) * volume U := by gcongr

/-! ### Step 3: all sets, and the normalization -/

/-- **`μH[2] ≤ (4/π) · volume` on `ℂ`**, for every set. -/
theorem muH_le_four_div_pi_mul_volume (s : Set ℂ) :
    μH[2] s ≤ ENNReal.ofReal (4 / π) * volume s := by
  have hreg : (ENNReal.ofReal (4 / π) • (volume : Measure ℂ)).OuterRegular :=
    Measure.OuterRegular.smul volume ENNReal.ofReal_ne_top
  have h := s.measure_eq_iInf_isOpen (ENNReal.ofReal (4 / π) • (volume : Measure ℂ))
  rw [smul_apply, smul_eq_mul] at h
  rw [h]
  refine le_iInf fun U => le_iInf fun hsU => le_iInf fun hU => ?_
  rw [smul_apply, smul_eq_mul]
  exact (measure_mono hsU).trans (muH_le_of_isOpen hU)

/-- **The exact normalization.** `μH[2] = (4/π) • volume` as measures on `ℂ`. -/
theorem hausdorffMeasure_two_eq :
    (μH[2] : Measure ℂ) = ENNReal.ofReal (4 / π) • volume := by
  refine le_antisymm (Measure.le_iff'.2 fun s => ?_)
    IsodiametricPlane.four_div_pi_smul_volume_le_hausdorffMeasure
  rw [smul_apply, smul_eq_mul]
  exact muH_le_four_div_pi_mul_volume s

/-- `μH[2] s = (4/π) · volume s` for every `s ⊆ ℂ`. -/
theorem hausdorffMeasure_two_apply (s : Set ℂ) :
    μH[2] s = ENNReal.ofReal (4 / π) * volume s := by
  rw [hausdorffMeasure_two_eq, smul_apply, smul_eq_mul]

/-- The reverse inequality in the form requested for measurable sets. -/
theorem hausdorffMeasure_le_four_div_pi_mul_volume {s : Set ℂ} (_hs : MeasurableSet s) :
    MeasureTheory.Measure.hausdorffMeasure 2 s ≤
      ENNReal.ofReal (4 / Real.pi) * MeasureTheory.volume s :=
  muH_le_four_div_pi_mul_volume s

end HausdorffNormalization
