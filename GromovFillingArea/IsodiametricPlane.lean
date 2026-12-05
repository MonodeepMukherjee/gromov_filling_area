/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ConformalChartArea
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The planar isodiametric inequality

`volume s ≤ (π/4) · diam(s)²` for every `s ⊆ ℂ`. Consequently `(4/π) · volume ≤ μH[2]` on `ℂ`,
which is the proposition `PlanarIsodiametricInequality` of `ConformalEightBound`. That proposition
was a hypothesis of every theorem converting a Riemannian area `2π` into `8 ≤ μH[2]`; this module
proves it, and restates those theorems without it.

## Proof (classical, by polar coordinates)

Replace `s` by its closure `K` (same diameter `D`, larger area) and let `p ∈ K` have minimal
imaginary part. In polar coordinates about `p`, `K - p` lies in the closed upper half-plane, so
only angles `θ ∈ [0, π)` contribute. Let `a(θ)` be the largest radius of `K - p` on the ray
`θ`; the ray contributes at most `a(θ)²/2`. For `θ ∈ [0, π/2)` the rays `θ` and `θ + π/2` meet
at a right angle at `p`, so `a(θ)² + a(θ + π/2)² ≤ D²` by Pythagoras. Hence

`λ(K) ≤ ∫₀^{π/2} (a(θ)² + a(θ + π/2)²)/2 dθ ≤ (π/2)(D²/2) = π D²/4`.

## Main results

* `volume_le_pi_div_four_mul_ediam_sq`: the isodiametric inequality for arbitrary `s ⊆ ℂ`.
* `planarIsodiametricInequality`: `PlanarIsodiametricInequality` holds.
* `muH_ge_eight_of_lipschitz_area_ge_two_pi`, `conformal_h_area_of_lipschitz_chart'`,
  `gromov_eight_of_uniformized_conformal_disk'`: the conformal-chain theorems with the
  isodiametric hypothesis removed.
-/

open MeasureTheory Set Real Filter
open scoped ENNReal

@[expose] public section

noncomputable section

namespace IsodiametricPlane

/-! ### Real lemmas -/

/-- `∫₀^a r dr = a²/2` as a lower integral. -/
theorem lintegral_Ioc_ofReal {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ r in Ioc 0 a, ENNReal.ofReal r = ENNReal.ofReal (a ^ 2 / 2) := by
  have hint : IntegrableOn (fun r : ℝ => r) (Ioc 0 a) :=
    (continuous_id'.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 a)] fun r : ℝ => r :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hr.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le ha,
    integral_id]
  congr 1
  ring

/-- **Pythagoras for suprema.** If every `r ∈ A` and `s ∈ B` satisfy `r² + s² ≤ D²`, with all
elements in `[0, D]`, then `(sup A)² + (sup B)² ≤ D²` (empty sets have supremum `0`). -/
theorem sSup_sq_add_sSup_sq_le {A B : Set ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ r ∈ A, 0 ≤ r ∧ r ≤ D) (hB : ∀ s ∈ B, 0 ≤ s ∧ s ≤ D)
    (hAB : ∀ r ∈ A, ∀ s ∈ B, r ^ 2 + s ^ 2 ≤ D ^ 2) :
    sSup A ^ 2 + sSup B ^ 2 ≤ D ^ 2 := by
  have ha0 : 0 ≤ sSup A := Real.sSup_nonneg fun r hr => (hA r hr).1
  have hb0 : 0 ≤ sSup B := Real.sSup_nonneg fun s hs => (hB s hs).1
  have haD : sSup A ≤ D := Real.sSup_le (fun r hr => (hA r hr).2) hD
  have hnn : 0 ≤ D ^ 2 - sSup A ^ 2 := by nlinarith
  -- every `s ∈ B` satisfies `s² ≤ D² - (sup A)²`
  have hs : ∀ s ∈ B, s ≤ √(D ^ 2 - sSup A ^ 2) := by
    intro s hsB
    have hle : sSup A ≤ √(D ^ 2 - s ^ 2) := by
      refine Real.sSup_le (fun r hr => ?_) (Real.sqrt_nonneg _)
      exact (le_abs_self r).trans (Real.abs_le_sqrt (by linarith [hAB r hr s hsB]))
    have hsq : sSup A ^ 2 ≤ D ^ 2 - s ^ 2 := by
      have h := pow_le_pow_left₀ ha0 hle 2
      rwa [Real.sq_sqrt (by nlinarith [(hB s hsB).1, (hB s hsB).2])] at h
    exact (le_abs_self s).trans (Real.abs_le_sqrt (by linarith))
  have hb : sSup B ≤ √(D ^ 2 - sSup A ^ 2) := Real.sSup_le hs (Real.sqrt_nonneg _)
  have h := pow_le_pow_left₀ hb0 hb 2
  rw [Real.sq_sqrt hnn] at h
  linarith

/-! ### Rays in polar coordinates -/

/-- The radii `r > 0` at which the ray of angle `θ` meets `T`. -/
def ray (T : Set ℂ) (θ : ℝ) : Set ℝ := {r | 0 < r ∧ Complex.polarCoord.symm (r, θ) ∈ T}

theorem polar_im (r θ : ℝ) : (Complex.polarCoord.symm (r, θ)).im = r * sin θ := by
  rw [Complex.polarCoord_symm_apply]
  simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Rays at a right angle: `|r₁ e^{iθ} - r₂ e^{i(θ + π/2)}|² = r₁² + r₂²`. -/
theorem norm_sub_perp_sq (r₁ r₂ θ : ℝ) :
    ‖Complex.polarCoord.symm (r₁, θ) - Complex.polarCoord.symm (r₂, θ + π / 2)‖ ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.polarCoord_symm_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, cos_add_pi_div_two, sin_add_pi_div_two]
  linear_combination (r₁ ^ 2 + r₂ ^ 2) * sin_sq_add_cos_sq θ

/-- Polar coordinates as a continuous map. -/
theorem continuous_polarCoord_symm : Continuous fun q : ℝ × ℝ => Complex.polarCoord.symm q := by
  simp only [Complex.polarCoord_symm_apply]
  fun_prop

/-! ### The core estimate -/

/-- **Core estimate.** A measurable set `T` in the closed upper half-plane whose points are within
`D` of `0` and of each other has area at most `π D² / 4`. -/
theorem volume_le_of_upper_half {T : Set ℂ} (hT : MeasurableSet T) {D : ℝ} (hD : 0 ≤ D)
    (hup : ∀ w ∈ T, 0 ≤ w.im) (h0 : ∀ w ∈ T, ‖w‖ ≤ D)
    (hdiam : ∀ w ∈ T, ∀ v ∈ T, ‖w - v‖ ≤ D) :
    volume T ≤ ENNReal.ofReal (π / 4 * D ^ 2) := by
  set F : ℝ → ℝ≥0∞ := fun θ =>
    ∫⁻ r in Ioi 0, ENNReal.ofReal r • T.indicator 1 (Complex.polarCoord.symm (r, θ)) with hF_def
  set a : ℝ → ℝ := fun θ => sSup (ray T θ) with ha_def
  -- polar coordinates and Fubini
  have hmeas : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal q.1 • T.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm q) := by
    have h1 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 :=
      ENNReal.measurable_ofReal.comp measurable_fst
    have h2 : Measurable fun q : ℝ × ℝ =>
        T.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm q) :=
      (measurable_one.indicator hT).comp continuous_polarCoord_symm.measurable
    exact h1.mul h2
  have hpolar : volume T = ∫⁻ θ in Ioo (-π) π, F θ := by
    have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
    rw [← lintegral_indicator_one hT, ← Complex.lintegral_comp_polarCoord_symm (T.indicator 1),
      htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm _ hmeas.aemeasurable]
  -- facts about rays
  have hray : ∀ θ, ∀ r ∈ ray T θ, 0 ≤ r ∧ r ≤ D := by
    intro θ r hr
    refine ⟨hr.1.le, ?_⟩
    have h := h0 _ hr.2
    rwa [Complex.norm_polarCoord_symm, abs_of_pos hr.1] at h
  have hF : ∀ θ, F θ ≤ ENNReal.ofReal (a θ ^ 2 / 2) := by
    intro θ
    have ha0 : 0 ≤ a θ := Real.sSup_nonneg fun r hr => (hray θ r hr).1
    have hbdd : BddAbove (ray T θ) := ⟨D, fun r hr => (hray θ r hr).2⟩
    calc F θ ≤ ∫⁻ r in Ioi 0, (Iic (a θ)).indicator ENNReal.ofReal r := by
          refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
          by_cases hmem : Complex.polarCoord.symm (r, θ) ∈ T
          · have hle : r ≤ a θ := le_csSup hbdd ⟨hr, hmem⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show r ∈ Iic (a θ) from hle)]
            simp
          · rw [Set.indicator_of_notMem hmem]
            simp
      _ = ∫⁻ r in Ioc 0 (a θ), ENNReal.ofReal r := by
          rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
            inter_comm, Ioi_inter_Iic]
      _ = ENNReal.ofReal (a θ ^ 2 / 2) := lintegral_Ioc_ofReal ha0
  have hneg : ∀ θ ∈ Ioo (-π) 0, a θ = 0 := by
    intro θ hθ
    have hempty : ray T θ = ∅ := by
      ext r
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨hr, hmem⟩
      have h := hup _ hmem
      rw [polar_im] at h
      have hs : sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1
      nlinarith
    simp [ha_def, hempty, Real.sSup_empty]
  have hpair : ∀ θ, a θ ^ 2 + a (θ + π / 2) ^ 2 ≤ D ^ 2 := by
    intro θ
    refine sSup_sq_add_sSup_sq_le hD (hray θ) (hray (θ + π / 2)) fun r hr s hs => ?_
    rw [← norm_sub_perp_sq r s θ]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdiam _ hr.2 _ hs.2) 2
  -- assemble
  set h : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal (a θ ^ 2 / 2) with hh_def
  have hzero : ∫⁻ θ in Ioo (-π) 0, h θ = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) fun θ hθ => by
      simp [hh_def, hneg θ hθ]]
    exact lintegral_zero
  have hshift : ∫⁻ θ in Ico (π / 2) π, h θ = ∫⁻ θ in Ico 0 (π / 2), h (θ + π / 2) := by
    have hpre : (fun x : ℝ => x + π / 2) ⁻¹' Ico (π / 2) π = Ico 0 (π / 2) := by
      ext x
      simp only [mem_preimage, mem_Ico]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← (measurePreserving_add_right volume (π / 2)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight (π / 2)) h (Ico (π / 2) π), hpre]
  have hcover : Ioo (-π) π ⊆ Ioo (-π) 0 ∪ (Ico 0 (π / 2) ∪ Ico (π / 2) π) := by
    intro x hx
    rcases lt_or_ge x 0 with h1 | h1
    · exact Or.inl ⟨hx.1, h1⟩
    · rcases lt_or_ge x (π / 2) with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h2, hx.2⟩)
  calc volume T = ∫⁻ θ in Ioo (-π) π, F θ := hpolar
    _ ≤ ∫⁻ θ in Ioo (-π) π, h θ := lintegral_mono fun θ => hF θ
    _ ≤ ∫⁻ θ in Ioo (-π) 0 ∪ (Ico 0 (π / 2) ∪ Ico (π / 2) π), h θ := lintegral_mono_set hcover
    _ ≤ (∫⁻ θ in Ioo (-π) 0, h θ) +
          ((∫⁻ θ in Ico 0 (π / 2), h θ) + ∫⁻ θ in Ico (π / 2) π, h θ) :=
        (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ = (∫⁻ θ in Ico 0 (π / 2), h θ) + ∫⁻ θ in Ico 0 (π / 2), h (θ + π / 2) := by
        rw [hzero, zero_add, hshift]
    _ ≤ ∫⁻ θ in Ico 0 (π / 2), (h θ + h (θ + π / 2)) :=
        le_lintegral_add h (fun θ => h (θ + π / 2))
    _ ≤ ∫⁻ _θ in Ico 0 (π / 2), ENNReal.ofReal (D ^ 2 / 2) := by
        refine lintegral_mono fun θ => ?_
        rw [hh_def, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hpair θ])
    _ = ENNReal.ofReal (π / 4 * D ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-! ### The isodiametric inequality -/

/-- **The planar isodiametric inequality.** Every `s ⊆ ℂ` has `λ(s) ≤ (π/4) · diam(s)²`. -/
theorem volume_le_pi_div_four_mul_ediam_sq (s : Set ℂ) :
    volume s ≤ ENNReal.ofReal (π / 4) * Metric.ediam s ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  rcases eq_or_ne (Metric.ediam s) ⊤ with htop | hfin
  · rw [htop]
    simp [pi_pos]
  have hb : Bornology.IsBounded s := Metric.isBounded_iff_ediam_ne_top.2 hfin
  have hK : IsCompact (closure s) := hb.isCompact_closure
  obtain ⟨p, hpK, hpmin⟩ :=
    hK.exists_isMinOn hne.closure Complex.continuous_im.continuousOn
  set D := (Metric.ediam s).toReal with hD_def
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hKdiam : ∀ x ∈ closure s, ∀ y ∈ closure s, dist x y ≤ D := by
    intro x hx y hy
    have h := Metric.edist_le_ediam_of_mem hx hy
    rw [Metric.ediam_closure] at h
    rw [dist_edist]
    exact ENNReal.toReal_mono hfin h
  set T := (fun w => w + p) ⁻¹' closure s with hT_def
  have hT : MeasurableSet T :=
    (isClosed_closure.preimage (continuous_id.add continuous_const)).measurableSet
  have hvol : volume T = volume (closure s) := measure_preimage_add_right volume p (closure s)
  have hup : ∀ w ∈ T, 0 ≤ w.im := by
    intro w hw
    have h : p.im ≤ (w + p).im := hpmin hw
    rw [Complex.add_im] at h
    linarith
  have h0 : ∀ w ∈ T, ‖w‖ ≤ D := by
    intro w hw
    have h := hKdiam _ hw _ hpK
    rwa [dist_eq_norm, add_sub_cancel_right] at h
  have hdiam : ∀ w ∈ T, ∀ v ∈ T, ‖w - v‖ ≤ D := by
    intro w hw v hv
    have h := hKdiam _ hw _ hv
    rwa [dist_add_right, dist_eq_norm] at h
  calc volume s ≤ volume (closure s) := measure_mono subset_closure
    _ = volume T := hvol.symm
    _ ≤ ENNReal.ofReal (π / 4 * D ^ 2) := volume_le_of_upper_half hT hD hup h0 hdiam
    _ = ENNReal.ofReal (π / 4) * Metric.ediam s ^ 2 := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hD, hD_def,
          ENNReal.ofReal_toReal hfin]

/-- `(4/π) · volume ≤ μH[2]` as measures on `ℂ`. -/
theorem four_div_pi_smul_volume_le_hausdorffMeasure :
    ENNReal.ofReal (4 / π) • (volume : Measure ℂ) ≤ MeasureTheory.Measure.hausdorffMeasure 2 := by
  unfold MeasureTheory.Measure.hausdorffMeasure
  refine Measure.le_mkMetric _ _ 1 one_pos fun t _ => ?_
  rw [smul_apply, smul_eq_mul, ENNReal.rpow_two]
  calc ENNReal.ofReal (4 / π) * volume t
      ≤ ENNReal.ofReal (4 / π) * (ENNReal.ofReal (π / 4) * Metric.ediam t ^ 2) := by
        gcongr
        exact volume_le_pi_div_four_mul_ediam_sq t
    _ = Metric.ediam t ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show 4 / π * (π / 4) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

/-- **`PlanarIsodiametricInequality` holds.** -/
theorem planarIsodiametricInequality : PlanarIsodiametricInequality := fun s =>
  Measure.le_iff'.1 four_div_pi_smul_volume_le_hausdorffMeasure s

end IsodiametricPlane

/-! ### The conformal chain without the isodiametric hypothesis -/

section Unconditional

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Riemannian `2π` ⇒ `8 ≤ μH[2]`, unconditionally.** A `1`-Lipschitz `φ : M → ℂ` whose image
has Lebesgue area at least `2π` forces `8 ≤ μH[2] univ`. -/
theorem muH_ge_eight_of_lipschitz_area_ge_two_pi (φ : M → ℂ) (hφ : LipschitzWith 1 φ)
    (h_area : ENNReal.ofReal (2 * Real.pi) ≤ volume (range φ)) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  muH_ge_eight_of_riemannian_area_ge_two_pi IsodiametricPlane.planarIsodiametricInequality φ hφ
    h_area

/-- `conformal_h_area_of_lipschitz_chart` without the isodiametric hypothesis. -/
theorem conformal_h_area_of_lipschitz_chart' (lam : ℝ → ℝ → ℝ)
    (ψ : M → ℂ) (hψ : LipschitzWith 1 ψ)
    (h_vol : ENNReal.ofReal
        (2 * Real.pi *
          (∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean (fun θ => (lam r θ) ^ 2))) ≤
      volume (range ψ)) :
    ENNReal.ofReal
        ((4 / Real.pi) *
          (2 * Real.pi *
            (∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean (fun θ => (lam r θ) ^ 2)))) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  conformal_h_area_of_lipschitz_chart lam IsodiametricPlane.planarIsodiametricInequality ψ hψ
    h_vol

/-- `gromov_eight_of_uniformized_conformal_disk` without the isodiametric hypothesis. -/
theorem gromov_eight_of_uniformized_conformal_disk' (lam : ℝ → ℝ → ℝ)
    (hlam_cont : Continuous (Function.uncurry lam))
    (ψ : M → ℂ) (hψ : LipschitzWith 1 ψ)
    (h_vol : ENNReal.ofReal
        (2 * Real.pi *
          (∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean (fun θ => (lam r θ) ^ 2))) ≤
      volume (range ψ))
    (h_ray : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      Real.pi / 2 - 2 * Real.arctan r ≤ ∫ s in r..(1 : ℝ), lam s θ) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  gromov_eight_of_uniformized_conformal_disk lam hlam_cont
    IsodiametricPlane.planarIsodiametricInequality ψ hψ h_vol h_ray

end Unconditional
