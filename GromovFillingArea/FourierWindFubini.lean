/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierCauchyDisk
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Shoelace area is at most the winding-number integral (stages C–E of `shoelace_le`)

For a closed `C¹` curve `z : ℝ → ℂ` (period `2π`, derivative `z'` continuous) put
`wind(y) = (1/2π) Im ∫₀^{2π} z'(s) / (z(s) - y) ds`. Then
`wind` is integrable on `ℂ`, `∫_ℂ wind = ½ Im ∫₀^{2π} z̄ z'` (the shoelace area), hence the
shoelace area is at most `∫_ℂ |wind|`.

* C: Fubini on `[0, 2π] × B(0, R)` with the truncated kernel `kernelDisk`, using the Cauchy
  transform of a disk (stage B) and a uniform bound on `∫ ‖kernelDisk z R‖`.
* D: `wind(y) = 0` for `‖y‖ > ‖z‖`, via the periodic primitive `Log (1 - z/y)`.
-/

open MeasureTheory Metric Set intervalIntegral

@[expose] public section

noncomputable section

namespace FourierJordan

/-- The Cauchy transform of a disk also holds for `z = 0` (oddness). -/
theorem cauchy_transform_disk_all {z : ℂ} {R : ℝ} (hzR : ‖z‖ < R) :
    ∫ y in ball (0 : ℂ) R, 1 / (z - y) = ((Real.pi : ℝ) : ℂ) * (starRingEnd ℂ) z := by
  by_cases hz0 : z = 0
  · subst hz0
    have h1 : ∫ y in ball (0 : ℂ) R, 1 / ((0 : ℂ) - y) = ∫ y, kernelDisk 0 R y := by
      rw [kernelDisk, MeasureTheory.integral_indicator measurableSet_ball]
    have h2 : ∫ y, kernelDisk 0 R (-y) = ∫ y, kernelDisk 0 R y := integral_neg_eq_self _ _
    have h3 : ∀ y, kernelDisk 0 R (-y) = - kernelDisk 0 R y := by
      intro y
      unfold kernelDisk
      by_cases hy : y ∈ ball (0 : ℂ) R
      · have : -y ∈ ball (0 : ℂ) R := by simpa using hy
        rw [indicator_of_mem hy, indicator_of_mem this]
        simp [one_div, inv_neg]
      · have : -y ∉ ball (0 : ℂ) R := by simpa using hy
        rw [indicator_of_notMem hy, indicator_of_notMem this]
        simp
    simp_rw [h3, MeasureTheory.integral_neg] at h2
    rw [h1]
    simp only [map_zero, mul_zero]
    linear_combination (-1 / 2 : ℂ) * h2
  · exact cauchy_transform_disk hz0 hzR

/-- Uniform bound on the `L¹` norm of the truncated kernel. -/
theorem integral_norm_kernelDisk_le {z : ℂ} {R M : ℝ} (hM : ‖z‖ ≤ M) :
    ∫ y, ‖kernelDisk z R y‖ ≤ ∫ y, ‖kernelDisk 0 (R + M) y‖ := by
  have hint1 : Integrable (fun y => ‖kernelDisk z R y‖) := (integrable_kernelDisk z R).norm
  have hint2 : Integrable (fun y => ‖kernelDisk 0 (R + M) (z - y)‖) :=
    (integrable_comp_sub_left (fun w => ‖kernelDisk 0 (R + M) w‖) z).2
      (integrable_kernelDisk 0 (R + M)).norm
  have heq : ∫ y, ‖kernelDisk 0 (R + M) (z - y)‖ = ∫ y, ‖kernelDisk 0 (R + M) y‖ :=
    integral_sub_left_eq_self (fun w => ‖kernelDisk 0 (R + M) w‖) volume z
  rw [← heq]
  refine integral_mono hint1 hint2 (fun y => ?_)
  by_cases hy : y ∈ ball (0 : ℂ) R
  · have hy' : ‖y‖ < R := by simpa using hy
    have hm : z - y ∈ ball (0 : ℂ) (R + M) := by
      rw [mem_ball_zero_iff]
      calc ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le _ _
        _ < R + M := by linarith
    simp only [kernelDisk]
    rw [indicator_of_mem hy, indicator_of_mem hm]
    simp only [zero_sub, one_div, norm_inv, norm_neg]
    rw [norm_sub_rev]
  · simp only [kernelDisk]
    rw [indicator_of_notMem hy]
    simp

/-- Stage D: the winding integral vanishes outside the curve's disk. -/
theorem windInt_eq_zero {z z' : ℝ → ℂ} (hz : ∀ s, HasDerivAt z (z' s) s)
    (hz' : Continuous z') (hper : z (2 * Real.pi) = z 0) {y : ℂ}
    (hy : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ‖z s‖ < ‖y‖) :
    ∫ s in (0 : ℝ)..2 * Real.pi, z' s / (z s - y) = 0 := by
  have hy0 : y ≠ 0 := by
    intro h
    have := hy 0 (by constructor <;> positivity)
    rw [h, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun s => (hz s).continuousAt
  have hne : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), z s - y ≠ 0 := by
    intro s hs h
    have : z s = y := sub_eq_zero.1 h
    have := hy s hs
    rw [‹z s = y›] at this
    exact lt_irrefl _ this
  have hslit : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), 1 - z s / y ∈ Complex.slitPlane := by
    intro s hs
    rw [Complex.mem_slitPlane_iff]
    left
    have h1 : ‖z s / y‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hy0)]
      exact hy s hs
    have h2 : (z s / y).re ≤ ‖z s / y‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => Complex.log (1 - z t / y)) (z' s / (z s - y)) s := by
    intro s hs
    rw [uIcc_of_le (by positivity)] at hs
    have h1 : HasDerivAt (fun t => 1 - z t / y) (-(z' s / y)) s :=
      ((hz s).div_const y).const_sub 1
    have h2 := HasDerivAt.clog_real h1 (hslit s hs)
    refine h2.congr_deriv ?_
    have h3 := hne s hs
    have h4 : y - z s ≠ 0 := fun h => h3 (by rw [← neg_sub, h, neg_zero])
    have h5 : 1 - z s / y = (y - z s) / y := by field_simp
    rw [h5, show z s - y = -(y - z s) by ring]
    field_simp
  have hcont : ContinuousOn (fun s => z' s / (z s - y)) (uIcc 0 (2 * Real.pi)) := by
    rw [uIcc_of_le (by positivity)]
    exact hz'.continuousOn.div (hzc.continuousOn.sub continuousOn_const) hne
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp [hper]

/-- The winding number of the curve `z` about `y` (times `2π` inside the imaginary part). -/
def windNumber (z z' : ℝ → ℂ) (y : ℂ) : ℝ :=
  (∫ s in (0 : ℝ)..2 * Real.pi, z' s / (z s - y)).im / (2 * Real.pi)

theorem measurable_kernel_pair {z : ℝ → ℂ} (hz : Continuous z) (R : ℝ) :
    Measurable (fun p : ℝ × ℂ => kernelDisk (z p.1) R p.2) := by
  have hset : MeasurableSet {p : ℝ × ℂ | p.2 ∈ ball (0 : ℂ) R} :=
    measurable_snd measurableSet_ball
  have hm : Measurable (fun p : ℝ × ℂ => indicator {p : ℝ × ℂ | p.2 ∈ ball (0 : ℂ) R}
      (fun p : ℝ × ℂ => 1 / (z p.1 - p.2)) p) :=
    Measurable.indicator (measurable_const.div
      ((hz.measurable.comp measurable_fst).sub measurable_snd)) hset
  have hfun : (fun p : ℝ × ℂ => kernelDisk (z p.1) R p.2) = fun p : ℝ × ℂ =>
      indicator {p : ℝ × ℂ | p.2 ∈ ball (0 : ℂ) R} (fun p : ℝ × ℂ => 1 / (z p.1 - p.2)) p := by
    funext p
    unfold kernelDisk
    by_cases h : p.2 ∈ ball (0 : ℂ) R
    · rw [indicator_of_mem h, indicator_of_mem (show p ∈ {p : ℝ × ℂ | p.2 ∈ ball (0 : ℂ) R}
        from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem
        (show p ∉ {p : ℝ × ℂ | p.2 ∈ ball (0 : ℂ) R} from h)]
  rw [hfun]
  exact hm

/-- Stages C and E: the winding number is integrable and integrates to the shoelace area. -/
theorem integral_windNumber {z z' : ℝ → ℂ} (hz : ∀ s, HasDerivAt z (z' s) s)
    (hz' : Continuous z') (hper : z (2 * Real.pi) = z 0) :
    Integrable (windNumber z z') ∧
      ∫ y, windNumber z z' y =
        (1 / 2) * (∫ s in (0 : ℝ)..2 * Real.pi, (starRingEnd ℂ) (z s) * z' s).im := by
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun s => (hz s).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hzc.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hz'.continuousOn
  set R : ℝ := |M| + 1 with hRdef
  have hMR : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ‖z s‖ < R := fun s hs =>
    lt_of_le_of_lt ((hM s hs).trans (le_abs_self M)) (by rw [hRdef]; linarith)
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi)) with hμ
  let g : ℝ × ℂ → ℂ := fun p => z' p.1 * kernelDisk (z p.1) R p.2
  have hgm : Measurable g :=
    (hz'.measurable.comp measurable_fst).mul (measurable_kernel_pair hzc R)
  have hB := fun s => integral_norm_kernelDisk_le (z := z s) (R := R) (M := |M|)
  have hnorm : ∀ s ∈ Ioc (0 : ℝ) (2 * Real.pi),
      ‖∫ y, ‖g (s, y)‖‖ ≤ C * ∫ y, ‖kernelDisk 0 (R + |M|) y‖ := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) (2 * Real.pi) := Ioc_subset_Icc_self hs
    have e : ∫ y, ‖g (s, y)‖ = ‖z' s‖ * ∫ y, ‖kernelDisk (z s) R y‖ := by
      simp only [g, norm_mul]
      exact integral_const_mul _ _
    rw [e, Real.norm_of_nonneg
      (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))]
    exact mul_le_mul (hC s hs') (hB s ((hM s hs').trans (le_abs_self M)))
      (integral_nonneg fun _ => norm_nonneg _) ((norm_nonneg _).trans (hC s hs'))
  have hgint : Integrable g (μ.prod volume) := by
    refine (integrable_prod_iff hgm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun s => (integrable_kernelDisk (z s) R).const_mul (z' s)
    · refine Integrable.mono' (g := fun _ => C * ∫ y, ‖kernelDisk 0 (R + |M|) y‖)
        (integrableOn_const
          (by
            simp only [Real.volume_Ioc, sub_zero, Nat.ofNat_nonneg, ENNReal.ofReal_mul,
              ENNReal.ofReal_ofNat, ne_eq]
            exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)) ?_ ?_
      · exact hgm.norm.aestronglyMeasurable.integral_prod_right'
      · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hnorm)
  have hswap := integral_integral_swap (μ := μ) (ν := (volume : Measure ℂ))
    (f := fun s y => g (s, y)) hgint
  -- the inner function of y
  have hcut : ∀ y : ℂ, ∫ s, g (s, y) ∂μ = ∫ s in (0 : ℝ)..2 * Real.pi, z' s / (z s - y) := by
    intro y
    rw [intervalIntegral.integral_of_le (by positivity)]
    by_cases hy : ‖y‖ < R
    · refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
      have : y ∈ ball (0 : ℂ) R := by simpa using hy
      simp only [g, kernelDisk, indicator_of_mem this, mul_one_div]
    · have hy' : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ‖z s‖ < ‖y‖ := fun s hs =>
        lt_of_lt_of_le (hMR s hs) (not_lt.1 hy)
      have h0 := windInt_eq_zero hz hz' hper hy'
      rw [intervalIntegral.integral_of_le (by positivity)] at h0
      rw [h0]
      have : y ∉ ball (0 : ℂ) R := by simpa using hy
      simp [g, kernelDisk, indicator_of_notMem this]
  have hinner : ∀ s ∈ Ioc (0 : ℝ) (2 * Real.pi),
      ∫ y, g (s, y) = z' s * (((Real.pi : ℝ) : ℂ) * (starRingEnd ℂ) (z s)) := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) (2 * Real.pi) := Ioc_subset_Icc_self hs
    simp only [g]
    rw [MeasureTheory.integral_const_mul, kernelDisk,
      MeasureTheory.integral_indicator measurableSet_ball]
    rw [cauchy_transform_disk_all (hMR s hs')]
  have hI : Integrable (fun y : ℂ => ∫ s, g (s, y) ∂μ) volume := hgint.integral_prod_right
  have hI' : Integrable (fun y : ℂ => ∫ s in (0 : ℝ)..2 * Real.pi, z' s / (z s - y)) volume := by
    refine hI.congr (Filter.Eventually.of_forall fun y => hcut y)
  have hint : Integrable (windNumber z z') volume := by
    have := (hI'.im).div_const (2 * Real.pi)
    exact this
  refine ⟨hint, ?_⟩
  have h1 : ∫ y, windNumber z z' y = (∫ y : ℂ, (∫ s in (0 : ℝ)..2 * Real.pi,
      z' s / (z s - y)).im) / (2 * Real.pi) := by
    unfold windNumber
    exact integral_div _ _
  have h2 : ∫ y : ℂ, (∫ s in (0 : ℝ)..2 * Real.pi, z' s / (z s - y)).im =
      (∫ y : ℂ, ∫ s in (0 : ℝ)..2 * Real.pi, z' s / (z s - y)).im := integral_im hI'
  have h3 : ∫ y : ℂ, ∫ s in (0 : ℝ)..2 * Real.pi, z' s / (z s - y) =
      ∫ s in (0 : ℝ)..2 * Real.pi, z' s * (((Real.pi : ℝ) : ℂ) * (starRingEnd ℂ) (z s)) := by
    simp_rw [← hcut]
    rw [← hswap, intervalIntegral.integral_of_le (by positivity)]
    exact setIntegral_congr_fun measurableSet_Ioc hinner
  have h4 : ∫ s in (0 : ℝ)..2 * Real.pi, z' s * (((Real.pi : ℝ) : ℂ) * (starRingEnd ℂ) (z s)) =
      ((Real.pi : ℝ) : ℂ) * ∫ s in (0 : ℝ)..2 * Real.pi, (starRingEnd ℂ) (z s) * z' s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    ring
  rw [h1, h2, h3, h4, Complex.im_ofReal_mul]
  field_simp

/-- **Shoelace area ≤ winding-number integral.** -/
theorem shoelace_le_integral_abs_windNumber {z z' : ℝ → ℂ} (hz : ∀ s, HasDerivAt z (z' s) s)
    (hz' : Continuous z') (hper : z (2 * Real.pi) = z 0) :
    (1 / 2) * (∫ s in (0 : ℝ)..2 * Real.pi, (starRingEnd ℂ) (z s) * z' s).im ≤
      ∫ y, |windNumber z z' y| := by
  obtain ⟨hint, heq⟩ := integral_windNumber hz hz' hper
  rw [← heq]
  exact integral_mono hint hint.abs (fun y => le_abs_self _)

end FourierJordan

end

end
