/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierWinding
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The Cauchy transform of a disk (stage B of `shoelace_le`)

For `z ≠ 0` and `‖z‖ < R`,
`∫_{y ∈ B(0,R)} dA(y) / (z - y) = π · conj z`.

Proof: polar coordinates about `0`; the angular integral is stage A
(`integral_inv_sub_of_lt/gt`), which is `2π/z` for `r < ‖z‖` and `0` for `r > ‖z‖`; then
`∫₀^{‖z‖} r · 2π/z dr = π ‖z‖² / z = π z̄`. Integrability of the kernel `1/(z - y)` on the disk
comes from `integrableOn_ball_of_norm_le_rpow` (it is `O(‖y - z‖⁻¹)`, and `1 < 2 = dim ℂ`).
-/

open MeasureTheory Metric Set intervalIntegral

@[expose] public section

noncomputable section

namespace FourierJordan

/-- The Cauchy kernel `y ↦ 1/(z - y)` is integrable on every disk. -/
theorem kernel_integrableOn (z : ℂ) (R : ℝ) :
    IntegrableOn (fun y : ℂ => 1 / (z - y)) (ball 0 R) := by
  set r := R + ‖z‖ with hr
  have h0 : IntegrableOn (fun w : ℂ => 1 / w) (ball 0 r) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) ?_ ?_ ?_ ?_
    · rw [Complex.finrank_real_complex]; norm_num
    · rw [Complex.finrank_real_complex]; norm_num
    · exact Filter.Eventually.of_forall fun x => by
        rw [norm_div, norm_one, Real.rpow_neg_one, one_mul, one_div]
    · exact (measurable_const.div measurable_id).aestronglyMeasurable
  have h1 : Integrable (indicator (ball 0 r) (fun w : ℂ => 1 / w)) :=
    h0.integrable_indicator measurableSet_ball
  have h2 : Integrable (fun y : ℂ => indicator (ball 0 r) (fun w : ℂ => 1 / w) (z - y)) :=
    (integrable_comp_sub_left (indicator (ball 0 r) (fun w : ℂ => 1 / w)) z).2 h1
  refine h2.integrableOn.congr_fun (fun y hy => ?_) measurableSet_ball
  have hy' : ‖y‖ < R := by simpa using hy
  have : z - y ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    calc ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le _ _
      _ < r := by rw [hr]; linarith
  simp [indicator_of_mem this]

/-- `e^{iθ}` in rectangular form. -/
theorem ex'_one_eq (θ : ℝ) : ex' 1 θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  unfold ex'
  rw [show (((((1 : ℤ) : ℝ) * θ : ℝ) : ℂ)) = (θ : ℂ) by simp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem ex'_one_periodic : Function.Periodic (ex' 1) (2 * Real.pi) := by
  intro θ
  unfold ex'
  rw [show (((((1 : ℤ) : ℝ) * (θ + 2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      (((((1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I by
    push_cast; ring]
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The angular integral over `(-π, π)` equals the one over `[0, 2π]`. -/
theorem integral_Ioo_eq {z : ℂ} {r : ℝ} :
    ∫ θ in Ioo (-Real.pi) Real.pi, 1 / (z - (r : ℂ) * ex' 1 θ) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, 1 / (z - (r : ℂ) * ex' 1 θ) := by
  have hper : Function.Periodic (fun θ : ℝ => 1 / (z - (r : ℂ) * ex' 1 θ)) (2 * Real.pi) := by
    intro θ
    simp only [ex'_one_periodic θ]
  have e : Real.pi = -Real.pi + 2 * Real.pi := by ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos])]
  calc ∫ θ in (-Real.pi)..Real.pi, 1 / (z - (r : ℂ) * ex' 1 θ)
      = ∫ θ in (-Real.pi)..(-Real.pi + 2 * Real.pi), 1 / (z - (r : ℂ) * ex' 1 θ) := by
        rw [← e]
    _ = ∫ θ in (0 : ℝ)..(0 + 2 * Real.pi), 1 / (z - (r : ℂ) * ex' 1 θ) :=
        hper.intervalIntegral_add_eq (-Real.pi) 0
    _ = ∫ θ in (0 : ℝ)..2 * Real.pi, 1 / (z - (r : ℂ) * ex' 1 θ) := by rw [zero_add]

/-- The Cauchy kernel truncated to the disk `B(0, R)`. -/
def kernelDisk (z : ℂ) (R : ℝ) : ℂ → ℂ := indicator (ball 0 R) (fun y => 1 / (z - y))

theorem measurable_kernelDisk (z : ℂ) (R : ℝ) : Measurable (kernelDisk z R) :=
  (measurable_const.div (measurable_const.sub measurable_id)).indicator measurableSet_ball

theorem integrable_kernelDisk (z : ℂ) (R : ℝ) : Integrable (kernelDisk z R) :=
  (kernel_integrableOn z R).integrable_indicator measurableSet_ball

/-- The integrand in polar coordinates `(r, θ)`. -/
def polarG (z : ℂ) (R : ℝ) (p : ℝ × ℝ) : ℂ := p.1 • kernelDisk z R (Complex.polarCoord.symm p)

theorem integrableOn_polarG (z : ℂ) (R : ℝ) :
    IntegrableOn (polarG z R) Complex.polarCoord.target := by
  have hmeas : Measurable (polarG z R) := by
    unfold polarG
    refine measurable_fst.smul ((measurable_kernelDisk z R).comp ?_)
    exact Complex.measurableEquivRealProd.symm.measurable.comp
      continuous_polarCoord_symm.measurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hl := Complex.lintegral_comp_polarCoord_symm (fun y => ‖kernelDisk z R y‖ₑ)
  have hfin := (integrable_kernelDisk z R).2
  have heq : ∫⁻ p in Complex.polarCoord.target, ‖polarG z R p‖ₑ =
      ∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 •
        ‖kernelDisk z R (Complex.polarCoord.symm p)‖ₑ := by
    refine setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet (fun p hp => ?_)
    have hp1 : 0 ≤ p.1 := by
      rw [Complex.polarCoord_target] at hp
      exact (le_of_lt hp.1)
    rw [polarG, eNorm_smul, Real.eNorm_of_nonneg hp1, smul_eq_mul]
  change ∫⁻ p in Complex.polarCoord.target, ‖polarG z R p‖ₑ < ⊤
  rw [heq]
  exact hl.trans_lt hfin

theorem polarG_apply {z : ℂ} {R r : ℝ} (θ : ℝ) (hr : 0 < r) :
    polarG z R (r, θ) =
      if r < R then (r : ℂ) * (1 / (z - (r : ℂ) * ex' 1 θ)) else 0 := by
  have hn : ‖(r : ℂ) * ex' 1 θ‖ = r := by
    rw [norm_mul, norm_ex', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  unfold polarG kernelDisk
  rw [Complex.polarCoord_symm_apply]
  simp only
  rw [← ex'_one_eq, Complex.real_smul]
  by_cases h : r < R
  · have hm : (r : ℂ) * ex' 1 θ ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hn]; exact h
    rw [indicator_of_mem hm, ite_eq_left h]
  · have hm : (r : ℂ) * ex' 1 θ ∉ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, hn]; exact h
    rw [indicator_of_notMem hm, ite_eq_right h, mul_zero]

theorem inner_polar {z : ℂ} {R r : ℝ} (hr : 0 < r) :
    ∫ θ in Ioo (-Real.pi) Real.pi, polarG z R (r, θ) =
      if r < R then (r : ℂ) * ∫ θ in (0 : ℝ)..2 * Real.pi, 1 / (z - (r : ℂ) * ex' 1 θ)
      else 0 := by
  simp_rw [polarG_apply _ hr]
  by_cases h : r < R
  · simp only [ite_eq_left h]
    rw [MeasureTheory.integral_const_mul, integral_Ioo_eq]
  · simp [h]

theorem radial_value {z : ℂ} {R r : ℝ} (hz0 : z ≠ 0) (hzR : ‖z‖ < R) (hr : 0 < r)
    (hne : r ≠ ‖z‖) :
    ∫ θ in Ioo (-Real.pi) Real.pi, polarG z R (r, θ) =
      indicator (Ioo 0 ‖z‖) (fun r : ℝ => (r : ℂ) * (((2 * Real.pi : ℝ) : ℂ) / z)) r := by
  rw [inner_polar hr]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left (h.trans hzR), integral_inv_sub_of_lt hr.le h,
      indicator_of_mem (show r ∈ Ioo 0 ‖z‖ from ⟨hr, h⟩)]
  · rw [indicator_of_notMem (show r ∉ Ioo 0 ‖z‖ from fun hm => absurd hm.2 (not_lt.2 h.le))]
    by_cases hrR : r < R
    · rw [ite_eq_left hrR, integral_inv_sub_of_gt hz0 h, mul_zero]
    · rw [ite_eq_right hrR]

/-- **Cauchy transform of a disk.** For `z ≠ 0` with `‖z‖ < R`,
`∫_{B(0,R)} dA(y) / (z - y) = π · conj z`. -/
theorem cauchy_transform_disk {z : ℂ} {R : ℝ} (hz0 : z ≠ 0) (hzR : ‖z‖ < R) :
    ∫ y in ball (0 : ℂ) R, 1 / (z - y) = ((Real.pi : ℝ) : ℂ) * (starRingEnd ℂ) z := by
  have h1 : ∫ y in ball (0 : ℂ) R, 1 / (z - y) = ∫ y, kernelDisk z R y := by
    rw [kernelDisk, MeasureTheory.integral_indicator measurableSet_ball]
  rw [h1, ← Complex.integral_comp_polarCoord_symm]
  have hG := integrableOn_polarG z R
  rw [Complex.polarCoord_target] at hG
  change ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 • kernelDisk z R
    (Complex.polarCoord.symm p) = _
  simp only [Measure.volume_eq_prod] at hG ⊢
  have hprod := setIntegral_prod (polarG z R) hG
  have hfun : (fun p : ℝ × ℝ => p.1 • kernelDisk z R (Complex.polarCoord.symm p)) =
      polarG z R := rfl
  rw [hfun, hprod]
  have hout : ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, polarG z R (r, θ) =
      ∫ r in Ioi (0 : ℝ),
        indicator (Ioo 0 ‖z‖) (fun r : ℝ => (r : ℂ) * (((2 * Real.pi : ℝ) : ℂ) / z)) r := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(Set.countable_singleton ‖z‖).ae_notMem volume] with r hrz hr
    exact radial_value hz0 hzR hr (by simpa using hrz)
  rw [hout, setIntegral_indicator measurableSet_Ioo]
  have hset : Ioi (0 : ℝ) ∩ Ioo 0 ‖z‖ = Ioo 0 ‖z‖ :=
    inter_eq_right.2 (fun x hx => hx.1)
  rw [hset, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (norm_nonneg z), intervalIntegral.integral_mul_const]
  have hid : ∫ r in (0 : ℝ)..‖z‖, (r : ℂ) = ((‖z‖ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, integral_id]
    push_cast
    ring
  rw [hid]
  have hz2 : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hzn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz0
  have hc : (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) / z := by
    rw [eq_div_iff hz0, mul_comm, hz2]
  rw [hc]
  push_cast
  field_simp

end FourierJordan

end

end
