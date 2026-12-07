/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.StereographicPu
public import GromovFillingArea.ConformalDiskArea
public import GromovFillingArea.ConformalEightBound
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Pu's `2π` for the polar unit-disk model, without the tail-inradius hypothesis

`ConformalDiskFilling` measures a conformal disk `λ(r, θ)² (dr² + r² dθ²)` by the real number
`2π ∫₀¹ r · angularMean (λ(r, ·)²) dr` and bounds it by `2π` under the radial *tail-inradius*
hypothesis `π/2 - 2 arctan r ≤ ∫_r^1 angularMean (λ(s, ·)) ds`. This module derives the same
bound from Pu's inequality (`PuCrofton.conformal_hemisphere_area_ge_two_pi`) instead: the only
hypothesis is that every great semicircle of the hemisphere (every projective line of the
affine `RP²` chart) has length `≥ π`. No radial hypothesis is needed.

## The chart change

The unit disk is the stereographic chart of the hemisphere and `ℂ` is its gnomonic (affine `RP²`)
chart, related by `w = toDisk z = z / (1 + √(1 + |z|²))` (`StereographicPu`). For a polar
factor `λ(r, θ)` let `diskFactor λ w = λ(|w|, arg w)`. The conformal factor of the same metric
relative to the round metric, read in the affine chart, is

`ρ(z) = λ(|w|, arg z) · (1 + |w|²) / 2`, `|w| = |z| / (1 + √(1 + |z|²))`

(`polarGnomonicFactor_apply`; note `arg w = arg z`).

## Main results

* `lintegral_ball_eq_polar`: `∫_𝔻 f = ∫_{(0,1) × (-π,π)} r f(r e^{iθ})`.
* `lintegral_diskFactor_sq`: for continuous `λ`, `2π`-periodic in `θ`,
  `∫_𝔻 λ(|w|, arg w)² = 2π ∫₀¹ r · angularMean (λ(r, ·)²) dr`.
* `conformalArea_polarGnomonicFactor`: `conformalArea ρ` is the polar-model area.
* `two_pi_le_polar_conformal_area`: **if every projective line has `ρ`-length `≥ π`, then
  `2π ≤ 2π ∫₀¹ r · angularMean (λ(r, ·)²) dr`.**
* `gromov_eight_of_polar_lineLength`: `gromov_conjecture_for_conformal_disk` with the
  tail-inradius hypothesis replaced by the line-length hypothesis.
* `polarGnomonicFactor_hemisphere`, `hemisphere_polar_lineLength`: non-vacuity. The round
  hemisphere `λ = 2 / (1 + r²)` has `ρ ≡ 1`, every line of length exactly `π`, and area `2π`.
-/

open MeasureTheory Set Real Filter Metric
open scoped ENNReal

@[expose] public section

noncomputable section

namespace StereographicPuBridge

open PuCrofton StereographicPu

/-! ### Polar factors -/

/-- The Cartesian factor `w ↦ λ(|w|, arg w)` of a polar factor `λ(r, θ)` on the unit disk. -/
def diskFactor (lam : ℝ → ℝ → ℝ) (w : ℂ) : ℝ := lam ‖w‖ (Complex.arg w)

/-- The conformal factor `ρ` relative to the round metric, in the affine `RP²` chart, of the
polar disk metric `λ(r, θ)² |dw|²`. -/
def polarGnomonicFactor (lam : ℝ → ℝ → ℝ) : ℂ → ℝ≥0∞ := gnomonicFactor (diskFactor lam)

theorem measurable_diskFactor {lam : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry lam)) :
    Measurable (diskFactor lam) := by
  have h : Measurable fun w : ℂ => (‖w‖, Complex.arg w) :=
    continuous_norm.measurable.prodMk Complex.measurable_arg
  exact hc.measurable.comp h

theorem measurable_polarGnomonicFactor {lam : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry lam)) : Measurable (polarGnomonicFactor lam) := by
  have hd := (measurable_diskFactor hc).comp continuous_toDisk.measurable
  have h2 : Measurable fun z : ℂ => 1 + ‖toDisk z‖ ^ 2 :=
    measurable_const.add ((continuous_norm.comp continuous_toDisk).measurable.pow_const 2)
  exact ENNReal.measurable_ofReal.comp ((hd.mul h2).div_const 2)

/-- `toDisk` preserves the argument. -/
theorem arg_toDisk (z : ℂ) : Complex.arg (toDisk z) = Complex.arg z := by
  have hpos : 0 < (1 + √(1 + ‖z‖ ^ 2))⁻¹ := inv_pos.2 (by positivity)
  rw [toDisk, Complex.real_smul, Complex.arg_real_mul _ hpos]

/-- **The chart change.** `ρ(z) = λ(|w|, arg z) (1 + |w|²) / 2` with `w = toDisk z`. -/
theorem polarGnomonicFactor_apply (lam : ℝ → ℝ → ℝ) (z : ℂ) :
    polarGnomonicFactor lam z = ENNReal.ofReal
      (lam (‖z‖ / (1 + √(1 + ‖z‖ ^ 2))) (Complex.arg z) *
        (1 + (‖z‖ / (1 + √(1 + ‖z‖ ^ 2))) ^ 2) / 2) := by
  rw [polarGnomonicFactor, gnomonicFactor, diskFactor, arg_toDisk, norm_toDisk]

/-- `diskFactor λ (r e^{iθ}) = λ(r, θ)` on the polar target `r > 0`, `θ ∈ (-π, π)`. -/
theorem diskFactor_polarCoord_symm (lam : ℝ → ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Complex.polarCoord.target) :
    diskFactor lam (Complex.polarCoord.symm p) = lam p.1 p.2 := by
  have h := Complex.polarCoord.right_inv hp
  rw [Complex.polarCoord_apply] at h
  rw [diskFactor]
  exact congrArg₂ lam (congrArg Prod.fst h) (congrArg Prod.snd h)

/-! ### Polar coordinates on the unit disk -/

theorem polar_disk_eq :
    Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π = Complex.polarCoord.target ∩ (Iio 1 ×ˢ univ) := by
  ext ⟨r, θ⟩
  simp only [Complex.polarCoord_target, mem_inter_iff, mem_prod, mem_Ioo, mem_Ioi, mem_Iio,
    mem_univ, and_true]
  tauto

/-- **Polar coordinates on the unit disk.** -/
theorem lintegral_ball_eq_polar (f : ℂ → ℝ≥0∞) :
    ∫⁻ w in ball (0 : ℂ) 1, f w =
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π,
        ENNReal.ofReal p.1 * f (Complex.polarCoord.symm p) := by
  have hS : MeasurableSet (Iio (1 : ℝ) ×ˢ (univ : Set ℝ)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm,
    polar_disk_eq, inter_comm, ← Measure.restrict_restrict hS, ← lintegral_indicator hS]
  refine setLIntegral_congr_fun
    (Complex.polarCoord_target ▸ measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  have hp1 : 0 < p.1 := hp.1
  have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
  by_cases h1 : p.1 < 1
  · have hb : Complex.polarCoord.symm p ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hnorm]
      exact h1
    have hq : p ∈ Iio (1 : ℝ) ×ˢ (univ : Set ℝ) := ⟨h1, mem_univ _⟩
    rw [indicator_of_mem hb, indicator_of_mem hq, smul_eq_mul]
  · have hb : Complex.polarCoord.symm p ∉ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hnorm]
      exact h1
    have hq : p ∉ Iio (1 : ℝ) ×ˢ (univ : Set ℝ) := fun h => h1 h.1
    rw [indicator_of_notMem hb, indicator_of_notMem hq, smul_zero]

/-! ### The polar area -/

variable {lam : ℝ → ℝ → ℝ}

/-- The angular integral `∫_{(-π, π)} λ(r, θ)² dθ` of a `2π`-periodic `λ` is over `[0, 2π]`. -/
theorem setIntegral_Ioo_eq (hper : ∀ r θ, lam r (θ + 2 * π) = lam r θ) (r : ℝ) :
    ∫ θ in Ioo (-π) π, lam r θ ^ 2 = ∫ θ in (0 : ℝ)..(2 * π), lam r θ ^ 2 := by
  have hP : Function.Periodic (fun θ => lam r θ ^ 2) (2 * π) := fun θ => by
    simp only [hper]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  have h := hP.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h
  exact h

theorem continuous_slice (hc : Continuous (Function.uncurry lam)) (r : ℝ) :
    Continuous fun θ => lam r θ := hc.comp (Continuous.prodMk_right r)

/-- The radial profile `G(r) = r ∫₀^{2π} λ(r, θ)² dθ`. -/
def radialProfile (lam : ℝ → ℝ → ℝ) (r : ℝ) : ℝ := r * ∫ θ in (0 : ℝ)..(2 * π), lam r θ ^ 2

theorem continuous_radialProfile (hc : Continuous (Function.uncurry lam)) :
    Continuous (radialProfile lam) := by
  have h : Continuous (Function.uncurry fun r θ => lam r θ ^ 2) := hc.pow 2
  exact continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    h 0 (2 * π))

theorem radialProfile_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ radialProfile lam r :=
  mul_nonneg hr (intervalIntegral.integral_nonneg (by linarith [pi_pos])
    fun θ _ => sq_nonneg _)

theorem radialProfile_eq (r : ℝ) :
    radialProfile lam r = 2 * π * (r * angularMean fun θ => lam r θ ^ 2) := by
  rw [radialProfile, angularMean]
  field_simp

/-- The inner (angular) integral at a fixed radius. -/
theorem lintegral_angular (hc : Continuous (Function.uncurry lam))
    (hper : ∀ r θ, lam r (θ + 2 * π) = lam r θ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (r * lam r θ ^ 2) =
      ENNReal.ofReal (radialProfile lam r) := by
  have hcont : Continuous fun θ => r * lam r θ ^ 2 :=
    continuous_const.mul ((continuous_slice hc r).pow 2)
  have hint : IntegrableOn (fun θ => r * lam r θ ^ 2) (Ioo (-π) π) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (-π) π)] fun θ => r * lam r θ ^ 2 :=
    ae_of_all _ fun θ => mul_nonneg hr (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    setIntegral_Ioo_eq hper, radialProfile]

/-- **Polar area of the unit disk.**
`∫_𝔻 λ(|w|, arg w)² = 2π ∫₀¹ r · angularMean (λ(r, ·)²) dr`. -/
theorem lintegral_diskFactor_sq (hc : Continuous (Function.uncurry lam))
    (hper : ∀ r θ, lam r (θ + 2 * π) = lam r θ) :
    ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (diskFactor lam w ^ 2) =
      ENNReal.ofReal
        (2 * π * ∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean fun θ => lam r θ ^ 2) := by
  set A : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.1 * lam p.1 p.2 ^ 2) with hA_def
  have hAm : Measurable A :=
    ENNReal.measurable_ofReal.comp (continuous_fst.mul (hc.pow 2)).measurable
  have hS : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target := by
    rw [polar_disk_eq]
    exact inter_subset_left
  have h1 : ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 * ENNReal.ofReal (diskFactor lam (Complex.polarCoord.symm p) ^ 2) =
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π, A p := by
    refine setLIntegral_congr_fun hS fun p hp => ?_
    rw [diskFactor_polarCoord_symm lam (hsub hp), hA_def, ← ENNReal.ofReal_mul hp.1.1.le]
  have hint : IntegrableOn (radialProfile lam) (Ioo 0 1) :=
    ((continuous_radialProfile hc).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] radialProfile lam :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => radialProfile_nonneg hr.1.le
  rw [lintegral_ball_eq_polar, h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hAm.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioo fun r hr => lintegral_angular hc hper hr.1.le,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioc_eq_integral_Ioo.symm,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_const_mul]
  congr 1
  exact intervalIntegral.integral_congr fun r _ => radialProfile_eq r

/-- **The conformal area of `ρ` is the polar-model area.** -/
theorem conformalArea_polarGnomonicFactor (hc : Continuous (Function.uncurry lam))
    (hper : ∀ r θ, lam r (θ + 2 * π) = lam r θ)
    (hnn : ∀ r ∈ Ico (0 : ℝ) 1, ∀ θ, 0 ≤ lam r θ) :
    conformalArea (polarGnomonicFactor lam) =
      ENNReal.ofReal
        (2 * π * ∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean fun θ => lam r θ ^ 2) := by
  rw [polarGnomonicFactor, conformalArea_gnomonicFactor (diskFactor lam) fun w hw =>
    hnn _ ⟨norm_nonneg w, mem_ball_zero_iff.1 hw⟩ _]
  exact lintegral_diskFactor_sq hc hper

/-! ### Pu's inequality for the polar model -/

/-- **`2π` for the polar unit-disk model, without the tail-inradius hypothesis.** If every
great semicircle of the hemisphere (every projective line of the affine `RP²` chart) has
`ρ`-length `≥ π`, then `2π ≤ 2π ∫₀¹ r · angularMean (λ(r, ·)²) dr`. -/
theorem two_pi_le_polar_conformal_area (hc : Continuous (Function.uncurry lam))
    (hper : ∀ r θ, lam r (θ + 2 * π) = lam r θ)
    (hnn : ∀ r ∈ Ico (0 : ℝ) 1, ∀ θ, 0 ≤ lam r θ)
    (hlen : ∀ p φ, ENNReal.ofReal π ≤ lineLength (polarGnomonicFactor lam) p φ) :
    2 * π ≤ 2 * π * ∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean fun θ => lam r θ ^ 2 := by
  have h := conformal_hemisphere_area_ge_two_pi _ (measurable_polarGnomonicFactor hc) hlen
  rw [conformalArea_polarGnomonicFactor hc hper hnn] at h
  have hX : 0 ≤ 2 * π * ∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean fun θ => lam r θ ^ 2 := by
    have h2 := lintegral_diskFactor_sq hc hper
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_nonneg zero_le_one fun r hr => ?_
    rw [← radialProfile_eq]
    exact radialProfile_nonneg hr.1
  exact (ENNReal.ofReal_le_ofReal_iff hX).1 h

/-- **`gromov_conjecture_for_conformal_disk` without the tail-inradius hypothesis.** The
radial tail hypothesis is replaced by Pu's line-length hypothesis on the hemisphere. -/
theorem gromov_eight_of_polar_lineLength {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (hc : Continuous (Function.uncurry lam))
    (hper : ∀ r θ, lam r (θ + 2 * π) = lam r θ)
    (hnn : ∀ r ∈ Ico (0 : ℝ) 1, ∀ θ, 0 ≤ lam r θ)
    (hlen : ∀ p φ, ENNReal.ofReal π ≤ lineLength (polarGnomonicFactor lam) p φ)
    (h_area : ENNReal.ofReal
        ((4 / π) *
          (2 * π * (∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean (fun θ => (lam r θ) ^ 2)))) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M)) :
    (8 : ℝ≥0∞) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  refine le_trans ?_ h_area
  rw [eight_eq_four_div_pi_mul_two_pi, ← ENNReal.ofReal_mul (by positivity [pi_pos])]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (two_pi_le_polar_conformal_area hc hper hnn hlen)
      (by positivity [pi_pos]))

/-! ### From an isometric boundary to the line-length hypothesis -/

/-- The length of a differentiable path `γ` in the unit disk for the conformal metric
`λ(|w|, arg w)² |dw|²`. -/
def pathLength (lam : ℝ → ℝ → ℝ) (γ : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (diskFactor lam (γ t)) * ENNReal.ofReal ‖deriv γ t‖

/-- **Antipodal boundary condition of an isometric filling.** The boundary circle carries its
intrinsic metric, so `e^{iθ}` and `-e^{iθ}` are at distance `π` in the filling. Hence every
differentiable path inside the open disk running from `-a` to `a` (`|a| = 1`) has length `≥ π`
for the filling metric (the filling distance is the infimum of such lengths). -/
def AntipodalBoundary (lam : ℝ → ℝ → ℝ) : Prop :=
  ∀ a : ℂ, ‖a‖ = 1 → ∀ γ : ℝ → ℂ, (∀ t, γ t ∈ ball (0 : ℂ) 1) →
    (∀ t, DifferentiableAt ℝ γ t) → Filter.Tendsto γ Filter.atBot (nhds (-a)) →
    Filter.Tendsto γ Filter.atTop (nhds a) → ENNReal.ofReal π ≤ pathLength lam γ

/-- **Stereographic speed identity.** On a line, `ρ · round speed = λ(curve) · |curve'|`. -/
theorem lineLength_eq_pathLength
    (hnn : ∀ r ∈ Ico (0 : ℝ) 1, ∀ θ, 0 ≤ lam r θ) (p φ : ℝ) :
    lineLength (polarGnomonicFactor lam) p φ = pathLength lam (curve p φ) := by
  unfold lineLength pathLength
  refine lintegral_congr fun τ => ?_
  have hb : ‖curve p φ τ‖ < 1 := mem_ball_zero_iff.1 (curve_mem_ball p φ τ)
  have hl : 0 ≤ diskFactor lam (curve p φ τ) :=
    hnn _ ⟨norm_nonneg _, hb⟩ _
  have h1 : 0 ≤ diskFactor lam (toDisk (linePt p φ τ)) *
      (1 + ‖toDisk (linePt p φ τ)‖ ^ 2) / 2 :=
    div_nonneg (mul_nonneg hl (by positivity)) (by norm_num)
  rw [(hasDerivAt_curve p φ τ).deriv, norm_curveDeriv, polarGnomonicFactor, gnomonicFactor,
    ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul hl]
  congr 1
  simp only [curve]
  ring

/-- **Every projective line of an isometric filling has length `≥ π`.** The line `ℓ(p, φ)` joins
the antipodal boundary points `∓ e^{iφ} i` of the unit circle. -/
theorem pi_le_lineLength (hnn : ∀ r ∈ Ico (0 : ℝ) 1, ∀ θ, 0 ≤ lam r θ)
    (hiso : AntipodalBoundary lam) (p φ : ℝ) :
    ENNReal.ofReal π ≤ lineLength (polarGnomonicFactor lam) p φ := by
  rw [lineLength_eq_pathLength hnn]
  refine hiso ((Circle.exp φ : ℂ) * Complex.I) (by simp) (curve p φ) (curve_mem_ball p φ)
    (fun t => (hasDerivAt_curve p φ t).differentiableAt) ?_ ?_
  · exact tendsto_curve_atBot p φ
  · exact tendsto_curve_atTop p φ

/-- **Unconditional `2π` bound.** A conformal disk filling `λ(r, θ)² |dw|²` with isometric
boundary has area `≥ 2π`; no tail-inradius hypothesis. -/
theorem two_pi_le_of_antipodalBoundary (hc : Continuous (Function.uncurry lam))
    (hper : ∀ r θ, lam r (θ + 2 * π) = lam r θ)
    (hnn : ∀ r ∈ Ico (0 : ℝ) 1, ∀ θ, 0 ≤ lam r θ) (hiso : AntipodalBoundary lam) :
    2 * π ≤ 2 * π * ∫ r in (0 : ℝ)..(1 : ℝ), r * angularMean fun θ => lam r θ ^ 2 :=
  two_pi_le_polar_conformal_area hc hper hnn (pi_le_lineLength hnn hiso)

/-! ### Non-vacuity: the round hemisphere -/

/-- The round hemisphere `λ(r, θ) = 2 / (1 + r²)` is `ρ ≡ 1` in the affine chart. -/
theorem polarGnomonicFactor_hemisphere :
    polarGnomonicFactor (fun r _ => hemisphereConformalFactor r) = 1 := by
  funext z
  have hd : (0 : ℝ) < 1 + ‖toDisk z‖ ^ 2 := by positivity
  rw [polarGnomonicFactor, gnomonicFactor, diskFactor, hemisphereConformalFactor,
    Pi.one_apply, div_mul_cancel₀ (2 : ℝ) hd.ne', div_self two_ne_zero, ENNReal.ofReal_one]

/-- Every projective line of the round hemisphere has length exactly `π`. -/
theorem hemisphere_polar_lineLength (p φ : ℝ) :
    lineLength (polarGnomonicFactor fun r _ => hemisphereConformalFactor r) p φ =
      ENNReal.ofReal π := by
  rw [polarGnomonicFactor_hemisphere, lineLength_one]

/-- The hypotheses of `two_pi_le_polar_conformal_area` hold for the round hemisphere, whose
polar area is exactly `2π` (`hemisphere_conformal_area`): the bound is sharp. -/
theorem two_pi_le_hemisphere_polar_area :
    2 * π ≤ 2 * π * ∫ r in (0 : ℝ)..(1 : ℝ),
      r * angularMean fun _ => hemisphereConformalFactor r ^ 2 :=
  two_pi_le_polar_conformal_area (lam := fun r _ => hemisphereConformalFactor r)
    (by unfold hemisphereConformalFactor; fun_prop (disch := intros; positivity))
    (fun _ _ => rfl) (fun r _ _ => by unfold hemisphereConformalFactor; positivity)
    fun p φ => (hemisphere_polar_lineLength p φ).ge

end StereographicPuBridge
