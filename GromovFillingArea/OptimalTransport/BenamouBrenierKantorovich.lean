module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Benamou–Brenier action, Kantorovich dual bound and hemisphere wavefront area

* `benamou_brenier_cauchy_schwarz`, `antipodal_benamou_brenier_lower_bound`: a speed profile
  covering distance at least `π` in unit time has action at least `π²`.
* `kantorovich_antipodal_dual_bound`: the integrated antipodal dual barrier.
* `round_hemisphere_wavefront_area`: the wavefronts issuing from a boundary point of the round
  hemisphere sweep out area `2π`.
* `gromov_filling_area_wasserstein_bound`: a filling whose wavefront flux dominates the
  hemisphere's at every time has area at least `2π`.
-/

@[expose] public section

open MeasureTheory Set Real

namespace GromovFillingArea.OptimalTransport

theorem benamou_brenier_cauchy_schwarz
    (v : ℝ → ℝ)
    (hv_int : IntervalIntegrable v volume 0 1)
    (hv_sq : IntervalIntegrable (fun t => (v t) ^ 2) volume 0 1) :
    (∫ t in (0 : ℝ)..1, v t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (v t) ^ 2 := by
  have h_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (v t - ∫ s in (0 : ℝ)..1, v s) ^ 2 := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t _
    exact sq_nonneg _
  set m := ∫ s in (0 : ℝ)..1, v s
  have h_expand :
      (∫ t in (0 : ℝ)..1, (v t - m) ^ 2) =
      (∫ t in (0 : ℝ)..1, (v t) ^ 2) - 2 * m * (∫ t in (0 : ℝ)..1, v t) + m ^ 2 * (1 - 0) := by
    have h1 : (fun t => (v t - m) ^ 2) = (fun t => (v t) ^ 2 - 2 * m * v t + m ^ 2) := by
      ext t; ring
    rw [h1]
    have h_sub : IntervalIntegrable (fun t => (v t) ^ 2 - 2 * m * v t) volume 0 1 :=
      hv_sq.sub (hv_int.const_mul (2 * m))
    rw [intervalIntegral.integral_add h_sub intervalIntegrable_const,
        intervalIntegral.integral_sub hv_sq (hv_int.const_mul (2 * m)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp [smul_eq_mul]
  linarith

theorem antipodal_benamou_brenier_lower_bound
    (v : ℝ → ℝ)
    (hv_int : IntervalIntegrable v volume 0 1)
    (hv_sq : IntervalIntegrable (fun t => (v t) ^ 2) volume 0 1)
    (h_dist : Real.pi ≤ ∫ t in (0 : ℝ)..1, v t) :
    Real.pi ^ 2 ≤ ∫ t in (0 : ℝ)..1, (v t) ^ 2 := by
  have h_cs := benamou_brenier_cauchy_schwarz v hv_int hv_sq
  have h_sq : Real.pi ^ 2 ≤ (∫ t in (0 : ℝ)..1, v t) ^ 2 := by
    nlinarith [Real.pi_pos]
  exact le_trans h_sq h_cs

theorem kantorovich_antipodal_dual_bound
    (φ ψ : ℝ → ℝ)
    (h_int : IntervalIntegrable (fun s => φ s + ψ (s + Real.pi)) volume 0 (2 * Real.pi))
    (h_barrier : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), Real.pi ^ 2 ≤ φ s + ψ (s + Real.pi)) :
    2 * Real.pi ^ 3 ≤ ∫ s in (0 : ℝ)..(2 * Real.pi), (φ s + ψ (s + Real.pi)) := by
  have h_mono :
      (∫ _ in (0 : ℝ)..(2 * Real.pi), Real.pi ^ 2) ≤
      ∫ s in (0 : ℝ)..(2 * Real.pi), (φ s + ψ (s + Real.pi)) := by
    apply intervalIntegral.integral_mono_on (by nlinarith [Real.pi_pos])
      intervalIntegrable_const h_int
    exact h_barrier
  rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
  linarith [show (2 * Real.pi - 0) * Real.pi ^ 2 = 2 * Real.pi ^ 3 by ring]

/-- **Wavefront area of the round hemisphere.** The points at distance `π t` from a boundary
point form a half-circle of length `π sin (π t)` (its endpoints are only `2 sin (π t)` apart in
a straight line). The front moves at speed `π`, so it sweeps out area `2π` for `t ∈ [0, 1]`. -/
theorem round_hemisphere_wavefront_area :
    (∫ t in (0 : ℝ)..1, (Real.pi * Real.sin (Real.pi * t)) * Real.pi) = 2 * Real.pi := by
  have h_eq : (fun t => (Real.pi * Real.sin (Real.pi * t)) * Real.pi) =
              (fun t => Real.pi * (Real.pi * Real.sin (Real.pi * t))) := by
    ext t; ring
  rw [h_eq, intervalIntegral.integral_const_mul]
  have h_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => -Real.cos (Real.pi * x)) (Real.pi * Real.sin (Real.pi * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h2 := (Real.hasDerivAt_cos (Real.pi * t)).comp t h1
    have h3 : (fun x => -Real.cos (Real.pi * x)) =
        (fun x => -(Real.cos ∘ (fun y => Real.pi * y)) x) := rfl
    rw [h3]
    convert h2.neg using 1
    ring
  have h_int : IntervalIntegrable (fun t => Real.pi * Real.sin (Real.pi * t)) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul
      Real.pi).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int]
  simp only [mul_one, mul_zero, Real.cos_pi, Real.cos_zero]
  ring

/-- **Area bound from wavefront flux.** If the flux `width t * v t` is at least the hemisphere's
flux `π sin (π t) * π` at every time, and the coarea inequality holds, then `2π ≤ area_M`. The
flux hypothesis `h_dom` is assumed here, not derived from the filling condition. -/
theorem gromov_filling_area_wasserstein_bound
    (area_M : ℝ) (width v : ℝ → ℝ)
    (h_coarea : (∫ t in (0 : ℝ)..1, width t * v t) ≤ area_M)
    (h_flux_int : IntervalIntegrable (fun t => width t * v t) volume 0 1)
    (h_dom : ∀ t ∈ Icc (0 : ℝ) 1, (Real.pi * Real.sin (Real.pi * t)) * Real.pi ≤ width t * v t) :
    2 * Real.pi ≤ area_M := by
  have h_hemi_int : IntervalIntegrable
      (fun t => (Real.pi * Real.sin (Real.pi * t)) * Real.pi) volume 0 1 :=
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul Real.pi).mul
      continuous_const).intervalIntegrable 0 1
  have h_mono :
      (∫ t in (0 : ℝ)..1, (Real.pi * Real.sin (Real.pi * t)) * Real.pi) ≤
      ∫ t in (0 : ℝ)..1, width t * v t :=
    intervalIntegral.integral_mono_on (by norm_num) h_hemi_int h_flux_int h_dom
  rw [round_hemisphere_wavefront_area] at h_mono
  exact le_trans h_mono h_coarea

end GromovFillingArea.OptimalTransport
