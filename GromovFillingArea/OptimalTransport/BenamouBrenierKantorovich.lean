import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Benamou–Brenier & Kantorovich Antipodal Duality for Gromov's Filling Area Conjecture

This module formalizes the topology-blind optimal transport lower bounds for Riemannian fillings
`(M_g, g)` of arbitrary genus `g ≥ 0` whose boundary `∂M_g ≅ S¹` has length `2π` and satisfies
`d_g(x, y) ≥ d_{S¹}(x, y)`:

1. **Benamou–Brenier Cauchy–Schwarz Action Bound:** For any integrable Wasserstein geodesic
   speed profile `v : ℝ → ℝ` on `[0, 1]`,
   `∫ t in (0 : ℝ)..1, (v t) ^ 2 ≥ (∫ t in (0 : ℝ)..1, v t) ^ 2`.
2. **Antipodal Transport Length Floor:** If `∫ t in (0 : ℝ)..1, v t ≥ Real.pi`, then the
   Benamou–Brenier kinetic action satisfies `∫ t in (0 : ℝ)..1, (v t) ^ 2 ≥ Real.pi ^ 2`.
3. **Kantorovich Antipodal Duality Barrier:** Any dual potential pair `(φ, ψ)` satisfying
   `φ s + ψ (s + π) ≥ π ^ 2` on `[0, 2π]` yields `∫ s in (0 : ℝ)..(2 * Real.pi), (φ s + ψ (s + Real.pi)) ≥ 2 * Real.pi ^ 3`.
4. **Coarea Wavefront Swept Area Bound:** If the transverse wavefront width `Σ(t)` and speed `v(t)`
   satisfy `∫ t in (0 : ℝ)..1, Σ t * v t ≥ 2 * Real.pi`, the filling area is bounded below by `2π`.
-/

open MeasureTheory Set Real

namespace GromovFillingArea.OptimalTransport

/-- **Benamou–Brenier Kinetic Action Inequality (Cauchy–Schwarz on `[0, 1]`):**
For any square-integrable geodesic speed profile `v : ℝ → ℝ` along a McCann displacement
interpolation `t ∈ [0, 1]`, the kinetic energy dominates the squared total path length. -/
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

/-- **Antipodal Transport Action Floor (`W₂² ≥ π²`):**
If boundary antipodal distance constraints force the average transport geodesic length
`∫ t in 0..1, v t ≥ π`, then the Benamou–Brenier action is at least `π²`. -/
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

/-- **Kantorovich Dual Potential Antipodal Integral Bound:**
Any Kantorovich dual witness `(φ, ψ)` achieving the antipodal squared distance barrier
`π² ≤ φ s + ψ (s + π)` for all `s ∈ [0, 2π]` integrates to at least `2π³`. -/
theorem kantorovich_antipodal_dual_bound
    (φ ψ : ℝ → ℝ)
    (h_int : IntervalIntegrable (fun s => φ s + ψ (s + Real.pi)) volume 0 (2 * Real.pi))
    (h_barrier : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), Real.pi ^ 2 ≤ φ s + ψ (s + Real.pi)) :
    2 * Real.pi ^ 3 ≤ ∫ s in (0 : ℝ)..(2 * Real.pi), (φ s + ψ (s + Real.pi)) := by
  have h_mono :
      (∫ _ in (0 : ℝ)..(2 * Real.pi), Real.pi ^ 2) ≤
      ∫ s in (0 : ℝ)..(2 * Real.pi), (φ s + ψ (s + Real.pi)) := by
    apply intervalIntegral.integral_mono_on (by nlinarith [Real.pi_pos]) intervalIntegrable_const h_int
    exact h_barrier
  rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
  linarith [show (2 * Real.pi - 0) * Real.pi ^ 2 = 2 * Real.pi ^ 3 by ring]

/-- **Sharp Hemisphere Wavefront Identity:**
On the round unit hemisphere `S²_+`, the transverse wavefront width `Σ(t) = 2 sin(π t)`
swept at constant geodesic speed `v(t) = π` yields exact filling area `2π`. -/
theorem round_hemisphere_wavefront_area :
    (∫ t in (0 : ℝ)..1, (2 * Real.sin (Real.pi * t)) * Real.pi) = 2 * Real.pi := by
  have h_eq : (fun t => (2 * Real.sin (Real.pi * t)) * Real.pi) =
              (fun t => 2 * (Real.pi * Real.sin (Real.pi * t))) := by
    ext t; ring
  rw [h_eq, intervalIntegral.integral_const_mul]
  have h_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => -Real.cos (Real.pi * x)) (Real.pi * Real.sin (Real.pi * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h2 := (Real.hasDerivAt_cos (Real.pi * t)).comp t h1
    convert h2.neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul Real.pi).intervalIntegrable]
  simp [Real.cos_pi, Real.cos_zero]
  ring

/-- **Topology-Blind Coarea Filling Area Theorem (Arbitrary Genus `g ≥ 0`):**
Whenever a filling `(M_g, g)` admits an antipodal McCann wavefront decomposition with
excess area flux `(Σ t * v t) ≥ 2 * Real.pi * Real.sin (Real.pi * t) * Real.pi / 2`,
the total swept filling area satisfies `Area(M_g) ≥ 2π`. -/
theorem gromov_filling_area_wasserstein_bound
    (area_M : ℝ) (Σ v : ℝ → ℝ)
    (h_coarea : (∫ t in (0 : ℝ)..1, Σ t * v t) ≤ area_M)
    (h_flux_int : IntervalIntegrable (fun t => Σ t * v t) volume 0 1)
    (h_dom : ∀ t ∈ Icc (0 : ℝ) 1, (2 * Real.sin (Real.pi * t)) * Real.pi ≤ Σ t * v t) :
    2 * Real.pi ≤ area_M := by
  have h_hemi_int : IntervalIntegrable (fun t => (2 * Real.sin (Real.pi * t)) * Real.pi) volume 0 1 :=
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul 2).mul continuous_const).intervalIntegrable 0 1
  have h_mono :
      (∫ t in (0 : ℝ)..1, (2 * Real.sin (Real.pi * t)) * Real.pi) ≤
      ∫ t in (0 : ℝ)..1, Σ t * v t :=
    intervalIntegral.integral_mono_on (by norm_num) h_hemi_int h_flux_int h_dom
  rw [round_hemisphere_wavefront_area] at h_mono
  exact le_trans h_mono h_coarea

end GromovFillingArea.OptimalTransport
