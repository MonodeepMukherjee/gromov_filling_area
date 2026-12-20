module

public import GromovFillingArea.StereographicHemisphere

@[expose] public section

noncomputable section
namespace GromovFillingArea.KahlerRicci

open Real MeasureTheory intervalIntegral GromovFillingArea.PullbackMetric

def kahlerEinsteinLogPotential (r : ℝ) : ℝ := Real.log (2 / (1 + r ^ 2))

theorem exp_kahlerEinsteinLogPotential (r : ℝ) :
    Real.exp (kahlerEinsteinLogPotential r) = stereoLam r 0 := by
  unfold kahlerEinsteinLogPotential stereoLam; rw [Real.exp_log (by positivity)]

def hermitianMetricForm (u : ℝ → ℝ → ℝ) : FirstFundamentalForm :=
  conformalDiskForm (fun r θ => Real.exp (u r θ))

lemma hermitian_areaDensity_ge_stereo (u : ℝ → ℝ → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (hu : kahlerEinsteinLogPotential r ≤ u r θ) :
    stereoRadialDensity r ≤ areaDensity (hermitianMetricForm u) r θ := by
  have hexp : stereoLam r 0 ≤ Real.exp (u r θ) := by
    rw [← exp_kahlerEinsteinLogPotential r]; exact Real.exp_le_exp.mpr hu
  have hlam_pos : 0 < stereoLam r 0 := by unfold stereoLam; positivity
  unfold areaDensity hermitianMetricForm conformalDiskForm; rw [sq, zero_mul, sub_zero]
  have hsq : (stereoRadialDensity r) ^ 2 ≤ (Real.exp (u r θ)) ^ 2 * ((Real.exp (u r θ)) ^ 2 * r ^ 2) := by
    have h1 : (stereoLam r 0) ^ 2 ≤ (Real.exp (u r θ)) ^ 2 := by gcongr
    have h2 : (stereoRadialDensity r) ^ 2 = (stereoLam r 0) ^ 2 * ((stereoLam r 0) ^ 2 * r ^ 2) := by
      unfold stereoRadialDensity stereoLam
      have hden : 0 < 1 + r ^ 2 := by positivity
      field_simp
      ring
    rw [h2]; gcongr
  exact Real.le_sqrt_of_sq_le hsq

theorem kahler_potential_area_ge_two_pi (u : ℝ → ℝ → ℝ)
    (hu : ∀ r θ, 0 ≤ r → r ≤ 1 → kahlerEinsteinLogPotential r ≤ u r θ)
    (h_inner_int : ∀ r, 0 ≤ r → r ≤ 1 →
      IntervalIntegrable (fun θ => areaDensity (hermitianMetricForm u) r θ) volume 0 (2 * Real.pi))
    (h_outer_int :
      IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm u) r θ) volume 0 1) :
    2 * Real.pi ≤
      ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), areaDensity (hermitianMetricForm u) r θ := by
  conv_lhs => rw [← stereographic_hemisphere_area_eq_two_pi]
  refine intervalIntegral.integral_mono_on zero_le_one ?_ h_outer_int ?_
  · refine ((continuous_stereoRadialDensity.intervalIntegrable 0 1).const_mul (2 * Real.pi)).congr ?_
    intro r hr
    rw [Set.uIoc_of_le (zero_le_one' ℝ)] at hr
    have h_eq : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        areaDensity (conformalDiskForm stereoLam) r θ = stereoRadialDensity r :=
      fun θ _ => stereo_areaDensity_eq hr.1.le θ
    simp only [integral_congr h_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  · intro r hr
    refine intervalIntegral.integral_mono_on (by positivity)
      ((intervalIntegrable_const (c := stereoRadialDensity r)).congr
        (fun θ _ => (stereo_areaDensity_eq hr.1 θ).symm))
      (h_inner_int r hr.1 hr.2) ?_
    intro θ _; rw [stereo_areaDensity_eq hr.1 θ]
    exact hermitian_areaDensity_ge_stereo u hr.1 θ (hu r θ hr.1 hr.2)

end GromovFillingArea.KahlerRicci

namespace GromovFillingArea.KahlerRicci

open Real

/-- Radial antitone monotonicity of the Kähler–Einstein log-potential `u_KE(r) = log(2 / (1 + r²))`
    on `0 ≤ r₁ ≤ r₂`: `u_KE(r₂) ≤ u_KE(r₁)`. -/
theorem kahlerEinsteinLogPotential_antitone {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    kahlerEinsteinLogPotential r₂ ≤ kahlerEinsteinLogPotential r₁ := by
  unfold kahlerEinsteinLogPotential
  have hden₁ : 0 < 1 + r₁ ^ 2 := by positivity
  have hden₂ : 0 < 1 + r₂ ^ 2 := by positivity
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := by nlinarith
  have hdiv : 2 / (1 + r₂ ^ 2) ≤ 2 / (1 + r₁ ^ 2) := by
    exact div_le_div_of_nonneg_left (by norm_num) hden₁ (by linarith)
  exact Real.log_le_log (by positivity) hdiv

/-- Boundary lower bound on `r ∈ [0, 1]`: `0 ≤ kahlerEinsteinLogPotential r`, with equality at `r = 1`. -/
theorem kahlerEinsteinLogPotential_nonneg_on_unit {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ kahlerEinsteinLogPotential r := by
  have hmono := kahlerEinsteinLogPotential_antitone hr0 hr1
  have hat_one : kahlerEinsteinLogPotential 1 = 0 := by
    unfold kahlerEinsteinLogPotential
    norm_num
  linarith

end GromovFillingArea.KahlerRicci
