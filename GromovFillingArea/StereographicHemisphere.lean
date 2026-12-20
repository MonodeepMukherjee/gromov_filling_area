module

public import GromovFillingArea.HemisphereConformalInstantiation

@[expose] public section

noncomputable section
namespace GromovFillingArea.PullbackMetric

open Real MeasureTheory intervalIntegral

def stereoLam (r _ : ℝ) : ℝ := 2 / (1 + r ^ 2)

def stereoRadialDensity (r : ℝ) : ℝ := 4 * r / (1 + r ^ 2) ^ 2

lemma one_add_sq_pos (r : ℝ) : 0 < 1 + r ^ 2 := by positivity

lemma stereo_areaDensity_eq {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    areaDensity (conformalDiskForm stereoLam) r θ = stereoRadialDensity r := by
  unfold areaDensity conformalDiskForm stereoLam stereoRadialDensity
  rw [sq, zero_mul, sub_zero]
  have hden : 0 < 1 + r ^ 2 := one_add_sq_pos r
  have hsq :
      (2 / (1 + r ^ 2)) ^ 2 * ((2 / (1 + r ^ 2)) ^ 2 * r ^ 2) =
        (4 * r / (1 + r ^ 2) ^ 2) ^ 2 := by
    field_simp
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

lemma hasDerivAt_stereo_antideriv (r : ℝ) :
    HasDerivAt (fun x => -2 / (1 + x ^ 2)) (stereoRadialDensity r) r := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
  have hne : 1 + r ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos r)
  have h2 := h1.inv hne
  convert h2.const_mul (-2 : ℝ) using 1
  · ext x; simp only [Pi.inv_apply]; ring
  · unfold stereoRadialDensity
    field_simp
    ring

lemma continuous_stereoRadialDensity : Continuous stereoRadialDensity := by
  unfold stereoRadialDensity
  exact (continuous_const.mul continuous_id).div
    ((continuous_const.add (continuous_id.pow 2)).pow 2)
    (fun x => pow_ne_zero 2 (ne_of_gt (one_add_sq_pos x)))

theorem stereo_radial_integral_eq_one :
    ∫ r in (0 : ℝ)..1, stereoRadialDensity r = 1 := by
  have hint : IntervalIntegrable stereoRadialDensity volume 0 1 :=
    continuous_stereoRadialDensity.intervalIntegrable 0 1
  rw [integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_stereo_antideriv r) hint]
  norm_num

theorem stereographic_hemisphere_area_eq_two_pi :
    ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      areaDensity (conformalDiskForm stereoLam) r θ = 2 * Real.pi := by
  have h_inner : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), areaDensity (conformalDiskForm stereoLam) r θ =
        2 * Real.pi * stereoRadialDensity r := by
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    have h_eq : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        areaDensity (conformalDiskForm stereoLam) r θ = stereoRadialDensity r :=
      fun θ _ => stereo_areaDensity_eq hr.1 θ
    rw [integral_congr h_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [integral_congr h_inner, intervalIntegral.integral_const_mul, stereo_radial_integral_eq_one, mul_one]

lemma stereo_boundary_speed_eq_one (θ : ℝ) :
    Real.sqrt ((conformalDiskForm stereoLam).G 1 θ) = 1 := by
  dsimp [conformalDiskForm, stereoLam]
  norm_num

theorem stereographic_boundary_length_eq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.sqrt ((conformalDiskForm stereoLam).G 1 θ) = 2 * Real.pi := by
  simp_rw [stereo_boundary_speed_eq_one]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

theorem stereographic_gromov_equality_pair :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt ((conformalDiskForm stereoLam).G 1 θ) = 2 * Real.pi) ∧
      (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (conformalDiskForm stereoLam) r θ = 2 * Real.pi) :=
  ⟨stereographic_boundary_length_eq_two_pi, stereographic_hemisphere_area_eq_two_pi⟩

end GromovFillingArea.PullbackMetric
