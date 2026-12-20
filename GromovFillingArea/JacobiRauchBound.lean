module

public import GromovFillingArea.PullbackMetricBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section
namespace GromovFillingArea.Jacobi

open Real MeasureTheory intervalIntegral GromovFillingArea.PullbackMetric

def jacobiPolarForm (y : ℝ → ℝ → ℝ) : FirstFundamentalForm where
  E _ _ := 1
  F _ _ := 0
  G s θ := (y s θ) ^ 2
  E_nonneg _ _ := zero_le_one
  G_nonneg _ _ := sq_nonneg _
  gram_nonneg s θ := by have := sq_nonneg (y s θ); norm_num; nlinarith

lemma jacobi_areaDensity_eq {y : ℝ → ℝ → ℝ} {s θ : ℝ} (hy : 0 ≤ y s θ) :
    areaDensity (jacobiPolarForm y) s θ = y s θ := by
  unfold areaDensity jacobiPolarForm; norm_num; first | exact Real.sqrt_sq hy | (rw [← sq]; exact Real.sqrt_sq hy) | simp [abs_of_nonneg hy]

theorem integral_sin_zero_to_pi_div_two :
    ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sin s = 1 := by
  rw [integral_sin, Real.cos_zero, Real.cos_pi_div_two]; norm_num

theorem jacobi_rauch_area_ge_two_pi (y : ℝ → ℝ → ℝ)
    (h_rauch : ∀ s θ, 0 ≤ s → s ≤ Real.pi / 2 → Real.sin s ≤ y s θ)
    (h_inner_int : ∀ s, 0 ≤ s → s ≤ Real.pi / 2 →
      IntervalIntegrable (fun θ => areaDensity (jacobiPolarForm y) s θ) volume 0 (2 * Real.pi))
    (h_outer_int :
      IntervalIntegrable (fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (jacobiPolarForm y) s θ) volume 0 (Real.pi / 2)) :
    2 * Real.pi ≤
      ∫ s in (0 : ℝ)..(Real.pi / 2), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (jacobiPolarForm y) s θ := by
  have h_scale : 2 * Real.pi = ∫ s in (0 : ℝ)..(Real.pi / 2), (2 * Real.pi * Real.sin s) := by
    rw [intervalIntegral.integral_const_mul, integral_sin_zero_to_pi_div_two, mul_one]
  conv_lhs => rw [h_scale]
  refine intervalIntegral.integral_mono_on (by positivity)
    (continuous_sin.intervalIntegrable 0 (Real.pi / 2) |>.const_mul (2 * Real.pi)) h_outer_int ?_
  intro s hs
  have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  have hconst : ∫ _ in (0 : ℝ)..(2 * Real.pi), Real.sin s = 2 * Real.pi * Real.sin s := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  conv_lhs => rw [← hconst]
  refine intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const (h_inner_int s hs.1 hs.2) ?_
  intro θ _
  have hy := h_rauch s θ hs.1 hs.2
  rw [jacobi_areaDensity_eq (le_trans hsin hy)]
  exact hy

end GromovFillingArea.Jacobi
