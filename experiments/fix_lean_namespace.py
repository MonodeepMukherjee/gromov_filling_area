import glob, subprocess

pb_code = """import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace GromovFillingArea.PullbackMetric

open Real MeasureTheory intervalIntegral

structure FirstFundamentalForm where
  E : ℝ → ℝ → ℝ
  F : ℝ → ℝ → ℝ
  G : ℝ → ℝ → ℝ
  E_nonneg : ∀ r θ, 0 ≤ E r θ
  G_nonneg : ∀ r θ, 0 ≤ G r θ
  gram_nonneg : ∀ r θ, 0 ≤ E r θ * G r θ - (F r θ) ^ 2

def areaDensity (g : FirstFundamentalForm) (r θ : ℝ) : ℝ :=
  Real.sqrt (g.E r θ * g.G r θ - (g.F r θ) ^ 2)

lemma areaDensity_nonneg (g : FirstFundamentalForm) (r θ : ℝ) :
    0 ≤ areaDensity g r θ :=
  Real.sqrt_nonneg _

lemma areaDensity_of_orthogonal (g : FirstFundamentalForm)
    (hF : ∀ r θ, g.F r θ = 0) (r θ : ℝ) :
    areaDensity g r θ = Real.sqrt (g.E r θ) * Real.sqrt (g.G r θ) := by
  unfold areaDensity
  rw [hF r θ, sq, mul_zero, sub_zero, Real.sqrt_mul (g.E_nonneg r θ)]

theorem areaDensity_ge_of_calibrated (g : FirstFundamentalForm) (c : ℝ → ℝ)
    (hc_nonneg : ∀ r, 0 ≤ c r)
    (h_calib : ∀ r θ, (c r) ^ 2 ≤ g.E r θ * g.G r θ - (g.F r θ) ^ 2)
    (r θ : ℝ) :
    c r ≤ areaDensity g r θ := by
  unfold areaDensity
  exact Real.le_sqrt_of_sq_le (h_calib r θ)

theorem angular_integral_ge_two_pi_mul (g : FirstFundamentalForm) (c : ℝ → ℝ)
    (hc_nonneg : ∀ r, 0 ≤ c r)
    (h_calib : ∀ r θ, (c r) ^ 2 ≤ g.E r θ * g.G r θ - (g.F r θ) ^ 2)
    (r : ℝ)
    (hint : IntervalIntegrable (fun θ => areaDensity g r θ) volume 0 (2 * Real.pi)) :
    2 * Real.pi * c r ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), areaDensity g r θ := by
  have hconst :
      ∫ _ in (0 : ℝ)..(2 * Real.pi), c r = 2 * Real.pi * c r := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  conv_lhs => rw [← hconst]
  refine intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const hint ?_
  intro θ _
  exact areaDensity_ge_of_calibrated g c hc_nonneg h_calib r θ

theorem riemannian_pullback_area_ge_two_pi (g : FirstFundamentalForm) (c : ℝ → ℝ)
    (hc_nonneg : ∀ r, 0 ≤ c r)
    (hc_int : IntervalIntegrable c volume 0 1)
    (hc_mass : ∫ r in (0 : ℝ)..1, c r = 1)
    (h_calib : ∀ r θ, (c r) ^ 2 ≤ g.E r θ * g.G r θ - (g.F r θ) ^ 2)
    (h_inner_int : ∀ r, IntervalIntegrable (fun θ => areaDensity g r θ) volume 0 (2 * Real.pi))
    (h_outer_int : IntervalIntegrable
      (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), areaDensity g r θ) volume 0 1) :
    2 * Real.pi ≤
      ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), areaDensity g r θ := by
  have h1 :
      2 * Real.pi = ∫ r in (0 : ℝ)..1, (2 * Real.pi * c r) := by
    rw [intervalIntegral.integral_const_mul, hc_mass, mul_one]
  conv_lhs => rw [h1]
  refine intervalIntegral.integral_mono_on zero_le_one (hc_int.const_mul (2 * Real.pi)) h_outer_int ?_
  intro r _
  exact angular_integral_ge_two_pi_mul g c hc_nonneg h_calib r (h_inner_int r)

end GromovFillingArea.PullbackMetric
"""
open("GromovFillingArea/PullbackMetricBound.lean", "w", encoding="utf-8").write(pb_code)

for path in glob.glob("GromovFillingArea/*.lean"):
    if path.endswith("PullbackMetricBound.lean"):
        continue
    s = open(path, encoding="utf-8").read()
    s = s.replace("rw [integral_const_mul,", "rw [intervalIntegral.integral_const_mul,")
    s = s.replace("rw [integral_const,", "rw [intervalIntegral.integral_const,")
    s = s.replace("integral_congr h_eq, integral_const,", "integral_congr h_eq, intervalIntegral.integral_const,")
    s = s.replace("refine integral_mono_on ", "refine intervalIntegral.integral_mono_on ")
    s = s.replace("\n  rw [h1]\n", "\n  conv_lhs => rw [h1]\n")
    s = s.replace("\n  rw [← hconst]\n", "\n  conv_lhs => rw [← hconst]\n")
    s = s.replace("\n  rw [h_scale]\n", "\n  conv_lhs => rw [h_scale]\n")
    s = s.replace("rw [← stereographic_hemisphere_area_eq_two_pi]", "conv_lhs => rw [← stereographic_hemisphere_area_eq_two_pi]")
    open(path, "w", encoding="utf-8").write(s)

subprocess.run(["lake", "build"], check=True)
subprocess.run(["git", "add", "GromovFillingArea", "experiments/fix_lean_namespace.py"], check=True)
subprocess.run(["git", "commit", "-m", "Fix intervalIntegral namespace ambiguity and conv_lhs rewrites across Lean 4 modules"], check=True)
subprocess.run(["git", "push"], check=True)
print("Done. Full lake build succeeded and pushed to Git.")
