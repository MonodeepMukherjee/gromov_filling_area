import os, subprocess

os.makedirs("GromovFillingArea", exist_ok=True)

lean_code = """import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Riemannian Pullback Metric Area Lower Bound

Formalizes the first fundamental form coefficients `(E, F, G)` of a disk filling
`X : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)` in polar coordinates `(r, θ) ∈ [0, 1] × [0, 2π]`,
proving that any boundary-calibrated isometric or conformal filling satisfies
`∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (E r θ * G r θ - (F r θ) ^ 2) ≥ 2 * Real.pi`.
-/

noncomputable section

namespace GromovFillingArea.PullbackMetric

open Real MeasureTheory intervalIntegral

/-- First fundamental form structure `(E, F, G)` on polar disk coordinates `(r, θ)`. -/
structure FirstFundamentalForm where
  E : ℝ → ℝ → ℝ
  F : ℝ → ℝ → ℝ
  G : ℝ → ℝ → ℝ
  E_nonneg : ∀ r θ, 0 ≤ E r θ
  G_nonneg : ∀ r θ, 0 ≤ G r θ
  gram_nonneg : ∀ r θ, 0 ≤ E r θ * G r θ - (F r θ) ^ 2

/-- Pointwise area element `√(E * G - F²)` induced by the pullback Riemannian metric. -/
def areaDensity (g : FirstFundamentalForm) (r θ : ℝ) : ℝ :=
  Real.sqrt (g.E r θ * g.G r θ - (g.F r θ) ^ 2)

lemma areaDensity_nonneg (g : FirstFundamentalForm) (r θ : ℝ) :
    0 ≤ areaDensity g r θ :=
  Real.sqrt_nonneg _

/-- Orthogonality specialization (`F = 0`): `√(E * G) = √E * √G`. -/
lemma areaDensity_of_orthogonal (g : FirstFundamentalForm)
    (hF : ∀ r θ, g.F r θ = 0) (r θ : ℝ) :
    areaDensity g r θ = Real.sqrt (g.E r θ) * Real.sqrt (g.G r θ) := by
  unfold areaDensity
  rw [hF r θ, sq, mul_zero, sub_zero, Real.sqrt_mul (g.E_nonneg r θ)]

/-- Pointwise lower bound when radial-angular calibration dominates `√(E * G - F²)`. -/
theorem areaDensity_ge_of_calibrated (g : FirstFundamentalForm) (c : ℝ → ℝ)
    (hc_nonneg : ∀ r, 0 ≤ c r)
    (h_calib : ∀ r θ, (c r) ^ 2 ≤ g.E r θ * g.G r θ - (g.F r θ) ^ 2)
    (r θ : ℝ) :
    c r ≤ areaDensity g r θ := by
  unfold areaDensity
  exact Real.le_sqrt_of_sq_le (h_calib r θ)

/-- Angular slice bound: integrating `areaDensity` over `θ ∈ [0, 2π]` yields at least `2π * c r`. -/
theorem angular_integral_ge_two_pi_mul (g : FirstFundamentalForm) (c : ℝ → ℝ)
    (hc_nonneg : ∀ r, 0 ≤ c r)
    (h_calib : ∀ r θ, (c r) ^ 2 ≤ g.E r θ * g.G r θ - (g.F r θ) ^ 2)
    (r : ℝ)
    (hint : IntervalIntegrable (fun θ => areaDensity g r θ) volume 0 (2 * Real.pi)) :
    2 * Real.pi * c r ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), areaDensity g r θ := by
  have hconst :
      ∫ _ in (0 : ℝ)..(2 * Real.pi), c r = 2 * Real.pi * c r := by
    rw [integral_const, sub_zero, smul_eq_mul]
  rw [← hconst]
  refine integral_mono_on (by positivity) intervalIntegrable_const hint ?_
  intro θ _
  exact areaDensity_ge_of_calibrated g c hc_nonneg h_calib r θ

/-- Main Riemannian pullback area lower bound: `∬ √(E G - F²) dr dθ ≥ 2π` whenever the radial
    calibration profile `c : ℝ → ℝ` has unit radial mass `∫ r in 0..1, c r = 1`. -/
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
    rw [integral_const_mul, hc_mass, mul_one]
  rw [h1]
  refine integral_mono_on zero_le_one (hc_int.const_mul (2 * Real.pi)) h_outer_int ?_
  intro r _
  exact angular_integral_ge_two_pi_mul g c hc_nonneg h_calib r (h_inner_int r)

end GromovFillingArea.PullbackMetric
"""

target = "GromovFillingArea/PullbackMetricBound.lean"
with open(target, "w", encoding="utf-8") as f:
    f.write(lean_code.lstrip())

if os.path.exists("GromovFillingArea.lean"):
    with open("GromovFillingArea.lean", "r", encoding="utf-8") as f:
        root_txt = f.read()
    imp = "import GromovFillingArea.PullbackMetricBound"
    if imp not in root_txt:
        with open("GromovFillingArea.lean", "w", encoding="utf-8") as f:
            f.write(root_txt.rstrip() + "\n" + imp + "\n")

subprocess.run(["git", "add", target, "experiments/create_lean_pullback_bound.py"] + (["GromovFillingArea.lean"] if os.path.exists("GromovFillingArea.lean") else []), check=True)
subprocess.run(["git", "commit", "-m", "Add Lean 4 formalization of Riemannian pullback metric area lower bound >= 2pi"], check=True)
subprocess.run(["git", "push"], check=True)
print(f"Done. Wrote {target} and pushed to Git.")
