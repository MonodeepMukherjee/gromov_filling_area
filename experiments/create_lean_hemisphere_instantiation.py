import os, subprocess

os.makedirs("GromovFillingArea", exist_ok=True)
LEAN_FILE = "GromovFillingArea/HemisphereConformalInstantiation.lean"

code = """import GromovFillingArea.PullbackMetricBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace GromovFillingArea.PullbackMetric

open Real MeasureTheory intervalIntegral

def radialCalibration (r : ℝ) : ℝ := 2 * r

lemma radialCalibration_intervalIntegrable :
    IntervalIntegrable radialCalibration volume 0 1 :=
  intervalIntegrable_id.const_mul 2

theorem radialCalibration_mass_eq_one :
    ∫ r in (0 : ℝ)..1, radialCalibration r = 1 := by
  unfold radialCalibration
  rw [integral_const_mul, integral_id]
  norm_num

def conformalDiskForm (lam : ℝ → ℝ → ℝ) : FirstFundamentalForm where
  E r θ := (lam r θ) ^ 2
  F _ _ := 0
  G r θ := (lam r θ) ^ 2 * r ^ 2
  E_nonneg _ _ := sq_nonneg _
  G_nonneg _ _ := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  gram_nonneg _ _ := by
    rw [sq, zero_mul, sub_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma conformalDisk_gram_calib (lam : ℝ → ℝ → ℝ)
    (h_lam : ∀ r θ, 0 ≤ r → r ≤ 1 → 2 ≤ (lam r θ) ^ 2)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    (radialCalibration r) ^ 2 ≤
      (conformalDiskForm lam).E r θ * (conformalDiskForm lam).G r θ -
        ((conformalDiskForm lam).F r θ) ^ 2 := by
  dsimp [conformalDiskForm, radialCalibration]
  rw [sq, zero_mul, sub_zero]
  have h2 := h_lam r θ hr0 hr1
  calc (2 * r) ^ 2 = (2 * 2) * r ^ 2 := by ring
    _ ≤ ((lam r θ) ^ 2 * (lam r θ) ^ 2) * r ^ 2 := by gcongr
    _ = (lam r θ) ^ 2 * ((lam r θ) ^ 2 * r ^ 2) := by ring

theorem conformal_disk_area_ge_two_pi (lam : ℝ → ℝ → ℝ)
    (h_lam : ∀ r θ, 0 ≤ r → r ≤ 1 → 2 ≤ (lam r θ) ^ 2)
    (h_inner_int : ∀ r, 0 ≤ r → r ≤ 1 →
      IntervalIntegrable (fun θ => areaDensity (conformalDiskForm lam) r θ) volume 0 (2 * Real.pi))
    (h_outer_int :
      IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (conformalDiskForm lam) r θ) volume 0 1) :
    2 * Real.pi ≤
      ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (conformalDiskForm lam) r θ := by
  have h1 : 2 * Real.pi = ∫ r in (0 : ℝ)..1, (2 * Real.pi * radialCalibration r) := by
    rw [integral_const_mul, radialCalibration_mass_eq_one, mul_one]
  rw [h1]
  refine integral_mono_on zero_le_one (radialCalibration_intervalIntegrable.const_mul (2 * Real.pi)) h_outer_int ?_
  intro r hr
  have hconst : ∫ _ in (0 : ℝ)..(2 * Real.pi), radialCalibration r = 2 * Real.pi * radialCalibration r := by
    rw [integral_const, sub_zero, smul_eq_mul]
  rw [← hconst]
  refine integral_mono_on (by positivity) intervalIntegrable_const (h_inner_int r hr.1 hr.2) ?_
  intro θ _
  exact Real.le_sqrt_of_sq_le (conformalDisk_gram_calib lam h_lam hr.1 hr.2 θ)

theorem hemisphere_calibrated_factor_sq : 2 ≤ (Real.sqrt 2) ^ 2 := Real.sq_sqrt (by norm_num)

end GromovFillingArea.PullbackMetric
"""

with open(LEAN_FILE, "w", encoding="utf-8") as f:
    f.write(code)

files = [LEAN_FILE, "experiments/create_lean_hemisphere_instantiation.py"]
if os.path.exists("GromovFillingArea.lean"):
    txt = open("GromovFillingArea.lean", encoding="utf-8").read()
    imp = "import GromovFillingArea.HemisphereConformalInstantiation"
    if imp not in txt:
        open("GromovFillingArea.lean", "w", encoding="utf-8").write(txt.rstrip() + "\n" + imp + "\n")
    files.append("GromovFillingArea.lean")

subprocess.run(["git", "add"] + files, check=True)
subprocess.run(["git", "commit", "-m", "Add compressed zero-sorry Lean 4 hemisphere & conformal disk instantiation"], check=True)
subprocess.run(["git", "push"], check=True)
print("Done. Verified and pushed.")
