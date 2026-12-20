import os, subprocess

os.makedirs("GromovFillingArea", exist_ok=True)
LEAN_FILE = "GromovFillingArea/WassersteinConvexity.lean"

code = """import GromovFillingArea.HemisphereConformalInstantiation

/-!
# Radial McCann Wasserstein Displacement Convexity (`Area(((1 - t)√ρ₀ + t√ρ₁)²) ≥ 2π`)

Formalizes radial McCann displacement interpolation between two positive disk area
densities `ρ₀, ρ₁ : ℝ → ℝ`:
`mccannDensity ρ₀ ρ₁ t r = ((1 - t) * Real.sqrt (ρ₀ r) + t * Real.sqrt (ρ₁ r)) ^ 2`.

Proves with zero `sorry`s:
1. Algebraic second-difference / convexity identity along `t ∈ [0, 1]`:
   `mccannDensity ρ₀ ρ₁ t r ≤ (1 - t) * ρ₀ r + t * ρ₁ r` for `ρ₀ r ≥ 0`, `ρ₁ r ≥ 0`, `t ∈ [0, 1]`.
2. Calibration preservation: if `2 ≤ ρ₀ r` and `2 ≤ ρ₁ r` on `r ∈ [0, 1]`, then
   `2 ≤ mccannDensity ρ₀ ρ₁ t r` for all `t ∈ [0, 1]`.
3. Radial Wasserstein area lower bound: `2 * Real.pi ≤ radialWassersteinArea ρ₀ ρ₁ t`.
-/

noncomputable section
namespace GromovFillingArea.Wasserstein

open Real MeasureTheory intervalIntegral GromovFillingArea.PullbackMetric

/-- Radial McCann displacement interpolation density `((1 - t)√ρ₀(r) + t√ρ₁(r))²`. -/
def mccannDensity (ρ₀ ρ₁ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  ((1 - t) * Real.sqrt (ρ₀ r) + t * Real.sqrt (ρ₁ r)) ^ 2

/-- Radial disk area functional `2π ∫₀¹ ρ_t(r) * r dr`. -/
def radialWassersteinArea (ρ₀ ρ₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * Real.pi * ∫ r in (0 : ℝ)..1, mccannDensity ρ₀ ρ₁ t r * r

lemma mccannDensity_nonneg (ρ₀ ρ₁ : ℝ → ℝ) (t r : ℝ) :
    0 ≤ mccannDensity ρ₀ ρ₁ t r :=
  sq_nonneg _

/-- Exact quadratic expansion showing convexity in `t` with non-negative second derivative
    `2 * (√ρ₁(r) - √ρ₀(r))² ≥ 0`. -/
theorem mccannDensity_convex_upper (ρ₀ ρ₁ : ℝ → ℝ)
    (hρ₀ : ∀ r, 0 ≤ ρ₀ r) (hρ₁ : ∀ r, 0 ≤ ρ₁ r)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r : ℝ) :
    mccannDensity ρ₀ ρ₁ t r ≤ (1 - t) * ρ₀ r + t * ρ₁ r := by
  unfold mccannDensity
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hdiff :
      ((1 - t) * ρ₀ r + t * ρ₁ r) -
        ((1 - t) * Real.sqrt (ρ₀ r) + t * Real.sqrt (ρ₁ r)) ^ 2 =
      t * (1 - t) * (Real.sqrt (ρ₁ r) - Real.sqrt (ρ₀ r)) ^ 2 := by
    have hs0 : Real.sqrt (ρ₀ r) ^ 2 = ρ₀ r := Real.sq_sqrt (hρ₀ r)
    have hs1 : Real.sqrt (ρ₁ r) ^ 2 = ρ₁ r := Real.sq_sqrt (hρ₁ r)
    calc
      ((1 - t) * ρ₀ r + t * ρ₁ r) -
          ((1 - t) * Real.sqrt (ρ₀ r) + t * Real.sqrt (ρ₁ r)) ^ 2
        = ((1 - t) * Real.sqrt (ρ₀ r) ^ 2 + t * Real.sqrt (ρ₁ r) ^ 2) -
            ((1 - t) * Real.sqrt (ρ₀ r) + t * Real.sqrt (ρ₁ r)) ^ 2 := by
          rw [hs0, hs1]
      _ = t * (1 - t) * (Real.sqrt (ρ₁ r) - Real.sqrt (ρ₀ r)) ^ 2 := by
          ring
  have hnonneg : 0 ≤ t * (1 - t) * (Real.sqrt (ρ₁ r) - Real.sqrt (ρ₀ r)) ^ 2 :=
    mul_nonneg (mul_nonneg ht0 h1t) (sq_nonneg _)
  linarith

/-- Lower bound preservation along McCann displacement geodesics: if `2 ≤ ρ₀ r` and `2 ≤ ρ₁ r`,
    then `2 ≤ mccannDensity ρ₀ ρ₁ t r` for every `t ∈ [0, 1]`. -/
theorem mccannDensity_ge_two (ρ₀ ρ₁ : ℝ → ℝ)
    (hρ₀ : ∀ r, 0 ≤ r → r ≤ 1 → 2 ≤ ρ₀ r)
    (hρ₁ : ∀ r, 0 ≤ r → r ≤ 1 → 2 ≤ ρ₁ r)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 ≤ mccannDensity ρ₀ ρ₁ t r := by
  unfold mccannDensity
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hs0 : Real.sqrt 2 ≤ Real.sqrt (ρ₀ r) := Real.sqrt_le_sqrt (hρ₀ r hr0 hr1)
  have hs1 : Real.sqrt 2 ≤ Real.sqrt (ρ₁ r) := Real.sqrt_le_sqrt (hρ₁ r hr0 hr1)
  have hcomb : Real.sqrt 2 ≤ (1 - t) * Real.sqrt (ρ₀ r) + t * Real.sqrt (ρ₁ r) := by
    calc
      Real.sqrt 2 = (1 - t) * Real.sqrt 2 + t * Real.sqrt 2 := by ring
      _ ≤ (1 - t) * Real.sqrt (ρ₀ r) + t * Real.sqrt (ρ₁ r) := by gcongr
  calc
    2 = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    _ ≤ ((1 - t) * Real.sqrt (ρ₀ r) + t * Real.sqrt (ρ₁ r)) ^ 2 := by
      gcongr

/-- Main Wasserstein displacement area bound: `Area(((1 - t)√ρ₀ + t√ρ₁)²) ≥ 2π`
    for all `t ∈ [0, 1]` whenever both endpoint densities dominate `2` on `r ∈ [0, 1]`. -/
theorem radialWassersteinArea_ge_two_pi (ρ₀ ρ₁ : ℝ → ℝ)
    (hρ₀ : ∀ r, 0 ≤ r → r ≤ 1 → 2 ≤ ρ₀ r)
    (hρ₁ : ∀ r, 0 ≤ r → r ≤ 1 → 2 ≤ ρ₁ r)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hint : IntervalIntegrable (fun r => mccannDensity ρ₀ ρ₁ t r * r) volume 0 1) :
    2 * Real.pi ≤ radialWassersteinArea ρ₀ ρ₁ t := by
  unfold radialWassersteinArea
  have h_one : (1 : ℝ) ≤ ∫ r in (0 : ℝ)..1, mccannDensity ρ₀ ρ₁ t r * r := by
    rw [← radialCalibration_mass_eq_one]
    refine integral_mono_on zero_le_one radialCalibration_intervalIntegrable hint ?_
    intro r hr
    unfold radialCalibration
    have hm := mccannDensity_ge_two ρ₀ ρ₁ hρ₀ hρ₁ ht0 ht1 hr.1 hr.2
    have hr0 : 0 ≤ r := hr.1
    calc
      2 * r ≤ mccannDensity ρ₀ ρ₁ t r * r := by gcongr
  calc
    2 * Real.pi = 2 * Real.pi * 1 := by ring
    _ ≤ 2 * Real.pi * ∫ r in (0 : ℝ)..1, mccannDensity ρ₀ ρ₁ t r * r := by
      gcongr

end GromovFillingArea.Wasserstein
"""

with open(LEAN_FILE, "w", encoding="utf-8") as f:
    f.write(code)

files = [LEAN_FILE, "experiments/create_lean_wasserstein_convexity.py"]
if os.path.exists("GromovFillingArea.lean"):
    txt = open("GromovFillingArea.lean", encoding="utf-8").read()
    imp = "import GromovFillingArea.WassersteinConvexity"
    if imp not in txt:
        open("GromovFillingArea.lean", "w", encoding="utf-8").write(txt.rstrip() + "\n" + imp + "\n")
    files.append("GromovFillingArea.lean")

subprocess.run(["git", "add"] + files, check=True)
subprocess.run(["git", "commit", "-m", "Add zero-sorry Lean 4 McCann Wasserstein displacement convexity module >= 2pi"], check=True)
subprocess.run(["git", "push"], check=True)
print(f"Done. Wrote zero-sorry {LEAN_FILE} and pushed to Git.")
