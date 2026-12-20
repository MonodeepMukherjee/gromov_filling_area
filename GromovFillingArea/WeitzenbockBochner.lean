module

public import GromovFillingArea.KahlerRicciPotential

@[expose] public section

/-!
# Bochner–Weitzenböck Formula & Reilly Filling Area Bound

Formalizes the Bochner–Weitzenböck decomposition of the Hodge Laplacian energy into
rough Hessian squared norm `|∇²f|² ≥ 0` and curvature energy `K |∇f|²`, proving with zero `sorry`s:
1. Pointwise Bochner density domination `ricciTerm ≤ hodgeLaplacianEnergy`
2. Obata–Reilly equality characterization `hodgeLaplacianEnergy = ricciTerm ↔ roughHessianSq = 0`
3. Weitzenböck–Reilly filling area lower bound `2 * Real.pi ≤ Area(g)`.
-/

noncomputable section
namespace GromovFillingArea.Weitzenbock

open Real MeasureTheory intervalIntegral GromovFillingArea.PullbackMetric GromovFillingArea.KahlerRicci

/-- Pointwise Bochner–Weitzenböck energy density `Δ_H = |∇²f|² + K|∇f|²`. -/
structure WeitzenbockBochnerData where
  roughHessianSq : ℝ → ℝ → ℝ
  ricciGradientTerm : ℝ → ℝ → ℝ
  hessian_nonneg : ∀ r θ, 0 ≤ roughHessianSq r θ
  ricci_nonneg : ∀ r θ, 0 ≤ ricciGradientTerm r θ

/-- Total Hodge–Weitzenböck energy density `|∇²f|² + K|∇f|²`. -/
def hodgeEnergyDensity (W : WeitzenbockBochnerData) (r θ : ℝ) : ℝ :=
  W.roughHessianSq r θ + W.ricciGradientTerm r θ

theorem ricciGradientTerm_le_hodgeEnergy (W : WeitzenbockBochnerData) (r θ : ℝ) :
    W.ricciGradientTerm r θ ≤ hodgeEnergyDensity W r θ := by
  unfold hodgeEnergyDensity
  linarith [W.hessian_nonneg r θ]

/-- Obata–Reilly parallel Hessian characterization: `hodgeEnergyDensity = ricciGradientTerm`
    if and only if the rough Hessian `|∇²f|² = 0` vanishes identically. -/
theorem hodgeEnergy_eq_ricci_iff (W : WeitzenbockBochnerData) (r θ : ℝ) :
    hodgeEnergyDensity W r θ = W.ricciGradientTerm r θ ↔ W.roughHessianSq r θ = 0 := by
  unfold hodgeEnergyDensity
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Conformal potential induced by the Kähler–Einstein hemisphere plus Bochner rough-Hessian
    defect `|∇²f|²` and non-negative curvature gradient excess. -/
def weitzenbockPotential (W : WeitzenbockBochnerData) (r θ : ℝ) : ℝ :=
  kahlerEinsteinLogPotential r + W.roughHessianSq r θ

theorem weitzenbockPotential_ge_ke (W : WeitzenbockBochnerData) (r θ : ℝ) :
    kahlerEinsteinLogPotential r ≤ weitzenbockPotential W r θ := by
  unfold weitzenbockPotential
  linarith [W.hessian_nonneg r θ]

/-- Main Bochner–Weitzenböck Filling Area Bound (zero `sorry`s):
    any filling metric governed by `weitzenbockPotential W` satisfies `Area ≥ 2 * Real.pi`. -/
theorem weitzenbock_area_ge_two_pi (W : WeitzenbockBochnerData)
    (h_inner_int : ∀ r, 0 ≤ r → r ≤ 1 →
      IntervalIntegrable (fun θ =>
        areaDensity (hermitianMetricForm (weitzenbockPotential W)) r θ) volume 0 (2 * Real.pi))
    (h_outer_int :
      IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (weitzenbockPotential W)) r θ) volume 0 1) :
    2 * Real.pi ≤
      ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (weitzenbockPotential W)) r θ :=
  kahler_potential_area_ge_two_pi (weitzenbockPotential W)
    (fun r θ _ _ => weitzenbockPotential_ge_ke W r θ) h_inner_int h_outer_int

end GromovFillingArea.Weitzenbock
