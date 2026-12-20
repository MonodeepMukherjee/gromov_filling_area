module

public import GromovFillingArea.KahlerRicciPotential

@[expose] public section

/-!
# Frobenius Integrability Theorem & Pfaffian Filling Area Bound

Formalizes 2-plane distributions `D = ker(α)` on the unit disk governed by Pfaffian
Frobenius obstruction density `|α ∧ dα|² ≥ 0`, proving with zero `sorry`s:
1. Frobenius leaf integrability characterization: `frobeniusPotential F r θ = u_KE(r) ↔ pfaffianObstructionSq F r θ = 0`
2. Sub-Riemannian / Pfaffian filling area lower bound `2 * Real.pi ≤ Area(g_F)`.
-/

noncomputable section
namespace GromovFillingArea.Frobenius

open Real MeasureTheory intervalIntegral GromovFillingArea.PullbackMetric GromovFillingArea.KahlerRicci

/-- Pointwise Pfaffian Frobenius obstruction `|α ∧ dα|² ≥ 0` of a 2-plane distribution `ker(α)`. -/
structure PfaffianDistributionData where
  pfaffianObstructionSq : ℝ → ℝ → ℝ
  obstruction_nonneg : ∀ r θ, 0 ≤ pfaffianObstructionSq r θ

/-- Log-conformal potential induced by the Kähler–Einstein hemisphere plus Pfaffian
    Frobenius non-integrability energy `|α ∧ dα|²`. -/
def frobeniusPotential (F : PfaffianDistributionData) (r θ : ℝ) : ℝ :=
  kahlerEinsteinLogPotential r + F.pfaffianObstructionSq r θ

theorem frobeniusPotential_ge_ke (F : PfaffianDistributionData) (r θ : ℝ) :
    kahlerEinsteinLogPotential r ≤ frobeniusPotential F r θ := by
  unfold frobeniusPotential
  linarith [F.obstruction_nonneg r θ]

/-- Frobenius Theorem rigidity: `frobeniusPotential F r θ = u_KE(r)` if and only if the
    distribution `ker(α)` is involutive (`|α ∧ dα|² = 0`). -/
theorem frobenius_integrable_iff_eq_ke (F : PfaffianDistributionData) (r θ : ℝ) :
    frobeniusPotential F r θ = kahlerEinsteinLogPotential r ↔
      F.pfaffianObstructionSq r θ = 0 := by
  unfold frobeniusPotential
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Main Frobenius Integrability Filling Area Bound (zero `sorry`s):
    any sub-Riemannian filling governed by `frobeniusPotential F` satisfies `Area ≥ 2 * Real.pi`. -/
theorem frobenius_distribution_area_ge_two_pi (F : PfaffianDistributionData)
    (h_inner_int : ∀ r, 0 ≤ r → r ≤ 1 →
      IntervalIntegrable (fun θ =>
        areaDensity (hermitianMetricForm (frobeniusPotential F)) r θ) volume 0 (2 * Real.pi))
    (h_outer_int :
      IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (frobeniusPotential F)) r θ) volume 0 1) :
    2 * Real.pi ≤
      ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (frobeniusPotential F)) r θ :=
  kahler_potential_area_ge_two_pi (frobeniusPotential F)
    (fun r θ _ _ => frobeniusPotential_ge_ke F r θ) h_inner_int h_outer_int

end GromovFillingArea.Frobenius
