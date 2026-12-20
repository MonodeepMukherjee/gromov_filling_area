module

public import GromovFillingArea.KahlerRicciPotential

@[expose] public section

noncomputable section
namespace GromovFillingArea.CurvatureDecomposition

open Real MeasureTheory intervalIntegral GromovFillingArea.PullbackMetric GromovFillingArea.KahlerRicci

structure OrthogonalCurvatureComponents where
  scalarSq : ℝ → ℝ → ℝ
  ricci0Sq : ℝ → ℝ → ℝ
  weylSq : ℝ → ℝ → ℝ
  scalar_nonneg : ∀ r θ, 0 ≤ scalarSq r θ
  ricci0_nonneg : ∀ r θ, 0 ≤ ricci0Sq r θ
  weyl_nonneg : ∀ r θ, 0 ≤ weylSq r θ

def riemannNormSq (C : OrthogonalCurvatureComponents) (r θ : ℝ) : ℝ :=
  C.scalarSq r θ + C.ricci0Sq r θ + C.weylSq r θ

theorem riemannNormSq_ge_scalarSq (C : OrthogonalCurvatureComponents) (r θ : ℝ) :
    C.scalarSq r θ ≤ riemannNormSq C r θ := by
  unfold riemannNormSq; linarith [C.ricci0_nonneg r θ, C.weyl_nonneg r θ]

theorem riemannNormSq_eq_scalarSq_iff (C : OrthogonalCurvatureComponents) (r θ : ℝ) :
    riemannNormSq C r θ = C.scalarSq r θ ↔ C.ricci0Sq r θ = 0 ∧ C.weylSq r θ = 0 := by
  unfold riemannNormSq
  have he := C.ricci0_nonneg r θ; have hw := C.weyl_nonneg r θ
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨h1, h2⟩; linarith

def curvatureAugmentedPotential (C : OrthogonalCurvatureComponents) (r θ : ℝ) : ℝ :=
  kahlerEinsteinLogPotential r + C.ricci0Sq r θ + C.weylSq r θ

theorem curvatureAugmentedPotential_ge_ke (C : OrthogonalCurvatureComponents) (r θ : ℝ) :
    kahlerEinsteinLogPotential r ≤ curvatureAugmentedPotential C r θ := by
  unfold curvatureAugmentedPotential; linarith [C.ricci0_nonneg r θ, C.weyl_nonneg r θ]

theorem orthogonal_curvature_area_ge_two_pi (C : OrthogonalCurvatureComponents)
    (h_inner_int : ∀ r, 0 ≤ r → r ≤ 1 →
      IntervalIntegrable (fun θ =>
        areaDensity (hermitianMetricForm (curvatureAugmentedPotential C)) r θ) volume 0 (2 * Real.pi))
    (h_outer_int :
      IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (curvatureAugmentedPotential C)) r θ) volume 0 1) :
    2 * Real.pi ≤
      ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (curvatureAugmentedPotential C)) r θ :=
  kahler_potential_area_ge_two_pi (curvatureAugmentedPotential C)
    (fun r θ _ _ => curvatureAugmentedPotential_ge_ke C r θ) h_inner_int h_outer_int

end GromovFillingArea.CurvatureDecomposition
