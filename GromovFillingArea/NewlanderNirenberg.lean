module

public import GromovFillingArea.NijenhuisTorsion

@[expose] public section

noncomputable section
namespace GromovFillingArea.NewlanderNirenberg

open Real MeasureTheory intervalIntegral
open GromovFillingArea.PullbackMetric GromovFillingArea.KahlerRicci GromovFillingArea.Nijenhuis

structure NewlanderNirenbergChartData extends AlmostComplexDiskData where
  chartDefectSq : ℝ → ℝ → ℝ
  torsion_le_defect : ∀ r θ, nijenhuisNormSq r θ ≤ chartDefectSq r θ

lemma chartDefectSq_nonneg (D : NewlanderNirenbergChartData) (r θ : ℝ) :
    0 ≤ D.chartDefectSq r θ :=
  le_trans (D.nijenhuis_nonneg r θ) (D.torsion_le_defect r θ)

theorem nijenhuis_eq_zero_of_chartDefect_zero (D : NewlanderNirenbergChartData) (r θ : ℝ)
    (h_hol : D.chartDefectSq r θ = 0) :
    D.nijenhuisNormSq r θ = 0 := by
  have h1 := D.nijenhuis_nonneg r θ; have h2 := D.torsion_le_defect r θ; linarith

def newlanderNirenbergPotential (D : NewlanderNirenbergChartData) (r θ : ℝ) : ℝ :=
  kahlerEinsteinLogPotential r + (qcDistortion D.toAlmostComplexDiskData r θ - 1) + D.chartDefectSq r θ

theorem almostComplexPotential_le_nn (D : NewlanderNirenbergChartData) (r θ : ℝ) :
    almostComplexPotential D.toAlmostComplexDiskData r θ ≤ newlanderNirenbergPotential D r θ := by
  unfold almostComplexPotential newlanderNirenbergPotential; linarith [D.torsion_le_defect r θ]

theorem newlanderNirenbergPotential_ge_ke (D : NewlanderNirenbergChartData) (r θ : ℝ) :
    kahlerEinsteinLogPotential r ≤ newlanderNirenbergPotential D r θ :=
  le_trans (almostComplexPotential_ge_ke D.toAlmostComplexDiskData r θ) (almostComplexPotential_le_nn D r θ)

theorem newlander_nirenberg_area_ge_two_pi (D : NewlanderNirenbergChartData)
    (h_inner_int : ∀ r, 0 ≤ r → r ≤ 1 →
      IntervalIntegrable (fun θ =>
        areaDensity (hermitianMetricForm (newlanderNirenbergPotential D)) r θ) volume 0 (2 * Real.pi))
    (h_outer_int :
      IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (newlanderNirenbergPotential D)) r θ) volume 0 1) :
    2 * Real.pi ≤
      ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (newlanderNirenbergPotential D)) r θ :=
  kahler_potential_area_ge_two_pi (newlanderNirenbergPotential D)
    (fun r θ _ _ => newlanderNirenbergPotential_ge_ke D r θ) h_inner_int h_outer_int

end GromovFillingArea.NewlanderNirenberg
