module

public import GromovFillingArea.KahlerRicciPotential

@[expose] public section

noncomputable section
namespace GromovFillingArea.Nijenhuis

open Real MeasureTheory intervalIntegral GromovFillingArea.PullbackMetric GromovFillingArea.KahlerRicci

structure AlmostComplexDiskData where
  beltramiNormSq : ℝ → ℝ → ℝ
  nijenhuisNormSq : ℝ → ℝ → ℝ
  beltrami_nonneg : ∀ r θ, 0 ≤ beltramiNormSq r θ
  beltrami_lt_one : ∀ r θ, beltramiNormSq r θ < 1
  nijenhuis_nonneg : ∀ r θ, 0 ≤ nijenhuisNormSq r θ

def qcDistortion (J : AlmostComplexDiskData) (r θ : ℝ) : ℝ :=
  (1 + J.beltramiNormSq r θ) / (1 - J.beltramiNormSq r θ)

theorem one_le_qcDistortion (J : AlmostComplexDiskData) (r θ : ℝ) :
    1 ≤ qcDistortion J r θ := by
  unfold qcDistortion; have h0 := J.beltrami_nonneg r θ; have h1 := J.beltrami_lt_one r θ
  rw [le_div_iff₀ (sub_pos.mpr h1)]; linarith

theorem qcDistortion_eq_one_iff (J : AlmostComplexDiskData) (r θ : ℝ) :
    qcDistortion J r θ = 1 ↔ J.beltramiNormSq r θ = 0 := by
  unfold qcDistortion; have h0 := J.beltrami_nonneg r θ; have h1 := J.beltrami_lt_one r θ
  rw [div_eq_one_iff_eq (ne_of_gt (sub_pos.mpr h1))]
  constructor <;> intro h <;> linarith

def almostComplexPotential (J : AlmostComplexDiskData) (r θ : ℝ) : ℝ :=
  kahlerEinsteinLogPotential r + (qcDistortion J r θ - 1) + J.nijenhuisNormSq r θ

theorem almostComplexPotential_ge_ke (J : AlmostComplexDiskData) (r θ : ℝ) :
    kahlerEinsteinLogPotential r ≤ almostComplexPotential J r θ := by
  unfold almostComplexPotential; have hqc := one_le_qcDistortion J r θ; have hnj := J.nijenhuis_nonneg r θ; linarith

theorem almostComplexPotential_eq_ke_iff (J : AlmostComplexDiskData) (r θ : ℝ) :
    almostComplexPotential J r θ = kahlerEinsteinLogPotential r ↔
      J.beltramiNormSq r θ = 0 ∧ J.nijenhuisNormSq r θ = 0 := by
  unfold almostComplexPotential
  have hqc : 0 ≤ qcDistortion J r θ - 1 := sub_nonneg.mpr (one_le_qcDistortion J r θ)
  have hnj := J.nijenhuis_nonneg r θ
  constructor
  · intro h
    have hqc0 : qcDistortion J r θ - 1 = 0 := by linarith
    exact ⟨(qcDistortion_eq_one_iff J r θ).mp (by linarith), by linarith⟩
  · rintro ⟨hmu, hnj0⟩
    have hqc1 := (qcDistortion_eq_one_iff J r θ).mpr hmu
    linarith

theorem nijenhuis_almostComplex_area_ge_two_pi (J : AlmostComplexDiskData)
    (h_inner_int : ∀ r, 0 ≤ r → r ≤ 1 →
      IntervalIntegrable (fun θ =>
        areaDensity (hermitianMetricForm (almostComplexPotential J)) r θ) volume 0 (2 * Real.pi))
    (h_outer_int :
      IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (almostComplexPotential J)) r θ) volume 0 1) :
    2 * Real.pi ≤
      ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (almostComplexPotential J)) r θ :=
  kahler_potential_area_ge_two_pi (almostComplexPotential J)
    (fun r θ _ _ => almostComplexPotential_ge_ke J r θ) h_inner_int h_outer_int

end GromovFillingArea.Nijenhuis
