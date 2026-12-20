module

public import GromovFillingArea.CurvatureDecomposition

@[expose] public section

noncomputable section
namespace GromovFillingArea.ChiralWeyl

open Real MeasureTheory intervalIntegral
open GromovFillingArea.PullbackMetric GromovFillingArea.KahlerRicci GromovFillingArea.CurvatureDecomposition

structure ChiralWeylSpinorData where
  scalarSq : ℝ → ℝ → ℝ
  ricci0Sq : ℝ → ℝ → ℝ
  weylPlusSq : ℝ → ℝ → ℝ
  weylMinusSq : ℝ → ℝ → ℝ
  scalar_nonneg : ∀ r θ, 0 ≤ scalarSq r θ
  ricci0_nonneg : ∀ r θ, 0 ≤ ricci0Sq r θ
  weylPlus_nonneg : ∀ r θ, 0 ≤ weylPlusSq r θ
  weylMinus_nonneg : ∀ r θ, 0 ≤ weylMinusSq r θ

def weylTotalSq (W : ChiralWeylSpinorData) (r θ : ℝ) : ℝ :=
  W.weylPlusSq r θ + W.weylMinusSq r θ

lemma weylTotalSq_nonneg (W : ChiralWeylSpinorData) (r θ : ℝ) : 0 ≤ weylTotalSq W r θ :=
  add_nonneg (W.weylPlus_nonneg r θ) (W.weylMinus_nonneg r θ)

theorem weylTotalSq_eq_zero_iff (W : ChiralWeylSpinorData) (r θ : ℝ) :
    weylTotalSq W r θ = 0 ↔ W.weylPlusSq r θ = 0 ∧ W.weylMinusSq r θ = 0 := by
  unfold weylTotalSq; have hp := W.weylPlus_nonneg r θ; have hm := W.weylMinus_nonneg r θ
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨h1, h2⟩; linarith

theorem chiral_signature_le_weylTotal (W : ChiralWeylSpinorData) (r θ : ℝ) :

    |W.weylPlusSq r θ - W.weylMinusSq r θ| ≤ weylTotalSq W r θ := by
  unfold weylTotalSq; have hp := W.weylPlus_nonneg r θ; have hm := W.weylMinus_nonneg r θ
  rw [abs_le]; constructor <;> linarith

def toOrthogonalComponents (W : ChiralWeylSpinorData) : OrthogonalCurvatureComponents where
  scalarSq := W.scalarSq
  ricci0Sq := W.ricci0Sq
  weylSq := weylTotalSq W
  scalar_nonneg := W.scalar_nonneg
  ricci0_nonneg := W.ricci0_nonneg
  weyl_nonneg := weylTotalSq_nonneg W

theorem chiral_weyl_area_ge_two_pi (W : ChiralWeylSpinorData)
    (h_inner_int : ∀ r, 0 ≤ r → r ≤ 1 →
      IntervalIntegrable (fun θ =>
        areaDensity (hermitianMetricForm (curvatureAugmentedPotential (toOrthogonalComponents W))) r θ)
        volume 0 (2 * Real.pi))
    (h_outer_int :
      IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (curvatureAugmentedPotential (toOrthogonalComponents W))) r θ)
        volume 0 1) :
    2 * Real.pi ≤
      ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        areaDensity (hermitianMetricForm (curvatureAugmentedPotential (toOrthogonalComponents W))) r θ :=
  orthogonal_curvature_area_ge_two_pi (toOrthogonalComponents W) h_inner_int h_outer_int

end GromovFillingArea.ChiralWeyl
