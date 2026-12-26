/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Objective
public import GromovFillingArea.Petrie21RimValue
public import GromovFillingArea.TorusBound

/-!
# The filling area of the circle is at least `6.0289`

`filling_area_ge`: let `M` be a compact orientable `C¹` surface with boundary, of any genus,
with a continuous Riemannian metric, whose boundary is the circle of length `2π` embedded
isometrically (without shortcuts). Then its area is at least `6.0289`.

In Mathlib's normalization `μH[2]` is `4/π` times the area, which gives the factor `4/π`. The
conjectured value (the hemisphere) is `2π ≈ 6.283`. The proof is the one of
`TorusBound.filling_area_ge` with twenty-one instead of twelve pairs of antipodal boundary points
and the certified weights of `GromovFillingArea.Petrie21Table`.
-/

@[expose] public section

namespace Petrie21Bound

open TorusForm hiding boxForm calForm calForm_eq cellN abs_form_le adm_cells
open TorusCalib hiding Anchors abs_calForm_le ae_abs_calForm_le abs_form_le_of_norm
open TorusAnchors hiding anchor anchors_anchor
open Set Filter Topology MeasureTheory Petrie21Rim TorusBoundary Petrie21Form Petrie21Calib
  Petrie21Calibration RiemannArea Petrie21Anchors BoundaryEdge ChartStokes SurfaceOrientation
  ChartChange GluingTools GlobalStokes Petrie21RimValue Bundle Manifold
open scoped NNReal ENNReal

/-- The index set of the calibration form. -/
def idx : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range 21 ×ˢ Finset.range 21 ×ˢ Finset.range 22 ×ˢ Finset.range 22

/-- The coefficients of the calibration form. -/
noncomputable def coef (p : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  if p.1 < p.2.1 then (wz (p.2.1 - p.1) (mrg p.2.2.1) (mrg p.2.2.2) : ℝ) else 0

theorem sum_idx (D : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range 21, ∑ j ∈ Finset.range 21, (if i < j then
      ∑ a ∈ Finset.range 22, ∑ b ∈ Finset.range 22,
        (wz (j - i) (mrg a) (mrg b) : ℝ) * D i j a b else 0) =
    ∑ p ∈ idx, coef p * D p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold idx
  simp only [Finset.sum_product, coef]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

section Metric

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

variable [CompactSpace M]

omit [MeasurableSpace M] [BorelSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] [CompactSpace M] in
theorem lip_ramp {ι : Circle2Pi → M} (hι : Isometry ι) (a : ℤ) {i : ℕ} (hi : i < 21) :
    Lip fun y => clampc a (anchor ι i y) :=
  ⟨_, (lipschitz_clampc a).comp ((anchors_anchor hι).lip i hi)⟩

/-- **Filling area of the circle, `6.0289`, any genus.** -/
theorem filling_area_ge (hor : IsOrientable M) {ι : Circle2Pi → M} (hι : Isometry ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) :
    ENNReal.ofReal (4 / Real.pi * 6.0289) ≤ μH[2] (univ : Set M) := by
  have hπ := Real.pi_pos
  rcases eq_or_ne (μH[2] (univ : Set M)) ⊤ with htop | hfin
  · rw [htop]
    exact le_top
  obtain ⟨t, ρ, σ, ε, hε, hσ, hρL, hρ0, hρ1, hst⟩ := global_stokes hor hfin hι hbd
  set c : ℝ := 1048731 * (21 / Real.pi) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set Φ : M → Pl → ℝ := fun z =>
    calForm fun i v => anchor ι i ((extChartAt (𝓡∂ 2) z).symm v) with hΦ
  set R : ℕ → ℕ → M → ℝ := fun i a y => clampc ((a : ℤ) - 11) (anchor ι i y) with hR
  have hRL : ∀ i < 21, ∀ a, Lip (R i a) := fun i hi a => lip_ramp hι _ hi
  have hmem : ∀ p ∈ idx, p.1 < 21 ∧ p.2.1 < 21 := fun p hp => by
    simp only [idx, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨hp.1, hp.2.1⟩
  have hΦsum : ∀ z x, Φ z x = ∑ p ∈ idx, coef p *
      chartJac z (R p.1 p.2.2.1) (R p.2.1 p.2.2.2) x := fun z x =>
    sum_idx fun i j a b => chartJac z (R i a) (R j b) x
  -- the integral of the calibration form
  have htotal : ∑ z ∈ t, σ z * ∫ x in dom z, ρ z ((extChartAt (𝓡∂ 2) z).symm x) * Φ z x =
      ε * ((obj8 : ℝ) / 8) := by
    have h1 : ∀ z, ∫ x in dom z, ρ z ((extChartAt (𝓡∂ 2) z).symm x) * Φ z x =
        ∑ p ∈ idx, coef p * ∫ x in dom z, ρ z ((extChartAt (𝓡∂ 2) z).symm x) *
          chartJac z (R p.1 p.2.2.1) (R p.2.1 p.2.2.2) x := by
      intro z
      have h2 : ∀ x, ρ z ((extChartAt (𝓡∂ 2) z).symm x) * Φ z x = ∑ p ∈ idx, coef p *
          (ρ z ((extChartAt (𝓡∂ 2) z).symm x) *
            chartJac z (R p.1 p.2.2.1) (R p.2.1 p.2.2.2) x) := fun x => by
        rw [hΦsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      simp only [h2]
      rw [integral_finsetSum _ fun p hp => ?_]
      · exact Finset.sum_congr rfl fun p _ => integral_const_mul _ _
      · obtain ⟨K, hK⟩ := hRL _ (hmem p hp).1 p.2.2.1
        obtain ⟨K', hK'⟩ := hRL _ (hmem p hp).2 p.2.2.2
        obtain ⟨B, -, hB⟩ := bounded_of_continuous (hρL z).continuous
        exact (integrableOn_chartJac hfin z hK hK' (hρL z).continuous hB).const_mul _
    have h3 := anchor_boundary_total hι
    rw [sum_idx fun i j a b => ∫ t in (0 : ℝ)..2 * Real.pi,
      clampc ((a : ℤ) - 11) (anchor ι i (bpt ι t)) *
        deriv (fun t => clampc ((b : ℤ) - 11) (anchor ι j (bpt ι t))) t] at h3
    rw [← h3, Finset.mul_sum]
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h4 := hst (R p.1 p.2.2.1) (R p.2.1 p.2.2.2) (hRL _ (hmem p hp).1 _)
      (hRL _ (hmem p hp).2 _)
    calc _ = coef p * ∑ z ∈ t, σ z * ∫ x in dom z, ρ z ((extChartAt (𝓡∂ 2) z).symm x) *
          chartJac z (R p.1 p.2.2.1) (R p.2.1 p.2.2.2) x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
      _ = ε * (coef p * circ ι (R p.1 p.2.2.1) (R p.2.1 p.2.2.2)) := by
            rw [h4]
            ring
  -- each chart contributes at most its weighted area
  have hchart : ∀ z, ENNReal.ofReal
      |σ z * ∫ x in dom z, ρ z ((extChartAt (𝓡∂ 2) z).symm x) * Φ z x| ≤
        ENNReal.ofReal c * (ENNReal.ofReal (Real.pi / 4) *
          ∫⁻ y, ENNReal.ofReal (ρ z y) ∂(μH[2] : Measure M)) := by
    intro z
    have h1 : |σ z| = 1 := by rcases hσ z with h | h <;> simp [h]
    rw [abs_mul, h1, one_mul, ← Real.norm_eq_abs, ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    refine le_trans ?_ (mul_le_mul_right (TorusBound.lintegral_weight_le z (hρL z).continuous) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_iff' isOpen_interior.measurableSet).2 ?_)
    filter_upwards [ae_abs_calForm_le z (anchors_anchor hι)] with x hx hxd
    have h2 := hx hxd
    rw [Real.coe_toNNReal _ (by positivity)] at h2
    rw [← ofReal_norm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ0 _ _),
      ← ENNReal.ofReal_mul (hρ0 _ _), ← ENNReal.ofReal_mul hc0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ ρ z ((extChartAt (𝓡∂ 2) z).symm x) *
          (c * areaDens z ((extChartAt (𝓡∂ 2) z).symm x)) :=
            mul_le_mul_of_nonneg_left h2 (hρ0 _ _)
      _ = _ := by ring
  -- the weights add up to one
  have hsum : ∑ z ∈ t, ∫⁻ y, ENNReal.ofReal (ρ z y) ∂(μH[2] : Measure M) =
      μH[2] (univ : Set M) := by
    rw [← lintegral_finsetSum _ fun z _ => (hρL z).continuous.measurable.ennreal_ofReal]
    have h1 : ∀ y, ∑ z ∈ t, ENNReal.ofReal (ρ z y) = 1 := fun y => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => hρ0 z y, hρ1, ENNReal.ofReal_one]
    simp only [h1, lintegral_one]
  have hmain : ENNReal.ofReal ((obj8 : ℝ) / 8) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (Real.pi / 4) * μH[2] (univ : Set M)) := by
    have h1 : (obj8 : ℝ) / 8 ≤ ∑ z ∈ t,
        |σ z * ∫ x in dom z, ρ z ((extChartAt (𝓡∂ 2) z).symm x) * Φ z x| := by
      refine le_trans ?_ (Finset.abs_sum_le_sum_abs _ _)
      rw [htotal, abs_mul, show |ε| = 1 by rcases hε with h | h <;> simp [h], one_mul]
      exact le_abs_self _
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => abs_nonneg _, ← hsum, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => hchart z
  -- numerics
  rw [← ENNReal.ofReal_toReal hfin] at hmain ⊢
  set m := (μH[2] (univ : Set M)).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc0.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity), obj8_eq] at hmain
  refine ENNReal.ofReal_le_ofReal ?_
  have hnum := area_numeric
  have h5 : (Real.pi / 21) ^ 2 * (282514953 / 1048731) ≤ Real.pi / 4 * m := by
    have h6 : (282514953 : ℝ) ≤ c * (Real.pi / 4 * m) := by
      push_cast at hmain
      linarith
    calc (Real.pi / 21) ^ 2 * (282514953 / 1048731)
        ≤ (Real.pi / 21) ^ 2 * (c * (Real.pi / 4 * m) / 1048731) := by gcongr
      _ = Real.pi / 4 * m := by
          rw [hc]
          field_simp
  calc 4 / Real.pi * 6.0289 ≤ 4 / Real.pi * (Real.pi / 4 * m) := by
        gcongr
        exact hnum.trans h5
    _ = m := by field_simp

end Metric

end Petrie21Bound
