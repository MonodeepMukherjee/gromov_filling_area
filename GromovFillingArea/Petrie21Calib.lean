/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Form
public import GromovFillingArea.TorusCalib

/-!
# The Petrie-cube calibration bound on a Riemannian surface

Let `u_0, …, u_20 : M → ℝ` be `K`-Lipschitz with values in `[-11, 11]`, `|u_i - u_{i+1}| ≤ 1` and
`|u_0 + u_20| ≤ 1`. In a chart with inverse `ψ`, the calibration form of the functions `u_i ∘ ψ`
is bounded by the certified constant times the Riemannian area density:

  `|calForm (u ∘ ψ) x| ≤ 1048731 K² √(det Gram)`   (`abs_calForm_le`)

at every interior point where the functions and their ramps are differentiable, hence almost
everywhere (`ae_abs_calForm_le`).
-/

@[expose] public section

namespace Petrie21Calib

open TorusForm hiding boxForm calForm calForm_eq cellN abs_form_le adm_cells
open Petrie21Form TorusCalib TorusBoundary Petrie21Calibration RiemannSharp RiemannChart
  RiemannNormal RiemannDist RiemannGrad RiemannArea Bundle Manifold Set Filter Topology
  MeasureTheory
open scoped ENNReal NNReal

/-- The certified inequality for vectors of length at most `R`. -/
theorem abs_form_le_of_norm {c : ℕ → ℕ} (hc : Adm ((List.range 21).map c)) {v : ℕ → ℝ × ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hv : ∀ i < 21, (v i).1 ^ 2 + (v i).2 ^ 2 ≤ R ^ 2) :
    |boxForm c v| ≤ 1048731 * R ^ 2 := by
  have hscale : ∀ (t : ℝ) (w : ℕ → ℝ × ℝ),
      boxForm c (fun i => (t * (w i).1, t * (w i).2)) = t ^ 2 * boxForm c w := by
    intro t w
    simp only [boxForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [det2]
      ring
    · simp
  rcases hR.eq_or_lt with rfl | hR
  · have h0 : ∀ i < 21, v i = 0 := fun i hi => by
      have h := hv i hi
      have h1 : (v i).1 = 0 := by nlinarith [sq_nonneg (v i).1, sq_nonneg (v i).2]
      have h2 : (v i).2 = 0 := by nlinarith [sq_nonneg (v i).1, sq_nonneg (v i).2]
      exact Prod.ext h1 h2
    have : boxForm c v = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
      rw [h0 i (Finset.mem_range.1 hi)]
      simp [det2]
    simp [this]
  · have h1 := abs_form_le hc (v := fun i => (R⁻¹ * (v i).1, R⁻¹ * (v i).2)) fun i hi => by
      have h := hv i hi
      have : (R⁻¹ * (v i).1) ^ 2 + (R⁻¹ * (v i).2) ^ 2 =
          ((v i).1 ^ 2 + (v i).2 ^ 2) / R ^ 2 := by
        field_simp
      simp only [this]
      exact (div_le_one (by positivity)).2 h
    rw [hscale, abs_mul, abs_of_nonneg (by positivity), inv_pow,
      inv_mul_le_iff₀ (by positivity)] at h1
    linarith

section Pointwise

variable {M : Type*} [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

/-- The standing assumptions on the twenty-one boundary distance functions. -/
structure Anchors (u : ℕ → M → ℝ) (K : ℝ≥0) : Prop where
  lip : ∀ i < 21, LipschitzWith K (u i)
  range : ∀ i < 21, ∀ y, |u i y| ≤ 11
  step : ∀ i < 20, ∀ y, |u i y - u (i + 1) y| ≤ 1
  close : ∀ y, |u 0 y + u 20 y| ≤ 1

/-- **The pointwise calibration bound.** -/
theorem abs_calForm_le (x₀ : M) {x : Pl} (hx : (extChartAt (𝓡∂ 2) x₀).target ∈ 𝓝 x)
    {u : ℕ → M → ℝ} {K : ℝ≥0} (hu : Anchors u K)
    (hd : ∀ i < 21, DifferentiableAt ℝ (fun z => u i ((extChartAt (𝓡∂ 2) x₀).symm z)) x)
    (hcl : ∀ i < 21, ∀ a : ℕ, a < 22 → DifferentiableAt ℝ
      (fun z => clampc ((a : ℤ) - 11) (u i ((extChartAt (𝓡∂ 2) x₀).symm z))) x) :
    |calForm (fun i z => u i ((extChartAt (𝓡∂ 2) x₀).symm z)) x| ≤
      1048731 * (K : ℝ) ^ 2 * areaDens x₀ ((extChartAt (𝓡∂ 2) x₀).symm x) := by
  set ψ := (extChartAt (𝓡∂ 2) x₀).symm with hψ
  have hsrc : ψ x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
    rw [← extChartAt_source (𝓡∂ 2)]
    exact (extChartAt (𝓡∂ 2) x₀).map_target (mem_of_mem_nhds hx)
  rw [calForm_eq (fun i hi y => hu.range i hi _) hd hcl]
  set P : ℕ → ℝ × ℝ := fun i => grad (fun z => u i (ψ z)) x with hP
  set A := A0 x₀ (ψ x) with hA
  set D := areaDens x₀ (ψ x) with hD
  have hDpos : 0 < D := areaDens_pos x₀ hsrc
  have hdet : (A 0 0 * A 1 1 - A 0 1 * A 1 0) * D = 1 := det_A0_mul_areaDens x₀ hsrc
  set v : ℕ → ℝ × ℝ := fun i =>
    (A 0 0 * (P i).1 + A 1 0 * (P i).2, A 0 1 * (P i).1 + A 1 1 * (P i).2) with hv
  have hPv : boxForm (fun i => cellN (u i (ψ x))) P =
      D * boxForm (fun i => cellN (u i (ψ x))) v := by
    simp only [boxForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have h : D * det2 (v i) (v j) = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * D * det2 (P i) (P j) := by
        simp only [hv, det2]
        ring
      rw [hdet, one_mul] at h
      rw [← h]
      ring
    · simp
  have hlen : ∀ i < 21, (v i).1 ^ 2 + (v i).2 ^ 2 ≤ (K : ℝ) ^ 2 := by
    intro i hi
    refine normalized_grad_le (transf_A0_gram x₀ hsrc) (P := P i) fun w => ?_
    have h := abs_fderiv_comp_symm_le x₀ hx (hu.lip i hi) (hd i hi) (WithLp.toLp 2 w)
    have he : fderiv ℝ (fun z => u i (ψ z)) x (WithLp.toLp 2 w) =
        w 0 * (P i).1 + w 1 * (P i).2 := by
      conv_lhs => rw [vec_eq_sum (WithLp.toLp 2 w), map_sum]
      simp [Fin.sum_univ_two, hP, grad]
    rw [he] at h
    exact h
  have hadm := adm_cells (u := fun i => u i (ψ x)) (fun i hi => hu.range i hi _)
    (fun i hi => hu.step i hi _) (hu.close _)
  have hmain := abs_form_le_of_norm hadm K.coe_nonneg hlen
  rw [hPv, abs_mul, abs_of_pos hDpos]
  calc D * |boxForm (fun i => cellN (u i (ψ x))) v| ≤ D * (1048731 * (K : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hmain hDpos.le
    _ = 1048731 * (K : ℝ) ^ 2 * D := by ring

/-- The calibration bound holds almost everywhere in the interior of a chart. -/
theorem ae_abs_calForm_le (x₀ : M) {u : ℕ → M → ℝ} {K : ℝ≥0} (hu : Anchors u K) :
    ∀ᵐ x : Pl, x ∈ interior (extChartAt (𝓡∂ 2) x₀).target →
      |calForm (fun i z => u i ((extChartAt (𝓡∂ 2) x₀).symm z)) x| ≤
        1048731 * (K : ℝ) ^ 2 * areaDens x₀ ((extChartAt (𝓡∂ 2) x₀).symm x) := by
  have h1 : ∀ᵐ x : Pl, ∀ i : ℕ, i < 21 → x ∈ interior (extChartAt (𝓡∂ 2) x₀).target →
      DifferentiableAt ℝ (fun z => u i ((extChartAt (𝓡∂ 2) x₀).symm z)) x :=
    ae_all_iff.2 fun i => by
      by_cases hi : i < 21
      · filter_upwards [ae_differentiableAt_comp_symm x₀ (hu.lip i hi)] with x hx _ using hx
      · exact Eventually.of_forall fun x h => absurd h hi
  have h2 : ∀ᵐ x : Pl, ∀ i a : ℕ, i < 21 → x ∈ interior (extChartAt (𝓡∂ 2) x₀).target →
      DifferentiableAt ℝ
        (fun z => clampc ((a : ℤ) - 11) (u i ((extChartAt (𝓡∂ 2) x₀).symm z))) x :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun a => by
      by_cases hi : i < 21
      · filter_upwards [ae_differentiableAt_comp_symm x₀
          ((lipschitz_clampc ((a : ℤ) - 11)).comp (hu.lip i hi))] with x hx _ using hx
      · exact Eventually.of_forall fun x h => absurd h hi
  filter_upwards [h1, h2] with x hx1 hx2 hx
  exact abs_calForm_le x₀ (mem_interior_iff_mem_nhds.1 hx) hu (fun i hi => hx1 i hi hx)
    fun i hi a _ => hx2 i a hi hx

end Pointwise

end Petrie21Calib
