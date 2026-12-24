/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.TorusForm
public import GromovFillingArea.RiemannGrad
public import GromovFillingArea.RiemannArea
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# The calibration bound on a Riemannian surface

Let `u_0, …, u_11 : M → ℝ` be `K`-Lipschitz with values in `[-6, 6]`, `|u_i - u_{i+1}| ≤ 1` and
`|u_0 + u_11| ≤ 1`. In a chart with inverse `ψ`, the calibration form of the functions `u_i ∘ ψ`
is bounded by the certified constant times the Riemannian area density:

  `|calForm (u ∘ ψ) x| ≤ 1048578 K² √(det Gram)`   (`abs_calForm_le`)

at every interior point where the functions and their ramps are differentiable, hence almost
everywhere (`ae_abs_calForm_le`). Together with the chart area inequality,

  `∫_S |calForm (u ∘ ψ)| ≤ 1048578 K² · (π/4) μH[2] (ψ S)`   (`lintegral_calForm_le`).
-/

@[expose] public section

namespace TorusCalib

open TorusForm TorusBoundary TorusCalibration RiemannSharp RiemannChart RiemannNormal RiemannDist
  RiemannGrad RiemannArea Bundle Manifold Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-- The certified inequality for vectors of length at most `R`. -/
theorem abs_form_le_of_norm {c : ℕ → ℕ} (hc : Adm ((List.range 12).map c)) {v : ℕ → ℝ × ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hv : ∀ i < 12, (v i).1 ^ 2 + (v i).2 ^ 2 ≤ R ^ 2) :
    |boxForm c v| ≤ 1048578 * R ^ 2 := by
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
  · have h0 : ∀ i < 12, v i = 0 := fun i hi => by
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

theorem lipschitz_clampc (a : ℤ) : LipschitzWith 1 (clampc a) := by
  have h : LipschitzWith 1 fun x : ℝ => x - a :=
    LipschitzWith.of_dist_le_mul fun x y => by simp
  exact (h.const_min 1).const_max 0

section Pointwise

variable {M : Type*} [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

/-- The standing assumptions on the twelve boundary distance functions. -/
structure Anchors (u : ℕ → M → ℝ) (K : ℝ≥0) : Prop where
  lip : ∀ i < 12, LipschitzWith K (u i)
  range : ∀ i < 12, ∀ y, |u i y| ≤ 6
  step : ∀ i < 11, ∀ y, |u i y - u (i + 1) y| ≤ 1
  close : ∀ y, |u 0 y + u 11 y| ≤ 1

/-- A linear form bounded by `K √G` has normalized coefficients of length at most `K`. -/
theorem normalized_grad_le {A G : Fin 2 → Fin 2 → ℝ} (hG : transf A G = one2) {K : ℝ}
    {P : ℝ × ℝ}
    (hP : ∀ w : Fin 2 → ℝ, |w 0 * P.1 + w 1 * P.2| ≤ K * Real.sqrt (quadForm G w)) :
    (A 0 0 * P.1 + A 1 0 * P.2) ^ 2 + (A 0 1 * P.1 + A 1 1 * P.2) ^ 2 ≤ K ^ 2 := by
  set a := A 0 0 * P.1 + A 1 0 * P.2 with ha
  set b := A 0 1 * P.1 + A 1 1 * P.2 with hb
  have h := hP (lin A ![a, b])
  rw [← quadForm_transf, hG, quadForm_one2] at h
  have h1 : lin A ![a, b] 0 * P.1 + lin A ![a, b] 1 * P.2 = a ^ 2 + b ^ 2 := by
    simp only [lin, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ha, hb]
    ring
  have h2 : RiemannSharp.sq ![a, b] = a ^ 2 + b ^ 2 := by simp [RiemannSharp.sq]
  rw [h1, h2, abs_of_nonneg (by positivity)] at h
  set r := Real.sqrt (a ^ 2 + b ^ 2) with hr
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  rw [← hr2] at h ⊢
  rcases hr0.eq_or_lt with h0 | h0
  · rw [← h0]
    simpa using sq_nonneg K
  · have : r ≤ K := by nlinarith
    exact pow_le_pow_left₀ hr0 this 2

omit [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] in
theorem det_A0_mul_areaDens (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    (A0 x₀ y₀ 0 0 * A0 x₀ y₀ 1 1 - A0 x₀ y₀ 0 1 * A0 x₀ y₀ 1 0) * areaDens x₀ y₀ = 1 := by
  obtain ⟨ha, hd⟩ := gram_det_pos x₀ hy₀
  have hp := Real.sqrt_pos.2 ha
  have hr := Real.sqrt_pos.2 (div_pos hd ha)
  have hdens : areaDens x₀ y₀ = Real.sqrt (gram x₀ y₀ 0 0) * Real.sqrt
      ((gram x₀ y₀ 0 0 * gram x₀ y₀ 1 1 - gram x₀ y₀ 0 1 ^ 2) / gram x₀ y₀ 0 0) := by
    rw [← Real.sqrt_mul ha.le, mul_div_cancel₀ _ ha.ne']
    rfl
  rw [hdens]
  simp only [A0, cholInv, cholInvPR, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
  field_simp

/-- **The pointwise calibration bound.** -/
theorem abs_calForm_le (x₀ : M) {x : Pl} (hx : (extChartAt (𝓡∂ 2) x₀).target ∈ 𝓝 x)
    {u : ℕ → M → ℝ} {K : ℝ≥0} (hu : Anchors u K)
    (hd : ∀ i < 12, DifferentiableAt ℝ (fun z => u i ((extChartAt (𝓡∂ 2) x₀).symm z)) x)
    (hcl : ∀ i < 12, ∀ a : ℕ, a < 12 → DifferentiableAt ℝ
      (fun z => clampc ((a : ℤ) - 6) (u i ((extChartAt (𝓡∂ 2) x₀).symm z))) x) :
    |calForm (fun i z => u i ((extChartAt (𝓡∂ 2) x₀).symm z)) x| ≤
      1048578 * (K : ℝ) ^ 2 * areaDens x₀ ((extChartAt (𝓡∂ 2) x₀).symm x) := by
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
  have hlen : ∀ i < 12, (v i).1 ^ 2 + (v i).2 ^ 2 ≤ (K : ℝ) ^ 2 := by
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
  calc D * |boxForm (fun i => cellN (u i (ψ x))) v| ≤ D * (1048578 * (K : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hmain hDpos.le
    _ = 1048578 * (K : ℝ) ^ 2 * D := by ring

/-- Lipschitz functions on `M`, read in a chart, are differentiable almost everywhere. -/
theorem ae_differentiableAt_comp_symm (x₀ : M) {f : M → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∀ᵐ x : Pl, x ∈ interior (extChartAt (𝓡∂ 2) x₀).target →
      DifferentiableAt ℝ (fun z => f ((extChartAt (𝓡∂ 2) x₀).symm z)) x := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  simp only [Classical.not_imp, mem_ofPred_eq] at hx
  obtain ⟨hxi, -⟩ := hx
  obtain ⟨ρ, hρ, C, -, hC⟩ := exists_lipschitzOnWith_symm x₀ (interior_subset hxi)
  set B := Metric.ball x ρ ∩ interior (extChartAt (𝓡∂ 2) x₀).target with hB
  have hBo : IsOpen B := Metric.isOpen_ball.inter isOpen_interior
  have hxB : x ∈ B := ⟨Metric.mem_ball_self hρ, hxi⟩
  have hLB : LipschitzOnWith (K * C) (fun z => f ((extChartAt (𝓡∂ 2) x₀).symm z)) B :=
    hf.comp_lipschitzOnWith (hC.mono (inter_subset_inter_right _
      (interior_subset.trans (extChartAt_target_subset_range x₀))))
  refine ⟨_, inter_mem_nhdsWithin _ (hBo.mem_nhds hxB), ?_⟩
  have h0 := ae_iff.1 (hLB.ae_differentiableWithinAt_of_mem (μ := (volume : Measure Pl)))
  refine measure_mono_null (fun z hz => ?_) h0
  simp only [Classical.not_imp, mem_inter_iff, mem_ofPred_eq] at hz ⊢
  exact ⟨hz.2, fun h => hz.1.2 (h.differentiableAt (hBo.mem_nhds hz.2))⟩

/-- The calibration bound holds almost everywhere in the interior of a chart. -/
theorem ae_abs_calForm_le (x₀ : M) {u : ℕ → M → ℝ} {K : ℝ≥0} (hu : Anchors u K) :
    ∀ᵐ x : Pl, x ∈ interior (extChartAt (𝓡∂ 2) x₀).target →
      |calForm (fun i z => u i ((extChartAt (𝓡∂ 2) x₀).symm z)) x| ≤
        1048578 * (K : ℝ) ^ 2 * areaDens x₀ ((extChartAt (𝓡∂ 2) x₀).symm x) := by
  have h1 : ∀ᵐ x : Pl, ∀ i : ℕ, i < 12 → x ∈ interior (extChartAt (𝓡∂ 2) x₀).target →
      DifferentiableAt ℝ (fun z => u i ((extChartAt (𝓡∂ 2) x₀).symm z)) x :=
    ae_all_iff.2 fun i => by
      by_cases hi : i < 12
      · filter_upwards [ae_differentiableAt_comp_symm x₀ (hu.lip i hi)] with x hx _ using hx
      · exact Eventually.of_forall fun x h => absurd h hi
  have h2 : ∀ᵐ x : Pl, ∀ i a : ℕ, i < 12 → x ∈ interior (extChartAt (𝓡∂ 2) x₀).target →
      DifferentiableAt ℝ
        (fun z => clampc ((a : ℤ) - 6) (u i ((extChartAt (𝓡∂ 2) x₀).symm z))) x :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun a => by
      by_cases hi : i < 12
      · filter_upwards [ae_differentiableAt_comp_symm x₀
          ((lipschitz_clampc ((a : ℤ) - 6)).comp (hu.lip i hi))] with x hx _ using hx
      · exact Eventually.of_forall fun x h => absurd h hi
  filter_upwards [h1, h2] with x hx1 hx2 hx
  exact abs_calForm_le x₀ (mem_interior_iff_mem_nhds.1 hx) hu (fun i hi => hx1 i hi hx)
    fun i hi a _ => hx2 i a hi hx

end Pointwise

section Integrated

variable {M : Type*} [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

/-- **The calibration bound, integrated over a piece of a chart.** -/
theorem lintegral_calForm_le (x₀ : M) {u : ℕ → M → ℝ} {K : ℝ≥0} (hu : Anchors u K) {S : Set Pl}
    (hS : MeasurableSet S) (hST : S ⊆ interior (extChartAt (𝓡∂ 2) x₀).target) :
    ∫⁻ x in S, ENNReal.ofReal
        |calForm (fun i z => u i ((extChartAt (𝓡∂ 2) x₀).symm z)) x| ≤
      ENNReal.ofReal (1048578 * (K : ℝ) ^ 2) *
        (ENNReal.ofReal (Real.pi / 4) * μH[2] ((extChartAt (𝓡∂ 2) x₀).symm '' S)) := by
  calc _ ≤ ∫⁻ x in S, ENNReal.ofReal (1048578 * (K : ℝ) ^ 2) *
        ENNReal.ofReal (areaDens x₀ ((extChartAt (𝓡∂ 2) x₀).symm x)) := by
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' hS]
        filter_upwards [ae_abs_calForm_le x₀ hu] with x hx hxS
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hx (hST hxS))
    _ = ENNReal.ofReal (1048578 * (K : ℝ) ^ 2) *
        ∫⁻ x in S, ENNReal.ofReal (areaDens x₀ ((extChartAt (𝓡∂ 2) x₀).symm x)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr
        exact lintegral_areaDens_le x₀ hS (hST.trans interior_subset)

end Integrated

end TorusCalib
