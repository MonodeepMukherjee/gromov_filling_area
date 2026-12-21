/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovCyclicAssembly
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The `cyclic` field almost everywhere, and the sharp `2π` bound for disk models

* `ae_box_chart_not_mem`: the polar chart pulls null sets of `ℂ` back to null sets of the box.
  Off the null lines `θ ∈ {0, 2π}`, `r = 1`, the chart is inverted by the differentiable map
  `z ↦ (arg (-z) + π, 1 - ‖z‖)`, which sends null sets to null sets.
* `ae_differentiableAt_chart`: by Rademacher, a Lipschitz `f : ℂ → ℝ` is differentiable at
  `chart x` for a.e. `x` in the box.
* `two_pi_le_area_of_frames`: **Ivanov's sharp bound for disk models.** Suppose:
  - the distance-type functions `f n i` are Lipschitz, with circle-distance boundary values
    and `f n n = f n 0`;
  - at a.e. box point where they are differentiable, their gradients have the frame form
    `d fᵢ = -⟪e^{iΦ(ψᵢ)}, A ·⟫` for a positive frame `A (chart x)` with ordered directions `ψ`.
    This hypothesis is what `IvanovFrameGradient.fderiv_eq_frame`,
    `IvanovCyclicAssembly.frame_unit`
    and `PlanarMobius.dir_order_at` give from shortest paths.
  Then `2π ≤ ∫_box det A(chart x) · (1 - r)`, which is the Riemannian area of the disk.
-/

open Set Filter Topology Complex Real MeasureTheory IvanovPolarDisk IvanovPolarChart
  IvanovFrameOrder IvanovCyclicAssembly

@[expose] public section

noncomputable section

namespace IvanovCyclicAE

/-- The inverse of the polar chart, encoded in `ℂ` as `θ + r i`. -/
def polarInv (z : ℂ) : ℂ := (((-z).log.im + π : ℝ) : ℂ) + ((1 - ‖z‖ : ℝ) : ℂ) * I

/-- Where the inverse is differentiable: off the closed positive real ray. -/
def goodSet : Set ℂ := {z | -z ∈ slitPlane}

theorem differentiableOn_polarInv : DifferentiableOn ℝ polarInv goodSet := by
  intro z hz
  have hz0 : z ≠ 0 := by
    intro h; subst h; simp [goodSet] at hz
  have hlog : DifferentiableAt ℝ (fun w : ℂ => (-w).log) z :=
    ((differentiableAt_id.neg).clog hz).restrictScalars ℝ
  have him : DifferentiableAt ℝ (fun w : ℂ => (-w).log.im) z :=
    imCLM.differentiableAt.comp z hlog
  have hn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) z := differentiableAt_id.norm ℝ hz0
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold polarInv
  refine DifferentiableAt.add ?_ ?_
  · exact ofRealCLM.differentiableAt.comp z (him.add_const π)
  · exact (ofRealCLM.differentiableAt.comp z (hn.const_sub 1)).mul_const I

theorem chart_mem_goodSet {x : ℝ × ℝ} (hθ : x.1 ∈ Ioo 0 (2 * π)) (hr : x.2 < 1) :
    chart x ∈ goodSet := by
  have hc : 0 < 1 - clamp01 x.2 := by
    unfold clamp01
    rcases le_total 0 x.2 with h | h
    · rw [min_eq_right (by linarith : x.2 ≤ 1), max_eq_right h]; linarith
    · rw [min_eq_right (by linarith : x.2 ≤ 1), max_eq_left h]; norm_num
  change -chart x ∈ slitPlane
  unfold chart
  rw [mem_slitPlane_iff]
  simp only [neg_re, neg_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
    add_zero, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  by_cases hs : Real.sin x.1 = 0
  · left
    have hc1 : Real.cos x.1 = -1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.1 hs with h | h
      · exfalso
        obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff x.1).1 h
        have hk0 : (0 : ℝ) < k := by
          have := hθ.1; rw [← hk] at this
          exact pos_of_mul_pos_left this (by positivity) |> fun h => by
            have : 0 < (k : ℝ) * (2 * π) := by rw [hk]; exact hθ.1
            exact pos_of_mul_pos_left this (by positivity)
        have hk1 : (k : ℝ) < 1 := by
          have : (k : ℝ) * (2 * π) < 1 * (2 * π) := by rw [hk, one_mul]; exact hθ.2
          exact lt_of_mul_lt_mul_right this (by positivity)
        have : (0 : ℤ) < k := by exact_mod_cast hk0
        have : k < (1 : ℤ) := by exact_mod_cast hk1
        omega
      · exact h
    rw [hc1]; nlinarith
  · right; exact fun h => hs (by
      have := mul_eq_zero.1 (neg_eq_zero.1 h)
      exact this.resolve_left hc.ne')

theorem polarInv_chart {x : ℝ × ℝ} (hθ : x.1 ∈ Ioc 0 (2 * π)) (hr : x.2 ∈ Ico (0 : ℝ) 1) :
    polarInv (chart x) = (x.1 : ℂ) + (x.2 : ℂ) * I := by
  have hc : clamp01 x.2 = x.2 := clamp01_of_mem ⟨hr.1, hr.2.le⟩
  have hpos : 0 < 1 - x.2 := by linarith [hr.2]
  have hneg : -chart x = ((1 - x.2 : ℝ) : ℂ) * exp (((x.1 - π : ℝ) : ℂ) * I) := by
    simp only [chart, hc]
    push_cast
    rw [show ((x.1 : ℂ) - π) * I = x.1 * I + (-1 : ℤ) * (π * I) by push_cast; ring,
      Complex.exp_add]
    rw [show ((-1 : ℤ) : ℂ) * (π * I) = -(π * I) by push_cast; ring, Complex.exp_neg,
      exp_pi_mul_I]
    ring
  have harg : (-chart x).arg = x.1 - π := by
    rw [hneg, arg_real_mul _ hpos, exp_mul_I]
    exact arg_cos_add_sin_mul_I
      (⟨by linarith [hθ.1], by linarith [hθ.2]⟩ : x.1 - π ∈ Ioc (-π) π)
  have hnorm : ‖chart x‖ = 1 - x.2 := by
    rw [chart, hc, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos hpos]
  unfold polarInv
  rw [log_im, harg, hnorm]
  push_cast; ring

/-- Null lines of the box. -/
theorem volume_line_fst (c : ℝ) : volume {x : ℝ × ℝ | x.1 = c} = 0 := by
  have : {x : ℝ × ℝ | x.1 = c} = {c} ×ˢ univ := by ext x; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp

theorem volume_line_snd (c : ℝ) : volume {x : ℝ × ℝ | x.2 = c} = 0 := by
  have : {x : ℝ × ℝ | x.2 = c} = univ ×ˢ {c} := by ext x; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp

/-- **The chart pulls null sets back to null sets** (on the box). -/
theorem ae_box_chart_not_mem {N : Set ℂ} (hN : volume N = 0) :
    ∀ᵐ x ∂(volume.restrict IvanovPolar.box), chart x ∉ N := by
  set S := measurableEquivRealProd '' (polarInv '' (N ∩ goodSet))
  have hS : volume S = 0 := by
    have h1 : volume (polarInv '' (N ∩ goodSet)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (differentiableOn_polarInv.mono inter_subset_right) (measure_mono_null
          inter_subset_left hN)
    have : S = measurableEquivRealProd.symm ⁻¹' (polarInv '' (N ∩ goodSet)) := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩; simpa using ha
      · intro hy; exact ⟨_, hy, by simp⟩
    rw [this, (volume_preserving_equiv_real_prod.symm).measure_preimage_equiv]
    exact h1
  have hL : ∀ᵐ x : ℝ × ℝ ∂volume, x.1 ≠ 0 ∧ x.1 ≠ 2 * π ∧ x.2 ≠ 1 ∧ x ∉ S := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_line_fst 0),
      measure_eq_zero_iff_ae_notMem.1 (volume_line_fst (2 * π)),
      measure_eq_zero_iff_ae_notMem.1 (volume_line_snd 1),
      measure_eq_zero_iff_ae_notMem.1 hS] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hbox : MeasurableSet IvanovPolar.box := measurableSet_Icc.prod measurableSet_Icc
  refine (ae_restrict_iff' hbox).2 (hL.mono fun x hx hxb hxN => ?_)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨⟨hθ0, hθ1⟩, ⟨hr0, hr1⟩⟩ := hxb
  have hθ : x.1 ∈ Ioo 0 (2 * π) := ⟨lt_of_le_of_ne hθ0 (Ne.symm h1), lt_of_le_of_ne hθ1 h2⟩
  have hr : x.2 < 1 := lt_of_le_of_ne hr1 h3
  apply h4
  refine ⟨polarInv (chart x), ⟨chart x, ⟨hxN, chart_mem_goodSet hθ hr⟩, rfl⟩, ?_⟩
  rw [polarInv_chart ⟨hθ.1, hθ.2.le⟩ ⟨hr0, hr⟩]
  ext <;> simp [measurableEquivRealProd]

/-- **Rademacher through the chart.** -/
theorem ae_differentiableAt_chart {K : NNReal} {f : ℂ → ℝ} (hf : LipschitzWith K f) :
    ∀ᵐ x ∂(volume.restrict IvanovPolar.box), DifferentiableAt ℝ f (chart x) := by
  have h := hf.ae_differentiableAt (μ := (volume : Measure ℂ))
  have hN : volume {z : ℂ | ¬DifferentiableAt ℝ f z} = 0 := ae_iff.1 h
  exact (ae_box_chart_not_mem hN).mono fun x hx => by simpa using hx

theorem ae_box_r_mem :
    ∀ᵐ x ∂(volume.restrict IvanovPolar.box), x.2 ∈ Ioo (0 : ℝ) 1 := by
  have hbox : MeasurableSet IvanovPolar.box := measurableSet_Icc.prod measurableSet_Icc
  have h0 := measure_eq_zero_iff_ae_notMem.1 (volume_line_snd 0)
  have h1 := measure_eq_zero_iff_ae_notMem.1 (volume_line_snd 1)
  refine (ae_restrict_iff' hbox).2 ((h0.and h1).mono fun x hx hxb => ?_)
  obtain ⟨-, ⟨hr0, hr1⟩⟩ := hxb
  exact ⟨lt_of_le_of_ne hr0 (Ne.symm hx.1), lt_of_le_of_ne hr1 hx.2⟩

/-- **Ivanov's sharp filling bound for disk models.** -/
theorem two_pi_le_area_of_frames (A : ℂ → (ℂ →L[ℝ] ℂ))
    (hA : ∀ᵐ x ∂(volume.restrict IvanovPolar.box), IsPositive (A (chart x)))
    {K : NNReal} (f : ℕ → ℕ → ℂ → ℝ)
    (hL : ∀ n, 2 ≤ n → ∀ i ≤ n, LipschitzWith K (f n i))
    (hb : ∀ n, 2 ≤ n → ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * π),
      f n i (exp (θ * I)) = IvanovPeriodic.cdist (θ - i * (2 * π / n)))
    (hfn : ∀ n, 2 ≤ n → f n n = f n 0)
    (hgrad : ∀ n, 2 ≤ n → ∀ᵐ x ∂(volume.restrict IvanovPolar.box), x.2 ∈ Ioo (0 : ℝ) 1 →
      (∀ i < n, DifferentiableAt ℝ (f n i) (chart x)) →
      ∃ ψ : ℕ → ℝ, (∀ i j, i < j → j < n → ψ i ≤ ψ j) ∧ (∀ i < n, ψ i ≤ ψ 0 + 2 * π) ∧
        ∀ i < n, ∀ u, fderiv ℝ (f n i) (chart x) u =
          -((exp (frameAngle (A (chart x)) (ψ i) * I)).re * (A (chart x) u).re +
            (exp (frameAngle (A (chart x)) (ψ i) * I)).im * (A (chart x) u).im))
    (hρ : IntegrableOn (fun x : ℝ × ℝ => detC (A (chart x)) * (1 - x.2)) IvanovPolar.box) :
    2 * π ≤ ∫ x in IvanovPolar.box, detC (A (chart x)) * (1 - x.2) := by
  refine two_pi_le_area hρ fun n hn => CyclicFamily.ofChart (f n) (hL n hn) (hb n hn) ?_
  have hdiff : ∀ᵐ x ∂(volume.restrict IvanovPolar.box),
      ∀ i, i < n → DifferentiableAt ℝ (f n i) (chart x) := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : i < n
    · exact (ae_differentiableAt_chart (hL n hn i hi.le)).mono fun x hx _ => hx
    · exact Eventually.of_forall fun x h => absurd h hi
  filter_upwards [hgrad n hn, hdiff, hA, ae_box_r_mem] with x hg hd hAx hr
  obtain ⟨ψ, hψ, hw, hfd⟩ := hg hr hd
  exact cyclic_at hAx (by omega) (f n) (hfn n hn) ψ hψ hw hr hd hfd

end IvanovCyclicAE
