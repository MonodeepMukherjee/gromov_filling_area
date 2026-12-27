/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PlanarMobius
public import GromovFillingArea.IvanovRademacher
public import GromovFillingArea.IvanovCyclicAE

/-!
# Helpers for the cyclic family of a Riemannian disk

* `dir_order_closed`: `PlanarMobius.dir_order_at` for arcs that may touch the unit circle
  before their endpoint. The disk is scaled by `1/2` and each arc is prolonged radially from
  `e^{iθᵢ}/2` to `e^{iθᵢ}`; the prolonged arcs stay in the open disk before time `1`.
* `integral_box_eq`: `∫_box g (chart x) (1 - r) = ∫_{|z| < 1} g z` for every `g : ℂ → ℝ`, the
  polar change of variables. No measurability or integrability of `g` is needed.
-/

open Set Filter Topology Complex Real MeasureTheory

@[expose] public section

noncomputable section

namespace IvanovCyclicHelpers

/-- The arc `γ/2` on `[0, 1/2]`, followed by the radial segment from `γ 1 / 2` to `γ 1`. -/
def ext (γ : ℝ → ℂ) (t : ℝ) : ℂ := ((max 1 (2 * t) / 2 : ℝ) : ℂ) * γ (min (2 * t) 1)

theorem ext_of_le {γ : ℝ → ℂ} {t : ℝ} (ht : t ≤ 1 / 2) : ext γ t = 1 / 2 * γ (2 * t) := by
  rw [ext, max_eq_left (by linarith), min_eq_left (by linarith)]
  push_cast; ring

theorem ext_of_ge {γ : ℝ → ℂ} {t : ℝ} (ht : 1 / 2 ≤ t) : ext γ t = (t : ℂ) * γ 1 := by
  rw [ext, max_eq_right (by linarith), min_eq_right (by linarith)]
  push_cast; ring

theorem half_dir (w : ℂ) : (1 / 2 * w) / (‖1 / 2 * w‖ : ℂ) = w / (‖w‖ : ℂ) := by
  have h : ‖(1 / 2 : ℂ) * w‖ = 1 / 2 * ‖w‖ := by rw [norm_mul]; norm_num
  rw [h]
  push_cast
  exact mul_div_mul_left _ _ (by norm_num)

theorem tendsto_two_mul : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ => 2 * t) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mem_Ioi] at ht ⊢
    linarith

theorem ext_eventually (γ : ℝ → ℂ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ext γ t = 1 / 2 * γ (2 * t) := by
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  exact ext_of_le ht.2

theorem two_mul_mem {t : ℝ} (ht : 0 < t) (h : t ≤ 1 / 2) : 2 * t ∈ Ioc (0 : ℝ) 1 :=
  ⟨by linarith, by linarith⟩

/-- **Direction order from boundary order**, for arcs that may touch the circle. -/
theorem dir_order_closed {n : ℕ} {x : ℂ} (hx : ‖x‖ < 1) (γ : ℕ → ℝ → ℂ) (θ ψ : ℕ → ℝ)
    (hc : ∀ i < n, ContinuousOn (γ i) (Ioc 0 1))
    (hbdd : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, ‖γ i t‖ ≤ 1)
    (hne : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ≠ x)
    (hdir : ∀ i < n,
      Tendsto (fun t => (γ i t - x) / (‖γ i t - x‖ : ℂ)) (𝓝[>] 0) (𝓝 (exp (ψ i * I))))
    (hγx : ∀ i < n, Tendsto (γ i) (𝓝[>] 0) (𝓝 x))
    (hend : ∀ i < n, γ i 1 = exp (θ i * I))
    (hinj : ∀ i < n, ∀ j < n, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      γ i s = γ j t → i = j ∧ s = t)
    (hθ : ∀ i j, i < j → j < n → θ i < θ j) (hθw : ∀ i < n, θ i < θ 0 + 2 * π) :
    ∃ ψ' : ℕ → ℝ, (∀ i < n, exp (ψ' i * I) = exp (ψ i * I)) ∧
      (∀ i j, i < j → j < n → ψ' i ≤ ψ' j) ∧ ∀ i < n, ψ' i ≤ ψ' 0 + 2 * π := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hn1 : ∀ i < n, ‖γ i 1‖ = 1 := fun i hi => by
    rw [hend i hi, norm_exp_ofReal_mul_I]
  have hx2 : ‖1 / 2 * x‖ = 1 / 2 * ‖x‖ := by rw [norm_mul]; norm_num
  have hlo : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, t ≤ 1 / 2 → ‖ext (γ i) t‖ ≤ 1 / 2 := by
    intro i hi t ht h
    have := hbdd i hi _ (two_mul_mem ht.1 h)
    rw [ext_of_le h, norm_mul]
    norm_num
    linarith
  have hhi : ∀ i < n, ∀ t : ℝ, 1 / 2 ≤ t → ‖ext (γ i) t‖ = t := by
    intro i hi t h
    rw [ext_of_ge h, norm_mul, hn1 i hi, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  refine PlanarMobius.dir_order_at (x := 1 / 2 * x) (by rw [hx2]; linarith [norm_nonneg x])
    (fun i => ext (γ i)) θ ψ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hθ hθw
  · intro i hi
    have hm : ContinuousOn (fun t : ℝ => γ i (min (2 * t) 1)) (Ioc 0 1) :=
      (hc i hi).comp (by fun_prop)
        fun t ht => ⟨lt_min (by linarith [ht.1]) one_pos, min_le_right _ _⟩
    have hk : Continuous fun t : ℝ => ((max 1 (2 * t) / 2 : ℝ) : ℂ) := by fun_prop
    exact hk.continuousOn.mul hm
  · intro i hi t ht
    rcases le_total t (1 / 2) with h | h
    · linarith [hlo i hi t ht h]
    · exact (hhi i hi t h).le.trans ht.2
  · intro i hi t ht he
    rcases le_total t (1 / 2) with h | h
    · simp only [ext_of_le h] at he
      exact hne i hi _ (two_mul_mem ht.1 h) (mul_left_cancel₀ (by norm_num) he)
    · have := hhi i hi t h
      rw [he, hx2] at this
      linarith
  · intro i hi
    refine ((hdir i hi).comp tendsto_two_mul).congr' ?_
    filter_upwards [ext_eventually (γ i)] with t ht
    simp only [Function.comp, ht, ← mul_sub, half_dir]
  · intro i hi
    refine (((hγx i hi).comp tendsto_two_mul).const_mul (1 / 2 : ℂ)).congr' ?_
    filter_upwards [ext_eventually (γ i)] with t ht
    exact ht.symm
  · intro i hi t ht
    rcases le_total t (1 / 2) with h | h
    · linarith [hlo i hi t ⟨ht.1, ht.2.le⟩ h]
    · exact (hhi i hi t h).le.trans_lt ht.2
  · intro i hi
    rw [ext_of_ge (by norm_num), hend i hi, ofReal_one, one_mul]
  · intro i hi j hj s hs t ht h
    change ext (γ i) s = ext (γ j) t at h
    have hN := congrArg norm h
    rcases le_or_gt s (1 / 2) with h2 | h2 <;> rcases le_or_gt t (1 / 2) with h3 | h3
    · rw [ext_of_le h2, ext_of_le h3] at h
      have := hinj i hi j hj _ (two_mul_mem hs.1 h2) _ (two_mul_mem ht.1 h3)
        (mul_left_cancel₀ (by norm_num) h)
      exact ⟨this.1, by linarith [this.2]⟩
    · rw [hhi j hj t h3.le] at hN
      linarith [hlo i hi s hs h2]
    · rw [hhi i hi s h2.le] at hN
      linarith [hlo j hj t ht h3]
    · rw [hhi i hi s h2.le, hhi j hj t h3.le] at hN
      subst hN
      rw [ext_of_ge h2.le, ext_of_ge h2.le] at h
      have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.1.ne'
      exact ⟨(hinj i hi j hj 1 h1 1 h1 (mul_left_cancel₀ hs0 h)).1, rfl⟩

theorem det_L : LinearMap.det ((IvanovRademacher.L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, IvanovRademacher.L_apply]

/-- Off the real axis, every point of the open disk is in the image of the open box. -/
theorem exists_chart {z : ℂ} (hz : ‖z‖ < 1) (him : z.im ≠ 0) :
    ∃ x ∈ IvanovRademacher.obox, IvanovPolarChart.chart x = z := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => him (by simp [h])
  have hlt : (-z).arg < π := lt_of_le_of_ne (arg_le_pi _) fun h => him (by
    have := (arg_eq_pi_iff.1 h).2
    simpa using this)
  refine ⟨((-z).arg + π, 1 - ‖z‖), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · change 0 < (-z).arg + π
    linarith [neg_pi_lt_arg (-z)]
  · change (-z).arg + π < 2 * π
    linarith
  · change 0 < 1 - ‖z‖
    linarith
  · change 1 - ‖z‖ < 1
    linarith
  · have h := norm_mul_exp_arg_mul_I (-z)
    rw [norm_neg] at h
    rw [IvanovPolarChart.chart, IvanovPolarChart.clamp01_of_mem
      ⟨by change 0 ≤ 1 - ‖z‖; linarith, by change 1 - ‖z‖ ≤ 1; linarith⟩]
    push_cast
    rw [add_mul, Complex.exp_add, exp_pi_mul_I]
    linear_combination -h

theorem norm_chart_lt {x : ℝ × ℝ} (hx : x ∈ IvanovRademacher.obox) :
    ‖IvanovPolarChart.chart x‖ < 1 := by
  have h0 : 0 < x.2 := hx.2.1
  have h1 : x.2 < 1 := hx.2.2
  rw [IvanovPolarChart.chart, IvanovPolarChart.clamp01_of_mem ⟨h0.le, h1.le⟩, norm_mul,
    norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

/-- The polar chart covers the disk up to a null set. -/
theorem preimage_ball_ae_eq :
    (measurableEquivRealProd.symm ⁻¹' Metric.ball (0 : ℂ) 1 : Set (ℝ × ℝ)) =ᵐ[volume]
      IvanovRademacher.G '' IvanovRademacher.obox := by
  refine eventuallyEqSet_iff.2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (IvanovCyclicAE.volume_line_snd 0)] with y hy
  constructor
  · intro h
    have hn : ‖measurableEquivRealProd.symm y‖ < 1 := by simpa using h
    obtain ⟨x, hx, hxy⟩ := exists_chart hn hy
    rw [IvanovRademacher.chart_eq_G hx] at hxy
    exact ⟨x, hx, measurableEquivRealProd.symm.injective hxy⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_preimage, ← IvanovRademacher.chart_eq_G hx, mem_ball_zero_iff]
    exact norm_chart_lt hx

/-- **Polar change of variables** between the box and the unit disk. -/
theorem integral_box_eq (g : ℂ → ℝ) :
    ∫ x in IvanovPolar.box, g (IvanovPolarChart.chart x) * (1 - x.2) =
      ∫ z in Metric.ball (0 : ℂ) 1, g z := by
  have hmeas : MeasurableSet IvanovRademacher.obox := measurableSet_Ioo.prod measurableSet_Ioo
  rw [setIntegral_congr_set IvanovRademacher.box_ae_eq,
    ← (volume_preserving_equiv_real_prod.symm).setIntegral_preimage_emb
      measurableEquivRealProd.symm.measurableEmbedding g,
    setIntegral_congr_set preimage_ball_ae_eq,
    integral_image_eq_integral_abs_det_fderiv_smul volume hmeas
      (fun x _ => (IvanovRademacher.hasFDerivAt_G x).hasFDerivWithinAt)
      IvanovRademacher.injOn_G]
  refine setIntegral_congr_fun hmeas fun x hx => ?_
  have h1 : x.2 < 1 := hx.2.2
  rw [IvanovRademacher.det_G_eq, det_L, mul_one, abs_of_pos (by linarith),
    IvanovRademacher.chart_eq_G hx, smul_eq_mul, mul_comm]

end IvanovCyclicHelpers
