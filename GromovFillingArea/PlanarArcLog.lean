/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PlanarArcOrder
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting

/-!
# A continuous logarithm of an arc with an initial direction

An arc `γ : (0,1] → ℂ ∖ {0}` whose direction `γ t / ‖γ t‖` tends to `e^{iψ}` as `t → 0⁺`
has a continuous logarithm `L` with `Im L → ψ`; if also `γ → 0`, then `Re L → -∞`.

* Near `0`, `γ t · e^{-iψ}` lies in the slit plane, so `L = log (γ e^{-iψ}) + iψ` there.
* On `[δ, 1]`, `L` continues by path lifting through the covering `exp : ℂ → ℂ ∖ {0}`
  (`Complex.isCoveringMap_exp`).

This discharges the logarithm hypotheses of `PlanarArcOrder.arc_order`; see
`arc_order_of_dir`.
-/

open Set Filter Topology Complex Real

@[expose] public section

noncomputable section

namespace PlanarArcLog

theorem mul_mem_slitPlane {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ slitPlane) :
    (r : ℂ) * z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  simp only [re_ofReal_mul, im_ofReal_mul]
  rcases hz with h | h
  · exact Or.inl (mul_pos hr h)
  · exact Or.inr (mul_ne_zero hr.ne' h)

theorem exp_neg_mul_exp (ψ : ℝ) : exp (-(ψ * I)) * exp (ψ * I) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- **Continuous logarithm of an arc with an initial direction.** -/
theorem exists_log {ψ : ℝ} (γ : ℝ → ℂ) (hc : ContinuousOn γ (Ioc 0 1))
    (h0 : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ≠ 0)
    (hdir : Tendsto (fun t => γ t / (‖γ t‖ : ℂ)) (𝓝[>] 0) (𝓝 (exp (ψ * I)))) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Ioc 0 1) ∧ (∀ t ∈ Ioc (0 : ℝ) 1, exp (L t) = γ t) ∧
      Tendsto (fun t => (L t).im) (𝓝[>] 0) (𝓝 ψ) := by
  set Ψ : ℝ → ℂ := fun t => γ t * exp (-(ψ * I))
  set u : ℝ → ℂ := fun t => γ t / (‖γ t‖ : ℂ) * exp (-(ψ * I))
  have hu : Tendsto u (𝓝[>] 0) (𝓝 1) := by
    have := hdir.mul_const (exp (-(ψ * I)))
    rwa [mul_comm (exp (ψ * I)), exp_neg_mul_exp] at this
  have hΨu : ∀ t ∈ Ioc (0 : ℝ) 1, Ψ t = ((‖γ t‖ : ℝ) : ℂ) * u t := by
    intro t ht
    have : (‖γ t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h0 t ht)
    simp only [Ψ, u]; field_simp
  -- the slit-plane window `(0, δ]`
  obtain ⟨a, ha0, ha⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (hu.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane))
  set δ := min (a / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith [ha0.out]) (by norm_num)
  have hδa : δ < a := lt_of_le_of_lt (min_le_left _ _) (by linarith [ha0.out])
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hslit : ∀ t ∈ Ioc (0 : ℝ) δ, Ψ t ∈ slitPlane := by
    intro t ht
    have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hδ1.le⟩
    rw [hΨu t ht1]
    exact mul_mem_slitPlane (norm_pos_iff.2 (h0 t ht1)) (ha ⟨ht.1, ht.2.trans_lt hδa⟩)
  have hsubδ : Ioc (0 : ℝ) δ ⊆ Ioc 0 1 := fun t ht => ⟨ht.1, ht.2.trans hδ1.le⟩
  have hΨc : ContinuousOn Ψ (Ioc 0 δ) := (hc.mono hsubδ).mul continuousOn_const
  set Lloc : ℝ → ℂ := fun t => log (Ψ t) + ψ * I
  have hLc : ContinuousOn Lloc (Ioc 0 δ) :=
    (hΨc.clog hslit).add continuousOn_const
  have hLexp : ∀ t ∈ Ioc (0 : ℝ) δ, exp (Lloc t) = γ t := by
    intro t ht
    have hne : Ψ t ≠ 0 := slitPlane_ne_zero (hslit t ht)
    simp only [Lloc, Complex.exp_add, exp_log hne, Ψ, mul_assoc, exp_neg_mul_exp, mul_one]
  -- path lifting on `[δ, 1]`
  have hpath : ∀ v : unitInterval, δ + (v : ℝ) * (1 - δ) ∈ Ioc (0 : ℝ) 1 := by
    intro v
    have := v.2.1; have := v.2.2
    constructor <;> nlinarith
  let γI : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun v => ⟨γ (δ + (v : ℝ) * (1 - δ)), h0 _ (hpath v)⟩, by
      refine Continuous.subtype_mk ?_ _
      exact hc.comp_continuous (by fun_prop) hpath⟩
  obtain ⟨Γ, hΓ, hΓ0⟩ := isCoveringMap_exp.exists_path_lifts γI (Lloc δ) (by
    apply Subtype.ext
    change γ (δ + ((0 : unitInterval) : ℝ) * (1 - δ)) = exp (Lloc δ)
    rw [hLexp δ ⟨hδ0, le_rfl⟩]; simp)
  have hΓexp : ∀ v, exp (Γ v) = γ (δ + (v : ℝ) * (1 - δ)) := fun v =>
    congrArg Subtype.val (congrFun hΓ v)
  set Λ : ℝ → ℂ := fun s => Γ (projIcc 0 1 zero_le_one s)
  have hΛc : Continuous Λ := Γ.continuous.comp continuous_projIcc
  set L : ℝ → ℂ := fun t => Lloc (min t δ) + Λ ((t - δ) / (1 - δ)) - Lloc δ
  have hlow : ∀ t ≤ δ, Λ ((t - δ) / (1 - δ)) = Lloc δ := by
    intro t ht
    have : (t - δ) / (1 - δ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)
    simp only [Λ, projIcc_of_le_left _ this]
    exact hΓ0
  refine ⟨L, ?_, fun t ht => ?_, ?_⟩
  · have hmaps : MapsTo (fun t : ℝ => min t δ) (Ioc 0 1) (Ioc 0 δ) := fun t ht =>
      ⟨lt_min ht.1 hδ0, min_le_right _ _⟩
    refine ((hLc.comp (continuous_id.min continuous_const).continuousOn hmaps).add ?_).sub
      continuousOn_const
    exact (hΛc.comp (by fun_prop)).continuousOn
  · rcases le_or_gt t δ with h | h
    · simp only [L, min_eq_left h, hlow t h, add_sub_cancel_right]
      exact hLexp t ⟨ht.1, h⟩
    · simp only [L, min_eq_right h.le, add_sub_cancel_left, Λ]
      have hv : (t - δ) / (1 - δ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
      rw [projIcc_of_mem _ hv, hΓexp]
      congr 1
      change δ + (t - δ) / (1 - δ) * (1 - δ) = t
      rw [div_mul_cancel₀ _ (by linarith)]; ring
  · have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (L t).im = arg (u t) + ψ := by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds hδ0)] with t ht htδ
      have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, htδ.le.trans hδ1.le⟩
      simp only [L, min_eq_left htδ.le, hlow t htδ.le, add_sub_cancel_right, Lloc, add_im,
        log_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero]
      rw [hΨu t ht1, arg_real_mul _ (norm_pos_iff.2 (h0 t ht1))]
    have hlim : Tendsto (fun t => arg (u t) + ψ) (𝓝[>] 0) (𝓝 ψ) := by
      have := ((continuousAt_arg one_mem_slitPlane).tendsto.comp hu).add_const ψ
      simpa [arg_one] using this
    exact hlim.congr' (hev.mono fun t h => h.symm)

/-- If moreover `γ → 0`, the real part of any continuous logarithm tends to `-∞`. -/
theorem re_tendsto_atBot (γ L : ℝ → ℂ) (h0 : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ≠ 0)
    (hexp : ∀ t ∈ Ioc (0 : ℝ) 1, exp (L t) = γ t) (hγ : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => (L t).re) (𝓝[>] 0) atBot := by
  have hn : Tendsto (fun t => ‖γ t‖) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hγ.norm, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds one_pos)] with t ht ht1
    exact norm_pos_iff.2 (h0 t ⟨ht, ht1.le⟩)
  refine (Real.tendsto_log_nhdsGT_zero.comp hn).congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds one_pos)] with t ht ht1
  exact (PlanarArcOrder.re_eq_log (hexp t ⟨ht, ht1.le⟩)).symm

/-- **Cyclic order from initial directions.** Disjoint injective arcs from the centre of the
unit disk to its boundary circle, with initial directions `ψ₀ < ⋯ < ψₙ₋₁ < ψ₀ + 2π`, have
logarithms whose boundary angles are in the same order within one turn. -/
theorem arc_order_of_dir {n : ℕ} (γ : ℕ → ℝ → ℂ) (ψ : ℕ → ℝ)
    (hc : ∀ i < n, ContinuousOn (γ i) (Ioc 0 1))
    (h0 : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ≠ 0)
    (hdir : ∀ i < n,
      Tendsto (fun t => γ i t / (‖γ i t‖ : ℂ)) (𝓝[>] 0) (𝓝 (exp (ψ i * I))))
    (hγ0 : ∀ i < n, Tendsto (γ i) (𝓝[>] 0) (𝓝 0))
    (hin : ∀ i < n, ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ i t‖ < 1) (hbd : ∀ i < n, ‖γ i 1‖ = 1)
    (hinj : ∀ i < n, ∀ j < n, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      γ i s = γ j t → i = j ∧ s = t)
    (hψ : ∀ i j, i < j → j < n → ψ i < ψ j) (hwrap : ∀ i < n, ψ i < ψ 0 + 2 * π) :
    ∃ L : ℕ → ℝ → ℂ, (∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, exp (L i t) = γ i t) ∧
      (∀ i j, i < j → j < n → (L i 1).im < (L j 1).im) ∧
      ∀ i < n, (L i 1).im < (L 0 1).im + 2 * π := by
  have H := fun i (hi : i < n) => exists_log (γ i) (hc i hi) (h0 i hi) (hdir i hi)
  set L : ℕ → ℝ → ℂ := fun i => if hi : i < n then (H i hi).choose else fun _ => 0
  have hL : ∀ i (hi : i < n), L i = (H i hi).choose := fun i hi => by simp [L, hi]
  have hLc : ∀ i < n, ContinuousOn (L i) (Ioc 0 1) := fun i hi =>
    hL i hi ▸ (H i hi).choose_spec.1
  have hLe : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, exp (L i t) = γ i t := fun i hi =>
    hL i hi ▸ (H i hi).choose_spec.2.1
  have hLi : ∀ i < n, Tendsto (fun t => (L i t).im) (𝓝[>] 0) (𝓝 (ψ i)) := fun i hi =>
    hL i hi ▸ (H i hi).choose_spec.2.2
  refine ⟨L, hLe, PlanarArcOrder.arc_order γ L ψ hLc hLe
    (fun i hi => re_tendsto_atBot (γ i) (L i) (h0 i hi) (hLe i hi) (hγ0 i hi))
    hLi hin hbd hinj hψ hwrap⟩

end PlanarArcLog
