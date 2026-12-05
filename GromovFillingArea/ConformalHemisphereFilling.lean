/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ConformalAreaFormula
public import GromovFillingArea.StereographicPu
public import GromovFillingArea.AntipodalRadius
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# `8 ≤ μH[2]` for fillings conformally parametrized by the round hemisphere

Let `F : IsometricFilling M` and let `Φ : closedBall 0 1 → M` parametrize `M` by the closed unit
disk (the stereographic model of the closed round hemisphere) so that

* `Φ` is continuous on the closed disk and injective on the open disk `𝔻`;
* `Φ` is **conformal with factor `λ`** on `𝔻`: for `z ∈ 𝔻` and `ε > 0`, points `w₁, w₂` close
  to `z` satisfy `|dist (Φ w₁) (Φ w₂) - λ(z) |w₁ - w₂|| ≤ ε |w₁ - w₂|`, with `λ` continuous and
  positive. This is the metric content of "`M` carries the Riemannian metric `λ² |dw|²`";
* the ends match the boundary: `Φ (e^{iθ}) = F.ι θ`.

Then `8 ≤ μH[2] univ` (`eight_le_muH_of_conformal_hemisphere`), i.e. Gromov's bound
`Area(M) ≥ 2π` in Mathlib's unnormalized Hausdorff units. Assembly:

1. **Area formula** (`ConformalAreaFormula.area_lower_bound`):
   `(4/π) ∫_𝔻 λ² ≤ μH[2] (Φ '' 𝔻)`.
2. **Chart change** (`StereographicPu.conformalArea_gnomonicFactor`): `∫_𝔻 λ²` is the conformal
   area of `ρ = gnomonicFactor λ` in the gnomonic chart of `PuCrofton`.
3. **Boundary condition** (`lineLength_ge_pi`): each projective line `ℓ(p, φ)` is a curve in `𝔻`
   from `e^{i(φ - π/2)}` to `e^{i(φ + π/2)}`; these boundary points are at distance `π` in `M`, and
   the metric mean value inequality `dist_le_integral_of_speed` bounds that distance by the
   `λ`-length of the curve, which is `lineLength ρ p φ`.
4. **Pu's inequality** (`PuCrofton.conformal_hemisphere_area_ge_two_pi`): `∫_𝔻 λ² ≥ 2π`.
-/

open MeasureTheory Set Real Filter Metric Topology Complex
open scoped ENNReal

@[expose] public section

noncomputable section

namespace ConformalHemisphereFilling

open PuCrofton StereographicPu

/-! ### A metric mean value inequality -/

/-- **Metric mean value inequality.** If `f : ℝ → X` is continuous on `[a, b]` and its upper
right metric speed at every `t ∈ [a, b)` is at most `v t`, with `v` continuous, then
`dist (f a) (f b) ≤ ∫_a^b v`. -/
theorem dist_le_integral_of_speed {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {v : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hv : Continuous v)
    (hspeed : ∀ t ∈ Ico a b, ∀ r, v t < r → ∀ᶠ τ in 𝓝[>] t, dist (f t) (f τ) ≤ r * (τ - t)) :
    dist (f a) (f b) ≤ ∫ t in a..b, v t := by
  have hF : ContinuousOn (fun x => dist (f a) (f x)) (Icc a b) :=
    continuous_dist.comp_continuousOn (continuousOn_const.prodMk hf)
  have hB : ∀ x, HasDerivAt (fun u => ∫ t in a..u, v t) (v x) x := fun x =>
    (hv.integral_hasStrictDerivAt a x).hasDerivAt
  have hBc : ContinuousOn (fun u => ∫ t in a..u, v t) (Icc a b) := fun x _ =>
    (hB x).continuousAt.continuousWithinAt
  have hbound : ∀ t ∈ Ico a b, ∀ r, v t < r →
      ∃ᶠ τ in 𝓝[>] t, slope (fun x => dist (f a) (f x)) t τ < r := by
    intro t ht r hr
    have hr' : v t < (v t + r) / 2 := by linarith
    have h1 := hspeed t ht _ hr'
    have h2 : ∀ᶠ τ in 𝓝[>] t, t < τ := self_mem_nhdsWithin
    refine Eventually.frequently ((h1.and h2).mono fun τ hτ => ?_)
    obtain ⟨hd, hlt⟩ := hτ
    have hpos : 0 < τ - t := by linarith
    rw [slope_def_field, div_lt_iff₀ hpos]
    beta_reduce
    have htri := dist_triangle (f a) (f t) (f τ)
    have hm := mul_lt_mul_of_pos_right (show (v t + r) / 2 < r by linarith) hpos
    linarith
  have key := image_le_of_liminf_slope_right_le_deriv_boundary hF
    (B := fun u => ∫ t in a..u, v t) (B' := v) (by simp) hBc
    (fun x _ => (hB x).hasDerivWithinAt) hbound (right_mem_Icc.2 hab)
  simpa using key

/-- For `l g < r` there is `η > 0` with `(l + η)(g + η) < r`. -/
theorem exists_pos_mul_lt {l g r : ℝ} (h : l * g < r) : ∃ η > 0, (l + η) * (g + η) < r := by
  have hc : Continuous fun η : ℝ => (l + η) * (g + η) := by fun_prop
  have h0 : (fun η : ℝ => (l + η) * (g + η)) 0 < (fun _ : ℝ => r) 0 := by simpa using h
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), (l + η) * (g + η) < r :=
    hc.continuousAt.eventually_lt continuousAt_const h0
  have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (l + η) * (g + η) < r ∧ 0 < η :=
    (eventually_nhdsWithin_of_eventually_nhds h1).and self_mem_nhdsWithin
  obtain ⟨η, hη, hpos⟩ := h2.exists
  exact ⟨η, hpos, hη⟩

/-- **Speed of a conformal image of a `C¹` curve.** If `Φ` is locally `(l + ε)`-Lipschitz at
`γ t` for every `ε > 0`, then the upper right metric speed of `Φ ∘ γ` at `t` is at most
`l |γ'(t)|`. -/
theorem speed_of_upper {X : Type*} [PseudoMetricSpace X] {Φ : ℂ → X} {γ : ℝ → ℂ} {γ' : ℂ}
    {t l : ℝ} (hl : 0 ≤ l) (hγ : HasDerivAt γ γ' t)
    (hup : ∀ ε > 0, ∃ δ > 0, ∀ w ∈ ball (γ t) δ, dist (Φ (γ t)) (Φ w) ≤ (l + ε) * ‖γ t - w‖)
    (r : ℝ) (hr : l * ‖γ'‖ < r) :
    ∀ᶠ τ in 𝓝[>] t, dist (Φ (γ t)) (Φ (γ τ)) ≤ r * (τ - t) := by
  obtain ⟨η, hη, hlt⟩ := exists_pos_mul_lt hr
  obtain ⟨δ, hδ, hball⟩ := hup η hη
  have h1 : ∀ᶠ τ in 𝓝[>] t, ‖τ - t‖⁻¹ * ‖γ τ - γ t‖ < ‖γ'‖ + η :=
    hγ.hasDerivWithinAt.limsup_norm_slope_le (by linarith)
  have h2 : ∀ᶠ τ in 𝓝[>] t, γ τ ∈ ball (γ t) δ :=
    eventually_nhdsWithin_of_eventually_nhds
      (hγ.continuousAt.eventually (ball_mem_nhds _ hδ))
  have h3 : ∀ᶠ τ in 𝓝[>] t, t < τ := self_mem_nhdsWithin
  filter_upwards [h1, h2, h3] with τ hτ1 hτ2 hτ3
  have hpos : 0 < τ - t := by linarith
  rw [Real.norm_eq_abs, abs_of_pos hpos, inv_mul_lt_iff₀ hpos] at hτ1
  have hn : ‖γ τ - γ t‖ ≤ (‖γ'‖ + η) * (τ - t) := by nlinarith
  calc dist (Φ (γ t)) (Φ (γ τ)) ≤ (l + η) * ‖γ t - γ τ‖ := hball _ hτ2
    _ = (l + η) * ‖γ τ - γ t‖ := by rw [norm_sub_rev]
    _ ≤ (l + η) * ((‖γ'‖ + η) * (τ - t)) := mul_le_mul_of_nonneg_left hn (by linarith)
    _ = (l + η) * (‖γ'‖ + η) * (τ - t) := by ring
    _ ≤ r * (τ - t) := mul_le_mul_of_nonneg_right hlt.le hpos.le

/-! ### From the conformality hypothesis -/

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The lower half of conformality, in the form used by `ConformalAreaFormula`. -/
theorem coLipschitz_of_conformal {Φ : ℂ → M} {lam : ℂ → ℝ} {U : Set ℂ}
    (hlp : ∀ z ∈ U, 0 < lam z)
    (hconf : ∀ z ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖) :
    ∀ z ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      (1 - ε) * lam z * ‖w₁ - w₂‖ ≤ dist (Φ w₁) (Φ w₂) := by
  intro z hz ε hε
  obtain ⟨δ, hδ, h⟩ := hconf z hz (ε * lam z) (mul_pos hε (hlp z hz))
  refine ⟨δ, hδ, fun w₁ hw₁ w₂ hw₂ => ?_⟩
  have h1 := (abs_le.1 (h w₁ hw₁ w₂ hw₂)).1
  linarith

omit [MeasurableSpace M] [BorelSpace M] in
/-- The upper half of conformality, centred at `z`. -/
theorem upper_of_conformal {Φ : ℂ → M} {lam : ℂ → ℝ} {U : Set ℂ}
    (hconf : ∀ z ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖) {z : ℂ} (hz : z ∈ U) :
    ∀ ε > 0, ∃ δ > 0, ∀ w ∈ ball z δ, dist (Φ z) (Φ w) ≤ (lam z + ε) * ‖z - w‖ := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hconf z hz ε hε
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have h1 := (abs_le.1 (h z (mem_ball_self hδ) w hw)).2
  linarith

theorem measurable_gnomonicFactor {lam : ℂ → ℝ} (hlc : ContinuousOn lam (ball 0 1)) :
    Measurable (gnomonicFactor lam) := by
  have h1 : Continuous fun z => lam (toDisk z) :=
    hlc.comp_continuous continuous_toDisk toDisk_mem_ball
  have h2 : Continuous fun z => lam (toDisk z) * (1 + ‖toDisk z‖ ^ 2) / 2 :=
    (h1.mul (continuous_const.add ((continuous_norm.comp continuous_toDisk).pow 2))).div_const 2
  exact ENNReal.measurable_ofReal.comp h2.measurable

/-! ### The boundary condition gives the line-length hypothesis -/

/-- `dist (ι (φ - π/2)) (ι (φ + π/2)) = π`. -/
theorem dist_ι_antipodal [CompactSpace M] (F : IsometricFilling M) (φ : ℝ) :
    dist (F.ι ((φ - π / 2 : ℝ) : Circle2Pi)) (F.ι ((φ + π / 2 : ℝ) : Circle2Pi)) = π := by
  rw [F.isometry_ι.dist_eq]
  have h := circle2Pi_dist_add_pi ((φ - π / 2 : ℝ) : Circle2Pi)
  rwa [← AddCircle.coe_add, show φ - π / 2 + π = φ + π / 2 by ring] at h

/-- **Antipodal boundary points at distance `π` force every projective line to have
`ρ`-length `≥ π`**, for `ρ = gnomonicFactor λ`. -/
theorem lineLength_ge_pi [CompactSpace M] (F : IsometricFilling M) {Φ : ℂ → M} {lam : ℂ → ℝ}
    (hΦc : ContinuousOn Φ (closedBall 0 1)) (hlc : ContinuousOn lam (ball 0 1))
    (hlp : ∀ w ∈ ball (0 : ℂ) 1, 0 < lam w)
    (hconf : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖)
    (hbdry : ∀ θ : ℝ, Φ (Circle.exp θ) = F.ι (θ : Circle2Pi)) (p φ : ℝ) :
    ENNReal.ofReal π ≤ lineLength (gnomonicFactor lam) p φ := by
  set γ := curve p φ with hγ_def
  set v : ℝ → ℝ := fun τ => lam (γ τ) * (speed p τ * ((1 + ‖γ τ‖ ^ 2) / 2)) with hv_def
  have hγc : Continuous γ := continuous_curve p φ
  have hγb : ∀ τ, γ τ ∈ ball (0 : ℂ) 1 := curve_mem_ball p φ
  have hlamγ : Continuous fun τ => lam (γ τ) := hlc.comp_continuous hγc hγb
  have hv0 : ∀ τ, 0 ≤ v τ := fun τ =>
    mul_nonneg (hlp _ (hγb τ)).le (mul_nonneg (speed_nonneg p τ) (by positivity))
  have hspeedc : Continuous (speed p) := by
    change Continuous fun τ => √(1 + p ^ 2) / (1 + p ^ 2 + τ ^ 2)
    exact continuous_const.div (by fun_prop) fun τ => by positivity
  have hv : Continuous v :=
    hlamγ.mul (hspeedc.mul
      ((continuous_const.add ((continuous_norm.comp hγc).pow 2)).div_const 2))
  have hlen : lineLength (gnomonicFactor lam) p φ = ∫⁻ τ, ENNReal.ofReal (v τ) := by
    rw [lineLength]
    refine lintegral_congr fun τ => ?_
    have hl : 0 ≤ lam (toDisk (linePt p φ τ)) := (hlp _ (toDisk_mem_ball _)).le
    rw [gnomonicFactor, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [hv_def, hγ_def, curve]
    ring
  have hΦγ : Continuous fun τ => Φ (γ τ) :=
    hΦc.comp_continuous hγc fun τ => ball_subset_closedBall (hγb τ)
  have hdist : ∀ T, 0 ≤ T → dist (Φ (γ (-T))) (Φ (γ T)) ≤ ∫ τ in (-T)..T, v τ := by
    intro T hT
    refine dist_le_integral_of_speed (by linarith) hΦγ.continuousOn hv fun t _ r hr => ?_
    exact speed_of_upper (hlp _ (hγb t)).le (hasDerivAt_curve p φ t)
      (upper_of_conformal hconf (hγb t)) r (by rw [norm_curveDeriv]; exact hr)
  have hint : ∀ T, 0 ≤ T →
      ENNReal.ofReal (∫ τ in (-T)..T, v τ) ≤ ∫⁻ τ, ENNReal.ofReal (v τ) := by
    intro T hT
    rw [intervalIntegral.integral_of_le (by linarith),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hv0) hv.aestronglyMeasurable]
    exact ENNReal.ofReal_toReal_le.trans (setLIntegral_le_lintegral _ _)
  have hmem : ∀ θ : ℝ, ((Circle.exp θ : Circle) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun θ =>
    mem_closedBall_zero_iff.2 (by simp)
  have hlimit : ∀ (θ : ℝ) (l : Filter ℝ) (g : ℝ → ℝ),
      Tendsto (fun T => γ (g T)) l (𝓝 (Circle.exp θ : ℂ)) →
      Tendsto (fun T => Φ (γ (g T))) l (𝓝 (F.ι (θ : Circle2Pi))) := by
    intro θ l g h
    rw [← hbdry θ]
    exact (hΦc _ (hmem θ)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun T => ball_subset_closedBall (hγb _)⟩)
  have hA : Tendsto (fun T => Φ (γ (-T))) atTop (𝓝 (F.ι ((φ - π / 2 : ℝ) : Circle2Pi))) := by
    refine hlimit _ atTop (fun T => -T) ?_
    rw [← neg_exp_mul_I_eq]
    exact (tendsto_curve_atBot p φ).comp tendsto_neg_atTop_atBot
  have hB : Tendsto (fun T => Φ (γ T)) atTop (𝓝 (F.ι ((φ + π / 2 : ℝ) : Circle2Pi))) := by
    refine hlimit _ atTop (fun T => T) ?_
    rw [← exp_mul_I_eq]
    exact tendsto_curve_atTop p φ
  have hlim : Tendsto (fun T => dist (Φ (γ (-T))) (Φ (γ T))) atTop (𝓝 π) := by
    rw [← dist_ι_antipodal F φ]
    exact hA.dist hB
  refine le_of_tendsto (ENNReal.tendsto_ofReal hlim) ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [hlen]
  exact (ENNReal.ofReal_le_ofReal (hdist T hT)).trans (hint T hT)

/-! ### The main theorem -/

/-- **Gromov's filling area bound for fillings conformal to the round hemisphere.** If the
filling `M` is parametrized by the closed unit disk through `Φ`, continuous on the closed disk,
injective and conformal with continuous positive factor `λ` on the open disk, and with boundary
values `Φ (e^{iθ}) = F.ι θ`, then `8 ≤ μH[2] univ`, i.e. `Area(M) ≥ 2π`. -/
theorem eight_le_muH_of_conformal_hemisphere [CompactSpace M] (F : IsometricFilling M)
    (Φ : ℂ → M) (lam : ℂ → ℝ)
    (hΦc : ContinuousOn Φ (closedBall 0 1)) (hΦi : InjOn Φ (ball 0 1))
    (hlc : ContinuousOn lam (ball 0 1)) (hlp : ∀ w ∈ ball (0 : ℂ) 1, 0 < lam w)
    (hconf : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖)
    (hbdry : ∀ θ : ℝ, Φ (Circle.exp θ) = F.ι (θ : Circle2Pi)) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  have hpu := conformal_hemisphere_area_ge_two_pi (gnomonicFactor lam)
    (measurable_gnomonicFactor hlc) (lineLength_ge_pi F hΦc hlc hlp hconf hbdry)
  rw [conformalArea_gnomonicFactor lam fun w hw => (hlp w hw).le] at hpu
  have harea := ConformalAreaFormula.area_lower_bound isOpen_ball
    (hΦc.mono ball_subset_closedBall) hΦi hlc hlp (coLipschitz_of_conformal hlp hconf)
  calc (8 : ℝ≥0∞) = ENNReal.ofReal (4 / π) * ENNReal.ofReal (2 * π) :=
        eight_eq_four_div_pi_mul_two_pi
    _ ≤ ENNReal.ofReal (4 / π) * ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (lam w ^ 2) := by
        gcongr
    _ ≤ μH[2] (Φ '' ball 0 1) := harea
    _ ≤ μH[2] (univ : Set M) := measure_mono (subset_univ _)

end ConformalHemisphereFilling
