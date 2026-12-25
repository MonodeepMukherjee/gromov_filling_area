/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovDiskHausdorff

/-!
# Gromov's bound for disks, at any speed along the boundary

`IvanovDiskHausdorff` proves `8 ≤ μH[2](M)` for a metric space `M` with a chart `Φ` by the closed
unit disk in which the metric is continuous, if the chart runs along the boundary circle of `M` by
arc length. Here this condition is removed: it is enough that `Φ` maps the unit circle bijectively
onto the boundary circle.

Let `ι` be the boundary circle of `M`, an isometric image of the circle of length `2π`, and let
`τ(s)` be the angle of the point `ι(s)` in the chart, so `Φ(e^{iτ(s)}) = ι(s)`.

* `exists_angle`, `injective_angle`, `angle_add_two_pi`: `τ` can be chosen continuous, because
  `ℝ → Circle` is a covering. It is injective, so monotone, and `τ(s + 2π) = τ(s) + 2π` if it
  increases.
* `hasDerivAt_angle`: the derivative of `τ` is the inverse of the speed of the chart along the
  boundary.
* `twist k w = w e^{i k(w)}`: if `k` is `C¹` and its derivative along circles, `dk(w)(iw)`, is
  greater than `-1`, then this is an injective map that preserves the norm, with invertible
  derivative. `isDiskChart_comp`: a disk chart composed with such a map is a disk chart.
* `spread m`: a `2π`-periodic function `m` of the angle, extended to the plane. For
  `m(s) = τ(s) - s` and `k = spread m` the twist maps `e^{is}` to `e^{iτ(s)}`, so the new chart
  runs along the boundary by arc length.
* `eight_le_muH_of_isometricFilling`: **an isometric filling of the circle by a disk with a
  continuous metric has `8 ≤ μH[2]`.** `eight_le_muH_of_diskSpace`: the same for the closed unit
  disk with the distance of a continuous metric.
-/

open Set Filter Topology Complex Real MeasureTheory Metric Asymptotics IvanovDiskHausdorff
  IvanovDiskDistance
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace IvanovDiskBoundary

/-! ### Twists of the disk -/

section Twist

variable {k : ℂ → ℝ}

/-- The twist of the plane that turns `w` by the angle `k w`. -/
def twist (k : ℂ → ℝ) (w : ℂ) : ℂ := w * exp (k w * I)

theorem norm_twist (k : ℂ → ℝ) (w : ℂ) : ‖twist k w‖ = ‖w‖ := by
  rw [twist, norm_mul, norm_exp_ofReal_mul_I, mul_one]

theorem contDiff_twist (hk : ContDiff ℝ 1 k) : ContDiff ℝ 1 (twist k) :=
  contDiff_id.mul ((ofRealCLM.contDiff.comp hk).mul contDiff_const).cexp

theorem fderiv_twist (hk : ContDiff ℝ 1 k) (w u : ℂ) :
    fderiv ℝ (twist k) w u = exp (k w * I) * (u + (fderiv ℝ k w u : ℂ) * (I * w)) := by
  have h1 : HasFDerivAt (fun w => (k w : ℂ)) (ofRealCLM.comp (fderiv ℝ k w)) w :=
    ofRealCLM.hasFDerivAt.comp w (hk.differentiable one_ne_zero w).hasFDerivAt
  have h2 := (hasFDerivAt_id w).mul (h1.mul_const I).cexp
  have h3 : HasFDerivAt (twist k) _ w := h2
  rw [h3.fderiv]
  simp
  ring

/-- If `-1 < dk(w)(iw)`, that is, if the angle of the twist grows along circles, then the
derivative of the twist is injective. -/
theorem injective_fderiv_twist (hk : ContDiff ℝ 1 k) (hpos : ∀ w, -1 < fderiv ℝ k w (I * w))
    (w : ℂ) : Function.Injective (fderiv ℝ (twist k) w) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  rw [fderiv_twist hk, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)] at hu
  set c := fderiv ℝ k w u with hc
  have h1 : u = (-c) • (I * w) := by
    rw [real_smul, ofReal_neg]
    linear_combination hu
  have h2 : c = -c * fderiv ℝ k w (I * w) := by
    conv_lhs => rw [hc, h1, map_smul, smul_eq_mul]
  have h3 : c * (1 + fderiv ℝ k w (I * w)) = 0 := by linear_combination h2
  have h4 : c = 0 := (mul_eq_zero.1 h3).resolve_right (by linarith [hpos w])
  rw [h1, h4, neg_zero, zero_smul]

/-- If the angle of the twist grows along circles, then the twist is injective. -/
theorem injective_twist (hk : ContDiff ℝ 1 k) (hpos : ∀ w, -1 < fderiv ℝ k w (I * w)) :
    Function.Injective (twist k) := by
  intro w₁ w₂ h
  have hn : ‖w₁‖ = ‖w₂‖ := by rw [← norm_twist k w₁, h, norm_twist]
  rcases eq_or_ne w₁ 0 with rfl | h0
  · rw [norm_zero] at hn
    exact (norm_eq_zero.1 hn.symm).symm
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, w₂ = w₁ * exp (t * I) := by
    refine ⟨arg (w₂ / w₁), ?_⟩
    have h1 := norm_mul_exp_arg_mul_I (w₂ / w₁)
    rw [norm_div, ← hn, div_self (norm_ne_zero_iff.2 h0), ofReal_one, one_mul] at h1
    rw [h1, mul_div_cancel₀ _ h0]
  have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ => w₁ * exp (t * I)) (I * (w₁ * exp (t * I))) t :=
    fun t => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I t := by
        simpa using (hasDerivAt_id' t).ofReal_comp.mul_const I
      exact (h1.cexp.const_mul w₁).congr_deriv (by ring)
  have hmono : StrictMono fun t : ℝ => t + k (w₁ * exp (t * I)) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t + k (w₁ * exp (t * I)))
        (1 + fderiv ℝ k (w₁ * exp (t * I)) (I * (w₁ * exp (t * I)))) t := fun t =>
      (hasDerivAt_id' t).add
        ((hk.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hE t))
    refine strictMono_of_deriv_pos fun t => ?_
    rw [(hd t).deriv]
    linarith [hpos (w₁ * exp (t * I))]
  have h1 : exp (((t + k (w₁ * exp (t * I)) : ℝ) : ℂ) * I) = exp ((k w₁ : ℂ) * I) := by
    refine mul_left_cancel₀ h0 ?_
    rw [twist, twist] at h
    rw [h, ofReal_add, add_mul, Complex.exp_add, mul_assoc]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
  have h2 : t + k (w₁ * exp (t * I)) = k w₁ + n * (2 * π) := by
    have h3 : (((t + k (w₁ * exp (t * I)) : ℝ) : ℂ) - ((k w₁ + n * (2 * π) : ℝ) : ℂ)) * I = 0 := by
      push_cast at hn ⊢
      linear_combination hn
    have h4 := (mul_eq_zero.1 h3).resolve_right I_ne_zero
    exact_mod_cast sub_eq_zero.1 h4
  have h5 : exp (((n * (2 * π) : ℝ) : ℂ) * I) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨n, by push_cast; ring⟩
  have h6 : t = n * (2 * π) := hmono.injective (by rw [h2, h5, mul_one, add_comm])
  rw [h6, h5, mul_one]

/-- An injective linear map of the plane is invertible. -/
theorem exists_equiv {L : ℂ →L[ℝ] ℂ} (h : Function.Injective L) :
    ∃ E : ℂ ≃L[ℝ] ℂ, (E : ℂ →L[ℝ] ℂ) = L :=
  ⟨(LinearEquiv.ofInjectiveEndo (L : ℂ →ₗ[ℝ] ℂ) h).toContinuousLinearEquiv, by ext; rfl⟩

end Twist

section Change

variable {M : Type*} [MetricSpace M] {A : ℂ → (ℂ ≃L[ℝ] ℂ)} {Φ : ℂ → M}

/-- **Change of chart.** Let `H` be an injective `C¹` map of the plane that preserves the norm and
has the invertible derivative `D`. A disk chart composed with `H` is a disk chart. -/
theorem isDiskChart_comp (h : IsDiskChart A Φ) {H : ℂ → ℂ} {D : ℂ → (ℂ ≃L[ℝ] ℂ)}
    (hH : ContDiff ℝ 1 H) (hD : ∀ w, (D w : ℂ →L[ℝ] ℂ) = fderiv ℝ H w) (hn : ∀ w, ‖H w‖ = ‖w‖)
    (hinj : Function.Injective H) : IsDiskChart (fun w => (D w).trans (A (H w))) (Φ ∘ H) where
  continuousOn := by
    have h1 : ContinuousOn (fun w => (A (H w) : ℂ →L[ℝ] ℂ)) (closedBall 0 1) :=
      h.continuousOn.comp hH.continuous.continuousOn fun w hw => by
        rwa [mem_closedBall_zero_iff, hn, ← mem_closedBall_zero_iff]
    refine (h1.clm_comp (hH.continuous_fderiv one_ne_zero).continuousOn).congr fun w _ => ?_
    change _ = (A (H w) : ℂ →L[ℝ] ℂ).comp (fderiv ℝ H w)
    rw [← hD]
    rfl
  injOn := h.injOn.comp hinj.injOn fun w hw => by
    rwa [mem_ball_zero_iff, hn, ← mem_ball_zero_iff]
  metric z hz ε hε := by
    set N := ‖fderiv ℝ H z‖ with hN
    set L := ‖(A (H z) : ℂ →L[ℝ] ℂ)‖ with hL
    have hN0 : 0 ≤ N := norm_nonneg _
    have hL0 : 0 ≤ L := norm_nonneg _
    have hD1 : ∀ w ∈ closedBall (0 : ℂ) 1, H w ∈ closedBall (0 : ℂ) 1 := fun w hw => by
      rwa [mem_closedBall_zero_iff, hn, ← mem_closedBall_zero_iff]
    obtain ⟨δ₁, hδ₁, h1⟩ := h.metric (H z) (hD1 z hz) (ε / (2 * (N + 1))) (by positivity)
    set ε₂ := min 1 (ε / (2 * (L + 1))) with hε₂
    have h0 : 0 < ε₂ := lt_min one_pos (by positivity)
    have h2 := (hH.hasStrictFDerivAt one_ne_zero (x := z)).isLittleO.def h0
    rw [nhds_prod_eq, eventually_prod_self_iff'] at h2
    obtain ⟨t, ht, h2⟩ := h2
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1
      (inter_mem ht (hH.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ₁)))
    refine ⟨δ, hδ, fun w₁ hw₁ w₂ hw₂ => ?_⟩
    have a := h1 (H w₁) ⟨hD1 _ hw₁.1, (h3 hw₁.2).2⟩ (H w₂) ⟨hD1 _ hw₂.1, (h3 hw₂.2).2⟩
    have b : ‖H w₁ - H w₂ - fderiv ℝ H z (w₁ - w₂)‖ ≤ ε₂ * ‖w₁ - w₂‖ :=
      h2 w₁ (h3 hw₁.2).1 w₂ (h3 hw₂.2).1
    have c : ‖H w₁ - H w₂‖ ≤ (N + 1) * ‖w₁ - w₂‖ := by
      have c1 := (fderiv ℝ H z).le_opNorm (w₁ - w₂)
      have c2 : ε₂ * ‖w₁ - w₂‖ ≤ 1 * ‖w₁ - w₂‖ := by gcongr; exact min_le_left _ _
      have c3 := norm_le_norm_add_norm_sub' (H w₁ - H w₂) (fderiv ℝ H z (w₁ - w₂))
      linarith
    have d : |‖A (H z) (H w₁ - H w₂)‖ - ‖A (H z) (fderiv ℝ H z (w₁ - w₂))‖| ≤
        L * (ε₂ * ‖w₁ - w₂‖) := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← map_sub]
      exact ((A (H z) : ℂ →L[ℝ] ℂ).le_opNorm _).trans (by gcongr)
    have e1 : ε / (2 * (N + 1)) * ‖H w₁ - H w₂‖ ≤ ε / 2 * ‖w₁ - w₂‖ := by
      calc ε / (2 * (N + 1)) * ‖H w₁ - H w₂‖
          ≤ ε / (2 * (N + 1)) * ((N + 1) * ‖w₁ - w₂‖) := by gcongr
        _ = ε / 2 * ‖w₁ - w₂‖ := by field_simp
    have e2 : L * (ε₂ * ‖w₁ - w₂‖) ≤ ε / 2 * ‖w₁ - w₂‖ := by
      calc L * (ε₂ * ‖w₁ - w₂‖) ≤ (L + 1) * (ε / (2 * (L + 1)) * ‖w₁ - w₂‖) := by
            gcongr
            · linarith
            · exact min_le_right _ _
        _ = ε / 2 * ‖w₁ - w₂‖ := by field_simp
    have hDz : ((D z).trans (A (H z))) (w₁ - w₂) = A (H z) (fderiv ℝ H z (w₁ - w₂)) := by
      rw [← hD]
      rfl
    simp only [Function.comp_apply, hDz]
    have f := abs_sub_le (dist (Φ (H w₁)) (Φ (H w₂))) ‖A (H z) (H w₁ - H w₂)‖
      ‖A (H z) (fderiv ℝ H z (w₁ - w₂))‖
    linarith

end Change

/-! ### From the circle to the disk -/

section Spread

variable {m : ℝ → ℝ}

/-- A function `m` of the angle, extended to the plane. It is cut off near the centre, where the
angle is not defined. -/
def spread (m : ℝ → ℝ) (w : ℂ) : ℝ := Real.smoothTransition (2 * ‖w‖ ^ 2 - 1) * m (arg w)

theorem periodic_congr (hp : Function.Periodic m (2 * π)) {a b : ℝ}
    (h : (a : Real.Angle) = b) : m a = m b := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [show a = b + n * (2 * π) by linear_combination hn]
  exact hp.int_mul n b

theorem contDiffAt_arg {w : ℂ} (hw : w ∈ slitPlane) : ContDiffAt ℝ 1 arg w := by
  have h : ContDiffAt ℝ 1 (fun v => (Complex.log v).im) w :=
    imCLM.contDiff.contDiffAt.comp w ((contDiffAt_log hw).restrict_scalars ℝ)
  simpa only [log_im] using h

theorem contDiffAt_comp_arg (hm : ContDiff ℝ 1 m) (hp : Function.Periodic m (2 * π)) {w : ℂ}
    (hw : w ≠ 0) : ContDiffAt ℝ 1 (fun w => m (arg w)) w := by
  rcases mem_slitPlane_or_neg_mem_slitPlane hw with h | h
  · exact hm.contDiffAt.comp w (contDiffAt_arg h)
  · have h1 : ContDiffAt ℝ 1 (fun v => m (arg (-v) + π)) w := by
      have h2 : ContDiffAt ℝ 1 (fun v : ℂ => arg (-v)) w :=
        ContDiffAt.comp w (contDiffAt_arg h) contDiff_neg.contDiffAt
      exact hm.contDiffAt.comp w (h2.add contDiffAt_const)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with v hv
    refine periodic_congr hp ?_
    have h3 := arg_neg_coe_angle (neg_ne_zero.2 hv)
    rw [neg_neg] at h3
    rw [h3, Real.Angle.coe_add]

theorem contDiff_spread (hm : ContDiff ℝ 1 m) (hp : Function.Periodic m (2 * π)) :
    ContDiff ℝ 1 (spread m) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h : ∀ᶠ v : ℂ in 𝓝 0, 2 * ‖v‖ ^ 2 - 1 < 0 := by
      have hc : Continuous fun v : ℂ => 2 * ‖v‖ ^ 2 - 1 := by fun_prop
      exact hc.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [h] with v hv
    rw [spread, Real.smoothTransition.zero_of_nonpos hv.le, zero_mul]
  · have h1 : ContDiff ℝ 1 fun v : ℂ => 2 * ‖v‖ ^ 2 - 1 :=
      (contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const
    exact (Real.smoothTransition.contDiff.comp h1).contDiffAt.mul (contDiffAt_comp_arg hm hp hw)

theorem spread_exp (hp : Function.Periodic m (2 * π)) (s : ℝ) : spread m (exp (s * I)) = m s := by
  have h1 : ((arg (exp (s * I)) : ℝ) : Real.Angle) = s := by
    rw [arg_exp_mul_I]
    exact Real.Angle.coe_toIocMod _ _
  rw [spread, norm_exp_ofReal_mul_I, periodic_congr hp h1,
    Real.smoothTransition.one_of_one_le (by norm_num), one_mul]

/-- The cut-off has values in `[0, 1]`, so the derivative along circles is still greater than
`-1`. -/
theorem neg_one_lt_fderiv_spread (hm : ContDiff ℝ 1 m) (hp : Function.Periodic m (2 * π))
    (hm1 : ∀ s, -1 < deriv m s) (w : ℂ) : -1 < fderiv ℝ (spread m) w (I * w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [mul_zero, map_zero]
    norm_num
  have h1 : HasDerivAt (fun t : ℝ => w * exp (t * I)) (I * w) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const I
    exact (h2.cexp.const_mul w).congr_deriv (by simp; ring)
  have h3 : HasDerivAt (fun t : ℝ => spread m (w * exp (t * I)))
      (fderiv ℝ (spread m) w (I * w)) 0 := by
    have h4 : HasFDerivAt (spread m) (fderiv ℝ (spread m) w) (w * exp ((0 : ℝ) * I)) := by
      rw [ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      exact ((contDiff_spread hm hp).differentiable one_ne_zero w).hasFDerivAt
    exact h4.comp_hasDerivAt 0 h1
  set c := Real.smoothTransition (2 * ‖w‖ ^ 2 - 1) with hc
  have h5 : (fun t : ℝ => spread m (w * exp (t * I))) = fun t => c * m (arg w + t) := by
    funext t
    have h6 : ((arg (w * exp (t * I)) : ℝ) : Real.Angle) = ((arg w + t : ℝ) : Real.Angle) := by
      rw [arg_mul_coe_angle hw (exp_ne_zero _), Real.Angle.coe_add, arg_exp_mul_I,
        Real.Angle.coe_toIocMod]
    rw [spread, norm_mul, norm_exp_ofReal_mul_I, mul_one, periodic_congr hp h6]
  have h7 : HasDerivAt (fun t => c * m (arg w + t)) (c * deriv m (arg w)) 0 := by
    have h8 : HasDerivAt m (deriv m (arg w)) (arg w + 0) := by
      rw [add_zero]
      exact (hm.differentiable one_ne_zero _).hasDerivAt
    exact (h8.comp_const_add (arg w) 0).const_mul c
  rw [h5] at h3
  rw [h3.unique h7]
  have h9 : 0 ≤ c := Real.smoothTransition.nonneg _
  have h10 : c ≤ 1 := Real.smoothTransition.le_one _
  have h11 : 0 ≤ c * (1 + deriv m (arg w)) := mul_nonneg h9 (by linarith [hm1 (arg w)])
  rcases h10.lt_or_eq with h | h
  · linarith
  · rw [h, one_mul]
    exact hm1 _

end Spread

/-! ### The angle of a boundary point -/

section Angle

variable {M : Type*} [MetricSpace M] {A : ℂ → (ℂ ≃L[ℝ] ℂ)} {Φ : ℂ → M} {ι : Circle2Pi → M}
  {τ : ℝ → ℝ}

/-- The angle of the boundary point `ι s` in the chart is a continuous function of `s`. -/
theorem exists_angle (hι : Isometry ι) (hΦ : ContinuousOn Φ (sphere 0 1))
    (hb : BijOn Φ (sphere 0 1) (range ι)) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ ∀ s : ℝ, Φ (Circle.exp (τ s)) = ι (s : Circle2Pi) := by
  have hmem : ∀ p : Circle, (p : ℂ) ∈ sphere (0 : ℂ) 1 := fun p =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe p)
  have hc : Continuous fun p : Circle => Φ p := hΦ.comp_continuous continuous_subtype_val hmem
  have hemb := hc.isClosedEmbedding fun p q h => Circle.ext (hb.injOn (hmem p) (hmem q) h)
  have hex : ∀ s : ℝ, ∃ p : Circle, Φ p = ι (s : Circle2Pi) := fun s => by
    obtain ⟨p, hp, h⟩ := hb.surjOn (mem_range_self (s : Circle2Pi))
    exact ⟨⟨p, hp⟩, h⟩
  choose g hg using hex
  have hιc : Continuous fun s : ℝ => ι (s : Circle2Pi) :=
    hι.continuous.comp (AddCircle.continuous_mk' _)
  have hgc : Continuous g := hemb.isEmbedding.continuous_iff.2 (by
    simpa only [Function.comp_def, hg] using hιc)
  have h0 : Circle.exp (arg (g 0)) = g 0 := Circle.exp_arg _
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨g, hgc⟩ 0 _ h0
  exact ⟨F, F.continuous, fun s => by
    rw [show Circle.exp (F s) = g s from congrFun hF s, hg]⟩

variable (hι : Isometry ι) (hτ : ∀ s : ℝ, Φ (Circle.exp (τ s)) = ι (s : Circle2Pi))

include hι hτ

/-- Two parameters with the same boundary point differ by a multiple of `2π`. -/
theorem exists_int_of_angle {s t : ℝ} (h : Circle.exp (τ s) = Circle.exp (τ t)) :
    ∃ n : ℤ, s - t = n * (2 * π) := by
  have h1 : (s : Circle2Pi) = t := hι.injective (by rw [← hτ, ← hτ, h])
  have h2 : ((s - t : ℝ) : Circle2Pi) = 0 := by rw [AddCircle.coe_sub, h1, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h2
  exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩

/-- The angle is injective: on short intervals because `ι` is, and then it has no local extrema. -/
theorem injective_angle (hτc : Continuous τ) : Function.Injective τ := by
  intro a b hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨c, -, hext⟩ := exists_isLocalExtr_Ioo hlt hτc.continuousOn hab
  have hinj : InjOn τ (Icc (c - 1) (c + 1)) := fun s hs t ht hst => by
    obtain ⟨n, hn⟩ := exists_int_of_angle hι hτ (s := s) (t := t) (by rw [hst])
    have h1 : |(n : ℝ)| < 1 := by
      have h2 : |s - t| ≤ 2 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      rw [hn, abs_mul, abs_of_pos Real.two_pi_pos] at h2
      nlinarith [Real.two_le_pi, abs_nonneg (n : ℝ)]
    have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [h3, Int.cast_zero, zero_mul] at hn
    linarith
  obtain ⟨η, hη, h⟩ : ∃ η > 0, (∀ x, |x - c| < η → τ x ≤ τ c) ∨ ∀ x, |x - c| < η → τ c ≤ τ x := by
    rcases hext with h | h <;> obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 h
    · exact ⟨η, hη, Or.inr fun x hx => h hx⟩
    · exact ⟨η, hη, Or.inl fun x hx => h hx⟩
  set ρ := min (η / 2) 1 with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρη : ρ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hl : |c - ρ - c| < η := by rwa [sub_sub_cancel_left, abs_neg, abs_of_pos hρ0]
  have hr : |c + ρ - c| < η := by rwa [add_sub_cancel_left, abs_of_pos hρ0]
  have ml : c - ρ ∈ Icc (c - 1) (c + 1) := ⟨by linarith, by linarith⟩
  have mr : c + ρ ∈ Icc (c - 1) (c + 1) := ⟨by linarith, by linarith⟩
  have mc : c ∈ Icc (c - 1) (c + 1) := ⟨by linarith, by linarith⟩
  rcases hτc.continuousOn.strictMonoOn_of_injOn_Icc' (by linarith) hinj with hm | hm <;>
  · have h1 := hm ml mc (by linarith)
    have h2 := hm mc mr (by linarith)
    rcases h with h | h
    · linarith [h _ hl, h _ hr]
    · linarith [h _ hl, h _ hr]

/-- After one round the angle has grown by `2π`. -/
theorem angle_add_two_pi (hτc : Continuous τ) (hmono : StrictMono τ) (hinj : InjOn Φ (sphere 0 1))
    (s : ℝ) : τ (s + 2 * π) = τ s + 2 * π := by
  have hmem : ∀ p : Circle, (p : ℂ) ∈ sphere (0 : ℂ) 1 := fun p =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe p)
  have h1 : Circle.exp (τ (s + 2 * π)) = Circle.exp (τ s) :=
    Circle.ext (hinj (hmem _) (hmem _) (by rw [hτ, hτ, AddCircle.coe_add_period]))
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
  have h2 : τ s < τ (s + 2 * π) := hmono (by linarith [Real.two_pi_pos])
  have h3 : (1 : ℝ) ≤ n := by
    have h4 : (0 : ℝ) < n := by
      rw [hn] at h2
      exact pos_of_mul_pos_left (by linarith) Real.two_pi_pos.le
    exact_mod_cast h4
  have h5 : τ s + 2 * π ≤ τ (s + 2 * π) := by
    rw [hn]
    nlinarith [Real.two_pi_pos]
  obtain ⟨t, ht, h6⟩ := intermediate_value_Icc (by linarith [Real.two_pi_pos] : s ≤ s + 2 * π)
    hτc.continuousOn ⟨by linarith [Real.two_pi_pos], h5⟩
  obtain ⟨j, hj⟩ := exists_int_of_angle hι hτ (s := t) (t := s)
    (Circle.exp_eq_exp.2 ⟨1, by rw [h6, Int.cast_one, one_mul]⟩)
  have h7 : s < t := hmono.lt_iff_lt.1 (by rw [h6]; linarith [Real.two_pi_pos])
  have h8 : (1 : ℝ) ≤ j := by
    have h9 : (0 : ℝ) < j := pos_of_mul_pos_left (by linarith) Real.two_pi_pos.le
    exact_mod_cast h9
  have h10 : t = s + 2 * π := le_antisymm ht.2 (by nlinarith [Real.two_pi_pos])
  rw [← h10, h6]

/-- **The angle is differentiable**: its derivative is the inverse of the speed of the chart along
the boundary. -/
theorem hasDerivAt_angle (h : IsDiskChart A Φ) (hτc : Continuous τ) (hmono : StrictMono τ)
    (s : ℝ) : HasDerivAt τ ‖A (exp (τ s * I)) (exp (τ s * I) * I)‖⁻¹ s := by
  set z := exp (τ s * I) with hz
  set σ := ‖A z (z * I)‖ with hσ
  have hz1 : ∀ x : ℝ, exp (x * I) ∈ closedBall (0 : ℂ) 1 := fun x =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I x).le
  have hσ0 : 0 < σ := by
    refine norm_pos_iff.2 fun h0 => ?_
    exact mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero ((A z).map_eq_zero_iff.1 h0)
  have hE : HasDerivAt (fun x : ℝ => exp (x * I)) (z * I) (τ s) := by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * I) I (τ s) := by
      simpa using (hasDerivAt_id' (τ s)).ofReal_comp.mul_const I
    exact h1.cexp
  have hτs : Tendsto τ (𝓝 s) (𝓝 (τ s)) := hτc.continuousAt
  have hEc : Tendsto (fun t => exp (τ t * I)) (𝓝 s) (𝓝 z) := hE.continuousAt.tendsto.comp hτs
  have h1 : (fun t : ℝ => dist (ι (t : Circle2Pi)) (ι (s : Circle2Pi)) - ‖A z (exp (τ t * I) - z)‖)
      =o[𝓝 s] fun t => exp (τ t * I) - z := by
    refine isLittleO_iff.2 fun c hc => ?_
    obtain ⟨δ, hδ, hd⟩ := h.metric z (hz1 _) c hc
    filter_upwards [hEc.eventually (ball_mem_nhds z hδ)] with t ht
    have h2 := hd _ ⟨hz1 _, ht⟩ z ⟨hz1 _, mem_ball_self hδ⟩
    rwa [← Circle.coe_exp, hz, ← Circle.coe_exp, hτ, hτ] at h2
  have h2 : (fun t => exp (τ t * I) - z - (τ t - τ s) • (z * I)) =o[𝓝 s] fun t => τ t - τ s :=
    hE.isLittleO.comp_tendsto hτs
  have h3 : (fun t => exp (τ t * I) - z) =O[𝓝 s] fun t => τ t - τ s :=
    hE.isBigO_sub.comp_tendsto hτs
  have h4 : (fun t => ‖A z (exp (τ t * I) - z)‖ - σ * |τ t - τ s|) =o[𝓝 s] fun t => τ t - τ s := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound ‖(A z : ℂ →L[ℝ] ℂ)‖
      (Eventually.of_forall fun t => ?_)) h2
    have h5 : σ * |τ t - τ s| = ‖A z ((τ t - τ s) • (z * I))‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    rw [h5, Real.norm_eq_abs]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact (A z : ℂ →L[ℝ] ℂ).le_opNorm _
  have h5 : (fun t : ℝ => dist (ι (t : Circle2Pi)) (ι (s : Circle2Pi)) - σ * |τ t - τ s|)
      =o[𝓝 s] fun t => τ t - τ s :=
    ((h1.trans_isBigO h3).add h4).congr_left fun t => by ring
  have h6 : (fun t => (t - s) - σ * (τ t - τ s)) =o[𝓝 s] fun t => τ t - τ s := by
    refine (IsBigO.of_bound 1 ?_).trans_isLittleO h5
    filter_upwards [ball_mem_nhds s Real.pi_pos] with t ht
    have hd : dist (ι (t : Circle2Pi)) (ι (s : Circle2Pi)) = |t - s| := by
      rw [hι.dist_eq, dist_eq_norm, ← AddCircle.coe_sub,
        AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne', abs_of_pos Real.two_pi_pos]
      rw [mem_ball, Real.dist_eq] at ht
      linarith
    rw [one_mul, hd]
    rcases le_total s t with hst | hst
    · rw [abs_of_nonneg (sub_nonneg.2 hst), abs_of_nonneg (sub_nonneg.2 (hmono.monotone hst))]
    · rw [abs_of_nonpos (sub_nonpos.2 hst), abs_of_nonpos (sub_nonpos.2 (hmono.monotone hst)),
        ← norm_neg]
      exact (congrArg norm (by ring)).le
  have h7 : (fun t => t - s) ~[𝓝 s] fun t => σ * (τ t - τ s) := h6.const_mul_right hσ0.ne'
  refine hasDerivAt_iff_isLittleO.2 ((h7.symm.isLittleO.const_mul_left σ⁻¹).congr_left fun t => ?_)
  simp only [Pi.sub_apply, smul_eq_mul]
  field_simp

end Angle

/-! ### The bound -/

section Bound

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {A : ℂ → (ℂ ≃L[ℝ] ℂ)}
  {Φ : ℂ → M} {ι : Circle2Pi → M}

/-- The bound for a chart whose boundary angle `τ` increases: a twist of the disk turns the chart
into one that runs along the boundary by arc length. -/
theorem eight_le_muH_of_angle (hι : Isometry ι) (h : IsDiskChart A Φ)
    (hinj : InjOn Φ (sphere 0 1)) {τ : ℝ → ℝ} (hτc : Continuous τ) (hmono : StrictMono τ)
    (hτ : ∀ s : ℝ, Φ (Circle.exp (τ s)) = ι (s : Circle2Pi)) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  set σ : ℝ → ℝ := fun x => ‖A (exp (x * I)) (exp (x * I) * I)‖ with hσ
  have hσ0 : ∀ x, 0 < σ x := fun x => norm_pos_iff.2 fun h0 =>
    mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero ((A _).map_eq_zero_iff.1 h0)
  have hσc : Continuous σ := by
    have hE : Continuous fun x : ℝ => exp (x * I) := by fun_prop
    have h1 : Continuous fun x : ℝ => (A (exp (x * I)) : ℂ →L[ℝ] ℂ) :=
      h.continuousOn.comp_continuous hE fun x =>
        mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I x).le
    exact (h1.clm_apply (hE.mul continuous_const)).norm
  set m : ℝ → ℝ := fun s => τ s - s with hm
  have hm' : ∀ s, HasDerivAt m ((σ (τ s))⁻¹ - 1) s := fun s =>
    (hasDerivAt_angle hι hτ h hτc hmono s).sub (hasDerivAt_id' s)
  have hmd : deriv m = fun s => (σ (τ s))⁻¹ - 1 := funext fun s => (hm' s).deriv
  have hmC : ContDiff ℝ 1 m := contDiff_one_iff_deriv.2 ⟨fun s => (hm' s).differentiableAt, by
    rw [hmd]
    exact ((hσc.comp hτc).inv₀ fun s => (hσ0 _).ne').sub continuous_const⟩
  have hmp : Function.Periodic m (2 * π) := fun s => by
    simp only [hm]
    rw [angle_add_two_pi hι hτ hτc hmono hinj]
    ring
  have hm1 : ∀ s, -1 < deriv m s := fun s => by
    have h1 := inv_pos.2 (hσ0 (τ s))
    simp only [hmd]
    linarith
  have hk := contDiff_spread hmC hmp
  have hpos := neg_one_lt_fderiv_spread hmC hmp hm1
  choose D hD using fun w => exists_equiv (injective_fderiv_twist hk hpos w)
  refine (isDiskChart_comp h (contDiff_twist hk) hD (norm_twist _)
    (injective_twist hk hpos)).eight_le_muH_of_arclength hι fun θ => ?_
  rw [Function.comp_apply, twist, Circle.coe_exp, spread_exp hmp, ← Complex.exp_add, ← hτ,
    Circle.coe_exp]
  congr 2
  simp only [hm]
  push_cast
  ring

/-- **`8 ≤ μH[2](M)` for a metric space with a disk chart and an isometric boundary circle.** Let
`ι` be an isometric circle of length `2π` in `M`, and let the chart map the unit circle bijectively
onto it. -/
theorem eight_le_muH_of_isometry (hι : Isometry ι) (h : IsDiskChart A Φ)
    (hb : BijOn Φ (sphere 0 1) (range ι)) : (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  obtain ⟨τ, hτc, hτ⟩ := exists_angle hι (hK.continuousOn.mono sphere_subset_closedBall) hb
  rcases hτc.strictMono_of_inj (injective_angle hι hτ hτc) with hmono | hanti
  · exact eight_le_muH_of_angle hι h hb.injOn hτc hmono hτ
  · have hι' : Isometry fun θ : Circle2Pi => ι (-θ) :=
      Isometry.of_dist_eq fun a b => by rw [hι.dist_eq, dist_neg_neg]
    refine eight_le_muH_of_angle (τ := fun s => τ (-s)) hι' h hb.injOn
      (hτc.comp continuous_neg) (fun s t hst => hanti (neg_lt_neg hst)) fun s => ?_
    rw [hτ, AddCircle.coe_neg]

/-- **Gromov's bound for disks: `8 ≤ μH[2](M)`.** Let `M` be an isometric filling of the circle of
length `2π`. Suppose that `M` has a chart `Φ` by the closed unit disk in which the distance is, to
first order, a continuous metric `‖A(z) ·‖`, and that `Φ` maps the unit circle bijectively onto the
boundary circle of `M`. Then `8 ≤ μH[2](M)`, that is, `M` has area at least `2π`.

The metric need not be conformal to the round one, and it need not be smooth. -/
theorem eight_le_muH_of_isometricFilling [CompactSpace M] (F : IsometricFilling M)
    (h : IsDiskChart A Φ) (hb : BijOn Φ (sphere 0 1) (range F.ι)) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  eight_le_muH_of_isometry F.isometry_ι h hb

end Bound

/-- **Gromov's bound for the closed unit disk with any continuous metric.** `DiskSpace A hA` is the
closed unit disk, and the distance of two points is the infimum of the lengths of the curves
between them, for the continuous metric `‖A(w) ·‖`. If the boundary circle with this distance is
isometric to the circle of length `2π`, then the disk has `8 ≤ μH[2]`, that is, area at least
`2π`. -/
theorem eight_le_muH_of_diskSpace {A : ℂ → (ℂ ≃L[ℝ] ℂ)}
    {hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)}
    {ι : Circle2Pi → DiskSpace A hA} (hι : Isometry ι) (hr : range ι = {x | ‖x.val‖ = 1}) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set (DiskSpace A hA)) := by
  refine eight_le_muH_of_isometry hι DiskSpace.isDiskChart_chart ⟨fun p hp => ?_,
    fun p hp q hq hpq => ?_, fun x hx => ?_⟩
  · have hp1 := mem_sphere_zero_iff_norm.1 hp
    rw [hr, DiskSpace.chart_of_norm_le hp1.le]
    exact hp1
  · rw [DiskSpace.chart_of_norm_le (mem_sphere_zero_iff_norm.1 hp).le,
      DiskSpace.chart_of_norm_le (mem_sphere_zero_iff_norm.1 hq).le] at hpq
    exact congrArg DiskSpace.val hpq
  · rw [hr] at hx
    exact ⟨x.val, mem_sphere_zero_iff_norm.2 hx, DiskSpace.chart_of_norm_le x.norm_le⟩

end IvanovDiskBoundary
