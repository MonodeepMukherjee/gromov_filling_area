/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.HemisphereLocalStability
public import GromovFillingArea.HemisphereWitness

/-!
# Rigidity: equality in the filling bound forces an isometry with the round hemisphere

`HemisphereLocalStability.smax_eq_round_of_muH_le_eight` shows that dilatation `1`, antipodal
boundary distances `≥ π` and `μH[2] ≤ 8` force the disk metric to be the round one,
`smax w = 2 / (1 + |w|²)`. This module upgrades that to a statement about distances in `M`:

* Along every projective line `ℓ(p, φ)` (a great circle in the stereographic disk chart) the
  upper bound `dist ≤ round length` holds, and the antipodal boundary condition forces equality
  on every sub-arc (`dist_curve_eq`).
* Any two points of the open disk lie on one such line (`exists_line_through`), so for
  `a, b` in the closed disk `dist (Φ a) (Φ b) = arccos (stereoCos a b)`, the round distance
  (`dist_eq_arccos`).
* Composing with the stereographic chart `Hemi → closedBall` of the hemisphere,
  `Φ ∘ stereo : Hemi → M` is an isometry (`isometry_stereo`), and an isometric equivalence when
  `Φ` is onto (`isometryEquiv`).
-/

open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal

@[expose] public section

noncomputable section

namespace HemisphereRigidity

open PuCrofton StereographicPu ConformalHemisphereFilling ConformalHausdorffBridge

/-- Arctan of `τ / √(1 + p²)`, the round arclength coordinate along `ℓ(p, φ)`. -/
def arcCoord (p τ : ℝ) : ℝ := arctan (τ / √(1 + p ^ 2))

section Line

variable {M : Type*} [MetricSpace M] {Φ : ℂ → M}

/-- **Upper bound along a line.** With the round conformal factor, `Φ` does not increase
the round arclength along any projective line. -/
theorem dist_curve_le (hΦc : ContinuousOn Φ (closedBall 0 1))
    (hup : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w ∈ ball z δ,
      dist (Φ z) (Φ w) ≤ (2 / (1 + ‖z‖ ^ 2) + ε) * ‖z - w‖)
    (p φ : ℝ) {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) :
    dist (Φ (curve p φ τ₁)) (Φ (curve p φ τ₂)) ≤ arcCoord p τ₂ - arcCoord p τ₁ := by
  have hγc : Continuous (curve p φ) := continuous_curve p φ
  have hγb : ∀ τ, curve p φ τ ∈ ball (0 : ℂ) 1 := curve_mem_ball p φ
  have hspeedc : Continuous (speed p) := by
    change Continuous fun τ => √(1 + p ^ 2) / (1 + p ^ 2 + τ ^ 2)
    exact continuous_const.div (by fun_prop) fun τ => by positivity
  have hΦγ : Continuous fun τ => Φ (curve p φ τ) :=
    hΦc.comp_continuous hγc fun τ => ball_subset_closedBall (hγb τ)
  have key := dist_le_integral_of_speed h hΦγ.continuousOn hspeedc fun t _ r hr => by
    have hl : 0 ≤ 2 / (1 + ‖curve p φ t‖ ^ 2) := by positivity
    refine speed_of_upper hl (hasDerivAt_curve p φ t) (hup _ (hγb t)) r ?_
    have hn := norm_curveDeriv p φ t
    have : 2 / (1 + ‖curve p φ t‖ ^ 2) * ‖curveDeriv p φ t‖ = speed p t := by
      rw [hn]
      field_simp
    rwa [this]
  rwa [integral_speed_interval] at key

/-- **Lower bound along a line.** The antipodal boundary condition forces `Φ` to preserve
round arclength along every sub-arc of every projective line. -/
theorem arc_le_dist (hΦc : ContinuousOn Φ (closedBall 0 1))
    (hup : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w ∈ ball z δ,
      dist (Φ z) (Φ w) ≤ (2 / (1 + ‖z‖ ^ 2) + ε) * ‖z - w‖)
    (hanti : ∀ φ : ℝ, π ≤ dist (Φ (Circle.exp (φ - π / 2))) (Φ (Circle.exp (φ + π / 2))))
    (p φ : ℝ) {τ₁ τ₂ : ℝ} (_h : τ₁ ≤ τ₂) :
    arcCoord p τ₂ - arcCoord p τ₁ ≤ dist (Φ (curve p φ τ₁)) (Φ (curve p φ τ₂)) := by
  have hc : 0 < √(1 + p ^ 2) := sqrt_one_add_sq_pos p
  have hmem : ∀ θ : ℝ, ((Circle.exp θ : Circle) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun θ =>
    mem_closedBall_zero_iff.2 (by simp)
  have hlimit : ∀ (θ : ℝ) (g : ℝ → ℝ),
      Tendsto (fun T => curve p φ (g T)) atTop (𝓝 (Circle.exp θ : ℂ)) →
      Tendsto (fun T => Φ (curve p φ (g T))) atTop (𝓝 (Φ (Circle.exp θ))) := by
    intro θ g hg
    exact (hΦc _ (hmem θ)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hg, Eventually.of_forall fun T => ball_subset_closedBall (curve_mem_ball p φ _)⟩)
  have hA : Tendsto (fun T => Φ (curve p φ (-T))) atTop (𝓝 (Φ (Circle.exp (φ - π / 2)))) := by
    refine hlimit _ (fun T => -T) ?_
    rw [← neg_exp_mul_I_eq]
    exact (tendsto_curve_atBot p φ).comp tendsto_neg_atTop_atBot
  have hB : Tendsto (fun T => Φ (curve p φ T)) atTop (𝓝 (Φ (Circle.exp (φ + π / 2)))) := by
    refine hlimit _ (fun T => T) ?_
    rw [← exp_mul_I_eq]
    exact tendsto_curve_atTop p φ
  have hd := hA.dist hB
  have hat : Tendsto (fun T : ℝ => arcCoord p T) atTop (𝓝 (π / 2)) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hc)
  have hat' : Tendsto (fun T : ℝ => arcCoord p (-T)) atTop (𝓝 (-(π / 2))) := by
    have : ∀ T : ℝ, arcCoord p (-T) = -arcCoord p T := fun T => by
      simp [arcCoord, neg_div, arctan_neg]
    simp only [this]
    exact hat.neg
  set d := dist (Φ (curve p φ τ₁)) (Φ (curve p φ τ₂))
  have hg : Tendsto (fun T : ℝ => (arcCoord p τ₁ - arcCoord p (-T)) + d +
      (arcCoord p T - arcCoord p τ₂)) atTop
      (𝓝 ((arcCoord p τ₁ - -(π / 2)) + d + (π / 2 - arcCoord p τ₂))) :=
    (((tendsto_const_nhds).sub hat').add tendsto_const_nhds).add (hat.sub tendsto_const_nhds)
  have hev : ∀ᶠ T : ℝ in atTop, dist (Φ (curve p φ (-T))) (Φ (curve p φ T)) ≤
      (arcCoord p τ₁ - arcCoord p (-T)) + d + (arcCoord p T - arcCoord p τ₂) := by
    filter_upwards [eventually_ge_atTop (-τ₁), eventually_ge_atTop τ₂] with T h1 h2
    have e1 := dist_curve_le hΦc hup p φ (show -T ≤ τ₁ by linarith)
    have e2 := dist_curve_le hΦc hup p φ h2
    have := dist_triangle4 (Φ (curve p φ (-T))) (Φ (curve p φ τ₁)) (Φ (curve p φ τ₂))
      (Φ (curve p φ T))
    linarith
  have hlim := le_of_tendsto_of_tendsto hd hg hev
  have := hanti φ
  linarith

/-- **Equality along a line.** -/
theorem dist_curve_eq (hΦc : ContinuousOn Φ (closedBall 0 1))
    (hup : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w ∈ ball z δ,
      dist (Φ z) (Φ w) ≤ (2 / (1 + ‖z‖ ^ 2) + ε) * ‖z - w‖)
    (hanti : ∀ φ : ℝ, π ≤ dist (Φ (Circle.exp (φ - π / 2))) (Φ (Circle.exp (φ + π / 2))))
    (p φ : ℝ) {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) :
    dist (Φ (curve p φ τ₁)) (Φ (curve p φ τ₂)) = arcCoord p τ₂ - arcCoord p τ₁ :=
  le_antisymm (dist_curve_le hΦc hup p φ h) (arc_le_dist hΦc hup hanti p φ h)

end Line

/-! ### Two points lie on a line -/

theorem exists_line_through {z w : ℂ} (hzw : z ≠ w) :
    ∃ p φ τ₁ τ₂ : ℝ, τ₁ < τ₂ ∧ linePt p φ τ₁ = z ∧ linePt p φ τ₂ = w := by
  set x : ℂ := -Complex.I * (w - z) with hx
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
  have hx0 : x ≠ 0 := by simp [hx, hwz]
  set φ : ℝ := Complex.arg x with hφ
  set e : ℂ := ((Circle.exp φ : Circle) : ℂ) with he
  have he0 : e ≠ 0 := Circle.coe_ne_zero _
  have hxe : x = (‖x‖ : ℂ) * e := by
    rw [he, Circle.coe_exp]
    exact (Complex.norm_mul_exp_arg_mul_I x).symm
  have hwx : w = z + Complex.I * x := by
    rw [hx]
    have : Complex.I * (-Complex.I * (w - z)) = w - z := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I]
      ring
    rw [this]
    ring
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set q : ℂ := e⁻¹ * z with hq
  have h1 : e * ((q.re : ℂ) + (q.im : ℂ) * Complex.I) = z := by
    rw [Complex.re_add_im q, hq]
    field_simp
  refine ⟨q.re, φ, q.im, q.im + ‖x‖, by linarith, ?_, ?_⟩
  · rw [linePt, ← he]
    exact h1
  · rw [linePt, ← he]
    push_cast
    calc e * ((q.re : ℂ) + ((q.im : ℂ) + (‖x‖ : ℂ)) * Complex.I)
        = e * ((q.re : ℂ) + (q.im : ℂ) * Complex.I) + ((‖x‖ : ℂ) * e) * Complex.I := by ring
      _ = z + x * Complex.I := by rw [h1, ← hxe]
      _ = w := by rw [hwx]; ring

/-! ### Round distance on the closed disk -/

/-- Cosine of the round distance between the points of the hemisphere over `a` and `b` in the
stereographic disk chart (the inner product of the two points of the unit sphere). -/
def stereoCos (a b : ℂ) : ℝ :=
  ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) + 4 * (a.re * b.re + a.im * b.im)) /
    ((1 + ‖a‖ ^ 2) * (1 + ‖b‖ ^ 2))

theorem continuous_stereoCos : Continuous fun q : ℂ × ℂ => stereoCos q.1 q.2 := by
  unfold stereoCos
  refine Continuous.div (by fun_prop) (by fun_prop) fun q => by positivity

theorem stereoCos_self (a : ℂ) : stereoCos a a = 1 := by
  have h : ‖a‖ ^ 2 = a.re * a.re + a.im * a.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hp : 0 < 1 + ‖a‖ ^ 2 := by positivity
  rw [stereoCos, div_eq_one_iff_eq (by positivity)]
  rw [h]
  ring

theorem gnomonicCos_toGnomonic {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    gnomonicCos (toGnomonic a) (toGnomonic b) = stereoCos a b := by
  have h1 := one_sub_norm_sq_pos ha
  have h2 := one_sub_norm_sq_pos hb
  rw [gnomonicCos, sqrt_one_add_norm_toGnomonic_sq ha, sqrt_one_add_norm_toGnomonic_sq hb,
    stereoCos]
  simp only [toGnomonic, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  field_simp
  ring

/-- **Round distance on the open disk.** -/
theorem dist_eq_arccos_ball {M : Type*} [MetricSpace M] {Φ : ℂ → M}
    (hΦc : ContinuousOn Φ (closedBall 0 1))
    (hup : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w ∈ ball z δ,
      dist (Φ z) (Φ w) ≤ (2 / (1 + ‖z‖ ^ 2) + ε) * ‖z - w‖)
    (hanti : ∀ φ : ℝ, π ≤ dist (Φ (Circle.exp (φ - π / 2))) (Φ (Circle.exp (φ + π / 2))))
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    dist (Φ a) (Φ b) = arccos (stereoCos a b) := by
  by_cases hab : a = b
  · subst hab
    rw [dist_self, stereoCos_self, arccos_one]
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have hb' : ‖b‖ < 1 := mem_ball_zero_iff.1 hb
  have hz : toGnomonic a ≠ toGnomonic b := fun h => hab (by
    rw [← toDisk_toGnomonic ha', ← toDisk_toGnomonic hb', h])
  obtain ⟨p, φ, τ₁, τ₂, hlt, h1, h2⟩ := exists_line_through hz
  have hca : curve p φ τ₁ = a := by rw [curve, h1, toDisk_toGnomonic ha']
  have hcb : curve p φ τ₂ = b := by rw [curve, h2, toDisk_toGnomonic hb']
  have hd := dist_curve_eq hΦc hup hanti p φ hlt.le
  rw [hca, hcb] at hd
  have hcos := cos_integral_speed p φ τ₁ τ₂
  rw [integral_speed_interval, h1, h2, gnomonicCos_toGnomonic ha' hb'] at hcos
  have hs : arctan (τ₂ / √(1 + p ^ 2)) - arctan (τ₁ / √(1 + p ^ 2)) = arcCoord p τ₂ -
      arcCoord p τ₁ := rfl
  rw [hs] at hcos
  have hc := sqrt_one_add_sq_pos p
  have hmono : arcCoord p τ₁ ≤ arcCoord p τ₂ :=
    arctan_strictMono (div_lt_div_of_pos_right hlt hc) |>.le
  have h3 := arctan_lt_pi_div_two (τ₂ / √(1 + p ^ 2))
  have h4 := neg_pi_div_two_lt_arctan (τ₁ / √(1 + p ^ 2))
  have h5 : arcCoord p τ₂ - arcCoord p τ₁ ≤ π := by
    simp only [arcCoord]
    linarith
  rw [hd, ← hcos, arccos_cos (by linarith) h5]

/-- **Round distance on the closed disk.** -/
theorem dist_eq_arccos {M : Type*} [MetricSpace M] {Φ : ℂ → M}
    (hΦc : ContinuousOn Φ (closedBall 0 1))
    (hup : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w ∈ ball z δ,
      dist (Φ z) (Φ w) ≤ (2 / (1 + ‖z‖ ^ 2) + ε) * ‖z - w‖)
    (hanti : ∀ φ : ℝ, π ≤ dist (Φ (Circle.exp (φ - π / 2))) (Φ (Circle.exp (φ + π / 2))))
    {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1) (hb : b ∈ closedBall (0 : ℂ) 1) :
    dist (Φ a) (Φ b) = arccos (stereoCos a b) := by
  have h : EqOn (fun q : ℂ × ℂ => dist (Φ q.1) (Φ q.2))
      (fun q => arccos (stereoCos q.1 q.2)) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :=
    fun q (hq : q ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) =>
      dist_eq_arccos_ball hΦc hup hanti hq.1 hq.2
  have hcl : closure (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) =
      closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := by
    rw [closure_prod_eq, closure_ball _ one_ne_zero]
  have c1 : ContinuousOn (fun q : ℂ × ℂ => dist (Φ q.1) (Φ q.2))
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
    continuous_dist.comp_continuousOn
      ((hΦc.comp continuous_fst.continuousOn
        fun q (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) => hq.1).prodMk
        (hΦc.comp continuous_snd.continuousOn
        fun q (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) => hq.2))
  have c2 : ContinuousOn (fun q : ℂ × ℂ => arccos (stereoCos q.1 q.2))
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
    (Real.continuous_arccos.comp continuous_stereoCos).continuousOn
  exact h.of_subset_closure c1 c2 (prod_mono ball_subset_closedBall ball_subset_closedBall)
    hcl.ge (mk_mem_prod ha hb)

/-! ### The stereographic chart of the hemisphere -/

section Chart

open Hemisphere

/-- Stereographic projection (from the south pole) of the closed upper hemisphere onto the
closed unit disk. -/
def stereo (x : Hemi) : ℂ := ⟨x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)⟩

theorem hemi_sq (x : Hemi) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h := norm_sq_E3 x.1
  rw [x.2.1, one_pow] at h
  linarith

theorem one_add_pos (x : Hemi) : 0 < 1 + x.1 2 := by linarith [x.2.2]

theorem norm_sq_stereo (x : Hemi) : ‖stereo x‖ ^ 2 = (1 - x.1 2) / (1 + x.1 2) := by
  have h := one_add_pos x
  have hs := hemi_sq x
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [stereo]
  field_simp
  nlinarith

theorem norm_stereo_le (x : Hemi) : ‖stereo x‖ ≤ 1 := by
  have h := one_add_pos x
  have h2 : ‖stereo x‖ ^ 2 ≤ 1 := by
    rw [norm_sq_stereo, div_le_one h]
    linarith [x.2.2]
  nlinarith [norm_nonneg (stereo x)]

theorem stereoCos_stereo (x y : Hemi) :
    stereoCos (stereo x) (stereo y) = x.1 0 * y.1 0 + x.1 1 * y.1 1 + x.1 2 * y.1 2 := by
  have h := one_add_pos x
  have h' := one_add_pos y
  rw [stereoCos, norm_sq_stereo, norm_sq_stereo]
  simp only [stereo]
  field_simp
  ring

/-- **Isometry on the hemisphere.** The distance in `M` between the images of two points of the
hemisphere is the great-circle distance. -/
theorem dist_stereo {M : Type*} [MetricSpace M] {Φ : ℂ → M}
    (hΦc : ContinuousOn Φ (closedBall 0 1))
    (hup : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w ∈ ball z δ,
      dist (Φ z) (Φ w) ≤ (2 / (1 + ‖z‖ ^ 2) + ε) * ‖z - w‖)
    (hanti : ∀ φ : ℝ, π ≤ dist (Φ (Circle.exp (φ - π / 2))) (Φ (Circle.exp (φ + π / 2))))
    (x y : Hemi) : dist (Φ (stereo x)) (Φ (stereo y)) = dist x y := by
  rw [dist_eq_arccos hΦc hup hanti (mem_closedBall_zero_iff.2 (norm_stereo_le x))
    (mem_closedBall_zero_iff.2 (norm_stereo_le y)), stereoCos_stereo, Hemi.dist_def,
    InnerProductGeometry.angle, x.2.1, y.2.1, inner_E3]
  simp

/-- The inverse of `stereo`. -/
def sphPt (a : ℂ) : E3 :=
  !₂[2 * a.re / (1 + ‖a‖ ^ 2), 2 * a.im / (1 + ‖a‖ ^ 2), (1 - ‖a‖ ^ 2) / (1 + ‖a‖ ^ 2)]

theorem sphPt_mem {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖sphPt a‖ = 1 ∧ 0 ≤ sphPt a 2 := by
  have hn : ‖a‖ ^ 2 = a.re * a.re + a.im * a.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hp : 0 < 1 + ‖a‖ ^ 2 := by positivity
  refine ⟨eq_one_of_sq (norm_nonneg _) ?_, ?_⟩
  · rw [norm_sq_E3]
    simp only [sphPt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hn] at hp ⊢
    field_simp
    ring
  · simp only [sphPt, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact div_nonneg (by nlinarith [norm_nonneg a]) hp.le

theorem stereo_sphPt {a : ℂ} (ha : ‖a‖ ≤ 1) : stereo ⟨sphPt a, sphPt_mem ha⟩ = a := by
  have hn : ‖a‖ ^ 2 = a.re * a.re + a.im * a.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hp : 0 < 1 + ‖a‖ ^ 2 := by positivity
  apply Complex.ext
  · simp only [stereo, sphPt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hn] at hp ⊢
    field_simp
    ring
  · simp only [stereo, sphPt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hn] at hp ⊢
    field_simp
    ring

end Chart

/-! ### The rigidity theorem -/

open HemisphereLocalStability

/-- **Rigidity for `K = 1`.** Let `Φ : 𝔻̄ → M` have dilatation `1`, map antipodal boundary points
`≥ π` apart, and have `μH[2] univ ≤ 8`, so that `Φ` is onto `M`. Then `M` is isometric to the
round hemisphere via `x ↦ Φ (stereo x)`. -/
theorem exists_isometryEquiv_hemi {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (P : QuasiconformalDiskParam M) (h : P.DilatationLE 1) (hanti : P.Antipodal)
    (hμ : μH[2] (univ : Set M) ≤ 8) (hsurj : ∀ m : M, ∃ a ∈ closedBall (0 : ℂ) 1, P.Φ a = m) :
    ∃ f : Hemisphere.Hemi ≃ᵢ M, ∀ x, f x = P.Φ (stereo x) := by
  have hup : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w ∈ ball z δ,
      dist (P.Φ z) (P.Φ w) ≤ (2 / (1 + ‖z‖ ^ 2) + ε) * ‖z - w‖ := fun z hz ε hε => by
    rw [← P.smax_eq_round_of_muH_le_eight h hanti hμ hz]
    exact P.upper z hz ε hε
  have hiso : Isometry fun x : Hemisphere.Hemi => P.Φ (stereo x) :=
    Isometry.of_dist_eq fun x y => dist_stereo P.continuousOn_Φ hup hanti x y
  have hbij : Function.Bijective fun x : Hemisphere.Hemi => P.Φ (stereo x) := by
    refine ⟨hiso.injective, fun m => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hsurj m
    have ha' : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.1 ha
    exact ⟨⟨sphPt a, sphPt_mem ha'⟩, by simp only [stereo_sphPt ha']⟩
  exact ⟨{ toEquiv := Equiv.ofBijective _ hbij, isometry_toFun := hiso }, fun x => rfl⟩

end HemisphereRigidity
