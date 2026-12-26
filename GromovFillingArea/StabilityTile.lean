/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.SphericalFilling
public import GromovFillingArea.StabilityChart
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Every tile of the hemisphere is seen by a nearby filling

`ProfileClose F ε` says that every point of the filling has a partner on the round hemisphere with
the same distances to the rim, up to `ε`. For such a filling, and two rim points a quarter turn
apart, the pair of distances maps the piece `piece F zl zh θ₁ θ₂` of the filling onto the image of
a slightly smaller tile of the hemisphere (`image_subset`). The pieces are defined by the
distance to the rim and by a longitude, so pieces with different labels are disjoint.

The proof needs no averaging: the cosines of the two distances map the rim *exactly* to the unit
circle, so they cover the disk by `disk_covered_of_no_retraction`.
-/

open MeasureTheory Metric Set Real InnerProductGeometry
open scoped ENNReal

@[expose] public section

noncomputable section

namespace Stability

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Every point `p` of the filling has a partner `a` on the round hemisphere such that the
distances from `p` and from `a` to corresponding rim points differ by at most `ε`. -/
def ProfileClose (F : IsometricFilling M) (ε : ℝ) : Prop :=
  ∀ p : M, ∃ a : Hemisphere.Hemi, ∀ x : Circle2Pi,
    |dist (F.ι x) p - dist (Hemisphere.ι x) a| ≤ ε

/-- The distance to the rim point `t`, cut off at `π`. -/
def anc (F : IsometricFilling M) (t : ℝ) (p : M) : ℝ := min (dist p (F.ι (t : Circle2Pi))) π

theorem lipschitz_anc (F : IsometricFilling M) (t : ℝ) : LipschitzWith 1 (anc F t) :=
  (LipschitzWith.dist_left _).min_const _

theorem anc_mem (F : IsometricFilling M) (t : ℝ) (p : M) : anc F t p ∈ Icc 0 π :=
  ⟨le_min dist_nonneg pi_pos.le, min_le_right _ _⟩

/-- In disk coordinates `(a, b)` of the partner, its distance to the rim point `t` is
`arccos (a cos t + b sin t)`. -/
theorem exists_partner {F : IsometricFilling M} {ε : ℝ} (h : ProfileClose F ε) (p : M) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 ∧
      ∀ t : ℝ, |dist (F.ι (t : Circle2Pi)) p - arccos (a * cos t + b * sin t)| ≤ ε := by
  obtain ⟨q, hq⟩ := h p
  refine ⟨q.1 0, q.1 1, ?_, fun t => ?_⟩
  · have := Hemisphere.norm_sq_E3 q.1
    rw [q.2.1] at this
    nlinarith [sq_nonneg (q.1 2)]
  · have h1 := hq t
    rwa [Hemisphere.Hemi.dist_def, angle, (Hemisphere.ι _).2.1, q.2.1, mul_one, div_one,
      show inner ℝ (Hemisphere.ι (t : Circle2Pi)).1 q.1 = q.1 0 * cos t + q.1 1 * sin t by
        rw [Hemisphere.inner_E3]
        simp [Hemisphere.ι, Hemisphere.lift, Hemisphere.toCircle_coe,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_cos]
        ring] at h1

theorem lin_sq_le (a b t : ℝ) : (a * cos t + b * sin t) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a * sin t - b * cos t), sin_sq_add_cos_sq t]

theorem abs_cos_sub_le (x y : ℝ) : |cos x - cos y| ≤ |x - y| := by
  simpa [Real.dist_eq] using lipschitzWith_cos.dist_le_mul x y

theorem abs_sin_sub_le (x y : ℝ) : |sin x - sin y| ≤ |x - y| := by
  simpa [Real.dist_eq] using lipschitzWith_sin.dist_le_mul x y

theorem abs_anc_sub_le {F : IsometricFilling M} {ε a b t : ℝ} {p : M}
    (h : |dist (F.ι (t : Circle2Pi)) p - arccos (a * cos t + b * sin t)| ≤ ε) :
    |anc F t p - arccos (a * cos t + b * sin t)| ≤ ε := by
  have hle := arccos_le_pi (a * cos t + b * sin t)
  rw [anc, dist_comm]
  rw [abs_le] at h ⊢
  rcases min_cases (dist (F.ι (t : Circle2Pi)) p) π with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
  · exact h
  · exact ⟨by linarith [abs_nonneg ε, h.1, h.2], by linarith [h.2]⟩

theorem abs_cos_anc_sub_le {F : IsometricFilling M} {ε a b t : ℝ} {p : M} (hab : a ^ 2 + b ^ 2 ≤ 1)
    (h : |dist (F.ι (t : Circle2Pi)) p - arccos (a * cos t + b * sin t)| ≤ ε) :
    |cos (anc F t p) - (a * cos t + b * sin t)| ≤ ε := by
  have h1 := abs_le.1 ((abs_le_one_iff_mul_self_le_one (a := a * cos t + b * sin t)).2
    (by nlinarith [lin_sq_le a b t]))
  have h2 := (abs_cos_sub_le (anc F t p) (arccos (a * cos t + b * sin t))).trans (abs_anc_sub_le h)
  rwa [cos_arccos h1.1 h1.2] at h2

/-! ### The two cosines cover the disk -/

theorem cos_dist (s t : ℝ) : cos (dist (s : Circle2Pi) (t : Circle2Pi)) = cos (s - t) := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  obtain ⟨u, ⟨h1, h2⟩, hu⟩ := circle2Pi_exists_rep_Ioc ((s - t : ℝ) : Circle2Pi)
  rw [← hu, circle2Pi_norm_coe_of_abs_le u (abs_le.2 ⟨h1.le, h2⟩), cos_abs,
    ← Complex.exp_ofReal_mul_I_re, ← Hemisphere.toCircle_coe, hu, Hemisphere.toCircle_coe,
    Complex.exp_ofReal_mul_I_re]

theorem dist_circle_le (s t : Circle2Pi) : dist s t ≤ π := by
  obtain ⟨u, ⟨h1, h2⟩, hu⟩ := circle2Pi_exists_rep_Ioc (s - t)
  rw [dist_eq_norm, ← hu, circle2Pi_norm_coe_of_abs_le u (abs_le.2 ⟨h1.le, h2⟩)]
  exact abs_le.2 ⟨h1.le, h2⟩

theorem cos_anc_rim (F : IsometricFilling M) (t s : ℝ) :
    cos (anc F t (F.ι (s : Circle2Pi))) = cos (s - t) := by
  rw [anc, F.isometry_ι.dist_eq, min_eq_left (dist_circle_le _ _), cos_dist]

/-- **Covering, exact on the rim.** -/
theorem exists_anc_eq (F : IsometricFilling M) (φ : ℝ) {X Y : ℝ} (h : X ^ 2 + Y ^ 2 ≤ 1) :
    ∃ p, anc F φ p = arccos X ∧ anc F (φ + π / 2) p = arccos Y := by
  let f : M → ℂ := fun p => ⟨cos (anc F φ p), cos (anc F (φ + π / 2) p)⟩
  have hf : Continuous f := Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_cos.comp (lipschitz_anc F φ).continuous).prodMk
      (continuous_cos.comp (lipschitz_anc F (φ + π / 2)).continuous))
  have hmem : (⟨X, Y⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [Complex.sq_norm, Complex.normSq_mk]
    nlinarith
  obtain ⟨p, hp⟩ := disk_covered_of_no_retraction F one_pos f hf
    ((Homeomorph.addRight (-(φ : Circle2Pi))).trans SphericalFilling.circleHomeo) (fun θ => by
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
      change (SphericalFilling.circleHomeo ((s : Circle2Pi) + -(φ : Circle2Pi)) : ℂ) = _
      rw [← sub_eq_add_neg, ← AddCircle.coe_sub, SphericalFilling.circleHomeo_coe]
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re]
        exact (cos_anc_rim F φ s).symm
      · rw [Complex.exp_ofReal_mul_I_im]
        refine Eq.trans ?_ (cos_anc_rim F (φ + π / 2) s).symm
        rw [show s - (φ + π / 2) = (s - φ) - π / 2 by ring, cos_sub_pi_div_two])
    F.no_boundary_retraction hmem
  refine ⟨p, ?_, ?_⟩
  · rw [← show cos (anc F φ p) = X from congrArg Complex.re hp,
      arccos_cos (anc_mem F φ p).1 (anc_mem F φ p).2]
  · rw [← show cos (anc F (φ + π / 2) p) = Y from congrArg Complex.im hp,
      arccos_cos (anc_mem F _ p).1 (anc_mem F _ p).2]

/-! ### The height of a point -/

/-- The sine of the distance to the rim. On the round hemisphere this is the height `z`. -/
def height (F : IsometricFilling M) (p : M) : ℝ := sin (infDist p (range F.ι))

theorem continuous_height (F : IsometricFilling M) : Continuous (height F) :=
  continuous_sin.comp (continuous_infDist_pt _)

theorem abs_height_sub_le {F : IsometricFilling M} {ε a b : ℝ} {p : M}
    (h : ∀ t : ℝ, |dist (F.ι (t : Circle2Pi)) p - arccos (a * cos t + b * sin t)| ≤ ε) :
    |height F p - √(1 - (a ^ 2 + b ^ 2))| ≤ ε := by
  set ρ := √(a ^ 2 + b ^ 2) with hρ
  have hρ2 : ρ ^ 2 = a ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  have hρ0 : 0 ≤ ρ := sqrt_nonneg _
  have hs : sin (arccos ρ) = √(1 - (a ^ 2 + b ^ 2)) := by rw [sin_arccos, hρ2]
  rw [height, ← hs]
  refine (abs_sin_sub_le _ _).trans (abs_le.2 ⟨?_, ?_⟩)
  · have : arccos ρ - ε ≤ infDist p (range F.ι) := by
      refine (le_infDist (range_nonempty _)).2 ?_
      rintro _ ⟨θ, rfl⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have h1 := (abs_le.1 (h t)).1
      have h2 : arccos ρ ≤ arccos (a * cos t + b * sin t) :=
        antitone_arccos (abs_le_of_sq_le_sq' (by rw [hρ2]; exact lin_sq_le a b t) hρ0).2
      rw [dist_comm]
      change _ ≤ dist (F.ι (t : Circle2Pi)) p
      linarith
    linarith
  · obtain ⟨t, ht⟩ : ∃ t : ℝ, a * cos t + b * sin t = ρ := by
      refine ⟨Complex.arg ⟨a, b⟩, ?_⟩
      have hn : ‖(⟨a, b⟩ : ℂ)‖ = ρ := by
        rw [Complex.norm_def, Complex.normSq_mk, hρ]
        congr 1
        ring
      have hc := Complex.norm_mul_cos_arg ⟨a, b⟩
      have hsn := Complex.norm_mul_sin_arg ⟨a, b⟩
      rw [hn] at hc hsn
      simp only at hc hsn
      rcases hρ0.eq_or_lt with h0 | h0
      · rw [← h0] at hc hsn ⊢
        rw [← hc, ← hsn]
        ring
      · refine mul_left_cancel₀ h0.ne' ?_
        linear_combination a * hc + b * hsn - hρ2
    have h1 := (abs_le.1 (h t)).2
    rw [ht] at h1
    have h2 : infDist p (range F.ι) ≤ dist p (F.ι (t : Circle2Pi)) :=
      infDist_le_dist_of_mem (mem_range_self _)
    rw [dist_comm] at h2
    linarith

/-! ### Pieces of the filling -/

/-- An approximate horizontal projection of the filling to the disk. -/
def proj (F : IsometricFilling M) (p : M) : ℂ := ⟨cos (anc F 0 p), cos (anc F (π / 2) p)⟩

theorem continuous_proj (F : IsometricFilling M) : Continuous (proj F) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_cos.comp (lipschitz_anc F 0).continuous).prodMk
      (continuous_cos.comp (lipschitz_anc F (π / 2)).continuous))

/-- The points with height in `(zl, zh]`. -/
def band (F : IsometricFilling M) (zl zh : ℝ) : Set M := {p | height F p ∈ Ioc zl zh}

/-- The points with height in `(zl, zh]` and longitude in `(θ₁, θ₂]`. -/
def piece (F : IsometricFilling M) (zl zh θ₁ θ₂ : ℝ) : Set M :=
  band F zl zh ∩ {p | Complex.arg (proj F p) ∈ Ioc θ₁ θ₂}

theorem measurableSet_band (F : IsometricFilling M) (zl zh : ℝ) : MeasurableSet (band F zl zh) :=
  (continuous_height F).measurable measurableSet_Ioc

theorem measurableSet_piece (F : IsometricFilling M) (zl zh θ₁ θ₂ : ℝ) :
    MeasurableSet (piece F zl zh θ₁ θ₂) :=
  (measurableSet_band F zl zh).inter
    ((Complex.measurable_arg.comp (continuous_proj F).measurable) measurableSet_Ioc)

/-- Two sign conditions place the argument in `(θ₁, θ₂]`. -/
theorem arg_mem_of_signs {w : ℂ} {θ₁ θ₂ : ℝ} (h₁ : -π ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h₂ : θ₂ ≤ π)
    (s₁ : 0 < w.im * cos θ₁ - w.re * sin θ₁) (s₂ : w.im * cos θ₂ - w.re * sin θ₂ < 0) :
    Complex.arg w ∈ Ioc θ₁ θ₂ := by
  have e : ∀ θ, w.im * cos θ - w.re * sin θ = ‖w‖ * sin (Complex.arg w - θ) := fun θ => by
    rw [sin_sub, ← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]
    simp only [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  rw [e] at s₁ s₂
  have hlo := Complex.neg_pi_lt_arg w
  have hhi := Complex.arg_le_pi w
  have hn : 0 ≤ ‖w‖ := norm_nonneg w
  constructor
  · by_contra hle
    push Not at hle
    -- then `arg w - θ₂ ∈ [-2π, 0]`, and both signs are contradictory
    rcases le_or_gt (-π) (Complex.arg w - θ₁) with h | h
    · have : sin (Complex.arg w - θ₁) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) h
      nlinarith
    · have : 0 ≤ sin (Complex.arg w - θ₂) := by
        rw [← sin_add_two_pi]
        exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      nlinarith
  · by_contra hlt
    push Not at hlt
    rcases le_or_gt (Complex.arg w - θ₂) π with h | h
    · have : 0 ≤ sin (Complex.arg w - θ₂) := sin_nonneg_of_nonneg_of_le_pi (by linarith) h
      nlinarith
    · have : sin (Complex.arg w - θ₁) ≤ 0 := by
        rw [← sin_sub_two_pi]
        exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      nlinarith

/-- A lower bound for a height from a bound for its square. -/
theorem height_lower {ε z zw r : ℝ} (hε : 0 ≤ ε) (hz : 0 < z) (hεz : ε ≤ 0.092 * z)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hzw : 0 ≤ zw)
    (h : z ^ 2 - zw ^ 2 ≤ ε * (2 * z * (1.092 + 1.4143 * r))) :
    z - (1.156 + 1.75 * r) * ε ≤ zw := by
  by_contra hlt
  push Not at hlt
  have h7 : 2 * (1.092 + 1.4143 * r) ≤
      2 * (1.156 + 1.75 * r) - (1.156 + 1.75 * r) ^ 2 * 0.092 := by nlinarith
  have hD0 : 0 < 1.156 + 1.75 * r := by positivity
  generalize 1.156 + 1.75 * r = D at *
  have h1 : zw ^ 2 < (z - D * ε) ^ 2 := pow_lt_pow_left₀ hlt hzw two_ne_zero
  have h2 : D ^ 2 * ε * ε ≤ D ^ 2 * ε * (0.092 * z) := by gcongr
  have h3 : ε * z * (2 * (1.092 + 1.4143 * r)) ≤ ε * z * (2 * D - D ^ 2 * 0.092) := by gcongr
  linarith

/-- An upper bound for a height from a bound for its square. -/
theorem height_upper {ε z zw r : ℝ} (hε : 0 ≤ ε) (hz : 0 < z) (hr0 : 0 ≤ r)
    (h : zw ^ 2 - z ^ 2 ≤ ε * (2 * z * (1.092 + 1.4143 * r))) :
    zw ≤ z + (1.092 + 1.415 * r) * ε := by
  by_contra hlt
  push Not at hlt
  have hd : 0 ≤ (1.092 + 1.415 * r) * ε := by positivity
  have h1 : (z + (1.092 + 1.415 * r) * ε) ^ 2 < zw ^ 2 :=
    pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
  have h2 : 0 ≤ r * ε * z := by positivity
  have h3 := sq_nonneg ((1.092 + 1.415 * r) * ε)
  linarith

/-- Heights of two points of the disk whose coordinates have close arccosines. The height `z` is
large compared with the error `ε`, and `|Y| ≤ r z`. -/
theorem height_diff_le {ε z r X Y Xw Yw : ℝ} (hε : 0 ≤ ε) (hz : 0 < z) (hεz : ε ≤ 0.092 * z)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hXY : X ^ 2 + Y ^ 2 = 1 - z ^ 2) (hw : Xw ^ 2 + Yw ^ 2 ≤ 1) (hY : |Y| ≤ r * z)
    (hu : |arccos X - arccos Xw| ≤ ε) (hv : |Y - Yw| ≤ ε) :
    z - (1.156 + 1.75 * r) * ε ≤ √(1 - (Xw ^ 2 + Yw ^ 2)) ∧
      √(1 - (Xw ^ 2 + Yw ^ 2)) ≤ z + (1.092 + 1.415 * r) * ε := by
  set zw := √(1 - (Xw ^ 2 + Yw ^ 2)) with hzw
  have hzw2 : zw ^ 2 = 1 - (Xw ^ 2 + Yw ^ 2) := sq_sqrt (by linarith)
  have hzw0 : 0 ≤ zw := sqrt_nonneg _
  have hs := (abs_sin_sub_le (arccos X) (arccos Xw)).trans hu
  rw [sin_arccos, sin_arccos] at hs
  set S := √(1 - X ^ 2) with hS
  set T := √(1 - Xw ^ 2) with hT
  have hS2 : S ^ 2 = 1 - X ^ 2 := sq_sqrt (by nlinarith [sq_nonneg Y, sq_nonneg z])
  have hT2 : T ^ 2 = 1 - Xw ^ 2 := sq_sqrt (by nlinarith [sq_nonneg Yw])
  have hS0 : 0 ≤ S := sqrt_nonneg _
  have hT0 : 0 ≤ T := sqrt_nonneg _
  have hY2 : Y ^ 2 ≤ (r * z) ^ 2 := sq_le_sq' (abs_le.1 hY).1 (abs_le.1 hY).2
  have hSz : S ≤ (1 + 0.4143 * r) * z := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have h1 : r ^ 2 ≤ r := by nlinarith
    have h2 : 1 + r ^ 2 ≤ (1 + 0.4143 * r) ^ 2 := by nlinarith
    calc S ^ 2 ≤ (1 + r ^ 2) * z ^ 2 := by nlinarith
      _ ≤ (1 + 0.4143 * r) ^ 2 * z ^ 2 := by gcongr
      _ = _ := by ring
  have h1 : |T ^ 2 - S ^ 2| ≤ ε * (2 * S + ε) := by
    rw [sq_sub_sq, abs_mul, mul_comm, abs_sub_comm]
    have : |T + S| ≤ 2 * S + ε := by
      rw [abs_of_nonneg (by positivity)]
      linarith [(abs_le.1 hs).1]
    exact mul_le_mul hs this (abs_nonneg _) hε
  have h2 : |Y ^ 2 - Yw ^ 2| ≤ ε * (2 * (r * z) + ε) := by
    rw [sq_sub_sq, abs_mul, mul_comm]
    have : |Y + Yw| ≤ 2 * (r * z) + ε := by
      have e : Y + Yw = 2 * Y - (Y - Yw) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_two]
      linarith
    exact mul_le_mul hv this (abs_nonneg _) hε
  have h3 : |zw ^ 2 - z ^ 2| ≤ ε * (2 * z * (1.092 + 1.4143 * r)) := by
    have e : zw ^ 2 - z ^ 2 = (T ^ 2 - S ^ 2) + (Y ^ 2 - Yw ^ 2) := by linarith
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← mul_add]
    gcongr
    linarith
  rw [abs_le] at h3
  exact ⟨height_lower hε hz hεz hr0 hr1 hzw0 (by linarith [h3.1]),
    height_upper hε hz hr0 h3.2⟩

/-- `|cos α| + |sin α| ≤ √2`. -/
theorem abs_cos_add_abs_sin_le (α : ℝ) : |cos α| + |sin α| ≤ 1.4143 := by
  refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
  nlinarith [sq_nonneg (|cos α| - |sin α|), sq_abs (cos α), sq_abs (sin α), sin_sq_add_cos_sq α]

/-- The cosines `u, v` of the distances to `0` and `π/2` determine the longitude. -/
theorem abs_sine_sub_le {ε a b u v φ t s ϑ : ℝ} (hε : 0 ≤ ε) (hu : |u - a| ≤ ε)
    (hv : |v - b| ≤ ε) (hX : |s * cos t - (a * cos φ + b * sin φ)| ≤ ε)
    (hY : |s * sin t - (-a * sin φ + b * cos φ)| ≤ ε) {α : ℝ} (hα : |φ - α| ≤ ϑ) :
    |(v * cos α - u * sin α) - s * sin (φ + t - α)| ≤ (2.4143 + ϑ) * ε := by
  have e : (v * cos α - u * sin α) - s * sin (φ + t - α) =
      ((v - b) * cos α - (u - a) * sin α) -
      ((s * cos t - (a * cos φ + b * sin φ)) * sin (φ - α) +
        (s * sin t - (-a * sin φ + b * cos φ)) * cos (φ - α)) := by
    rw [show φ + t - α = t + (φ - α) by ring, sin_add, sin_sub, cos_sub]
    linear_combination (a * sin α - b * cos α) * sin_sq_add_cos_sq φ
  have small : ∀ {x y k : ℝ}, |x| ≤ ε → |y| ≤ k → |x * y| ≤ ε * k := fun hx hy => by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hε
  have i1 := abs_le.1 (small hv (le_refl |cos α|))
  have i2 := abs_le.1 (small hu (le_refl |sin α|))
  have i3 := abs_le.1 (small hX (abs_sin_le_abs.trans hα))
  have i4 := abs_le.1 (small hY (abs_cos_le_one (φ - α)))
  have i5 := mul_le_mul_of_nonneg_left (abs_cos_add_abs_sin_le α) hε
  rw [e, abs_le]
  constructor <;> nlinarith

/-- A longitude at distance `x` from the edge of a sector is seen. -/
theorem sine_gt {ε s x ϑ : ℝ} (hε : 0 < ε) (hs : 0 < s) (hϑ : ϑ ≤ 0.393) (h : 2.9 * ε / s < ϑ)
    (hx : 2.9 * ε / s < x) (hx' : x ≤ π / 2) : (2.4143 + ϑ) * ε < s * sin x := by
  set y := 2.9 * ε / s with hy
  have hy0 : 0 < y := by positivity
  have hys : s * y = 2.9 * ε := by rw [hy]; field_simp
  have h1 : sin y ≤ sin x := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hx' hx).le
  have h2 := sin_gt_sub_cube hy0
  have h3 : y * 0.974 ≤ y - y ^ 3 / 6 := by
    have : y ^ 2 ≤ 0.393 ^ 2 := pow_le_pow_left₀ hy0.le (by linarith) 2
    nlinarith
  have h4 : s * (y * 0.974) ≤ s * sin x := by
    gcongr
    linarith
  nlinarith

/-- The longitude of a point whose rim distances are close to those at `(z, φ + t)`. -/
theorem arg_proj_mem {F : IsometricFilling M} {p : M} {ε a b φ t s ϑ : ℝ} (hε : 0 < ε)
    (hs : 0 < s) (hϑ' : ϑ ≤ 0.393) (h₁ : -π ≤ φ - ϑ) (h₂ : φ + ϑ ≤ π)
    (hP0 : |cos (anc F 0 p) - a| ≤ ε) (hP1 : |cos (anc F (π / 2) p) - b| ≤ ε)
    (hX : |s * cos t - (a * cos φ + b * sin φ)| ≤ ε)
    (hY : |s * sin t - (-a * sin φ + b * cos φ)| ≤ ε) (ht : |t| < ϑ - 2.9 * ε / s) :
    Complex.arg (proj F p) ∈ Ioc (φ - ϑ) (φ + ϑ) := by
  have hc : 0 < 2.9 * ε / s := by positivity
  have ht' := abs_lt.1 ht
  have hϑt : 2.9 * ε / s < ϑ := by linarith [abs_nonneg t]
  have hϑ0 : 0 ≤ ϑ := hc.le.trans hϑt.le
  have hπ := pi_gt_three
  have key := fun α (hα : |φ - α| ≤ ϑ) => abs_sine_sub_le (φ := φ) (t := t)
    (s := s) hε.le hP0 hP1 hX hY hα
  have k1 := abs_le.1 (key (φ - ϑ) (by rw [sub_sub_cancel, abs_of_nonneg hϑ0]))
  have k2 := abs_le.1 (key (φ + ϑ) (by rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hϑ0]))
  have b1 := sine_gt (x := t + ϑ) hε hs hϑ' hϑt (by linarith) (by linarith)
  have b2 := sine_gt (x := ϑ - t) hε hs hϑ' hϑt (by linarith) (by linarith)
  rw [show φ + t - (φ - ϑ) = t + ϑ by ring] at k1
  rw [show φ + t - (φ + ϑ) = -(ϑ - t) by ring, sin_neg] at k2
  refine arg_mem_of_signs h₁ (by linarith) h₂ ?_ ?_
  · change 0 < cos (anc F (π / 2) p) * cos (φ - ϑ) - cos (anc F 0 p) * sin (φ - ϑ)
    linarith
  · change cos (anc F (π / 2) p) * cos (φ + ϑ) - cos (anc F 0 p) * sin (φ + ϑ) < 0
    linarith

/-- A point whose two rim distances are those of `(z, φ + t)` lies in the piece. -/
theorem mem_piece_of_close {F : IsometricFilling M} {ε : ℝ} (hF : ProfileClose F ε) (hε : 0 < ε)
    {zl zh φ ϑ r z t : ℝ} (hεz : ε ≤ 0.092 * zl) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hϑ : ϑ ≤ r * zl) (hϑ' : ϑ ≤ 0.393)
    (h₁ : -π ≤ φ - ϑ) (h₂ : φ + ϑ ≤ π) (hz' : z < 1)
    (hz1 : zl + (2.16 + 1.75 * r) * ε ≤ z) (hz2 : z ≤ zh - (2.1 + 1.415 * r) * ε)
    (ht : |t| < ϑ - 2.9 * ε / √(1 - z ^ 2)) {p : M}
    (hp1 : anc F φ p = arccos (√(1 - z ^ 2) * cos t))
    (hp2 : anc F (φ + π / 2) p = arccos (√(1 - z ^ 2) * sin t)) :
    p ∈ piece F zl zh (φ - ϑ) (φ + ϑ) := by
  have hrε : 0 ≤ r * ε := by positivity
  have hzz : zl ≤ z := by linarith
  have hz : 0 < z := by linarith
  have hs := sqrt_pos.2 (one_sub_sq_pos hz hz')
  have hXY := sq_add_sq hz hz' t
  have hYt := abs_Y_le (z := z) t
  have hc : 0 < 2.9 * ε / √(1 - z ^ 2) := by positivity
  obtain ⟨a, b, hab, hclose⟩ := exists_partner hF p
  -- coordinates of the partner in the frame `φ`
  set Xw := a * cos φ + b * sin φ with hXw
  set Yw := a * cos (φ + π / 2) + b * sin (φ + π / 2) with hYw
  have hYw' : Yw = -a * sin φ + b * cos φ := by
    rw [hYw, cos_add_pi_div_two, sin_add_pi_div_two]; ring
  have hsum : Xw ^ 2 + Yw ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hYw', hXw]
    linear_combination (a ^ 2 + b ^ 2) * sin_sq_add_cos_sq φ
  have hu := abs_anc_sub_le (hclose φ)
  have hX := abs_cos_anc_sub_le hab (hclose φ)
  have hY := abs_cos_anc_sub_le hab (hclose (φ + π / 2))
  have bd : ∀ {x : ℝ}, x ^ 2 ≤ 1 → -1 ≤ x ∧ x ≤ 1 := fun h =>
    abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by rwa [← sq]))
  have bX := bd (x := √(1 - z ^ 2) * cos t) (by
    linarith [sq_nonneg (√(1 - z ^ 2) * sin t), sq_nonneg z])
  have bY := bd (x := √(1 - z ^ 2) * sin t) (by
    linarith [sq_nonneg (√(1 - z ^ 2) * cos t), sq_nonneg z])
  rw [hp1] at hu
  rw [hp1, cos_arccos bX.1 bX.2] at hX
  rw [hp2, cos_arccos bY.1 bY.2] at hY
  have hH := abs_height_sub_le hclose
  rw [← hsum] at hH
  have hrz : r * zl ≤ r * z := by gcongr
  have hD := height_diff_le hε.le hz (by linarith) hr0 hr1 hXY (by rw [hsum]; exact hab)
    (by linarith) hu hY
  constructor
  · rw [abs_le] at hH
    exact ⟨by linarith [hD.1], by linarith [hD.2]⟩
  -- longitudes
  have hP0 := abs_cos_anc_sub_le hab (hclose 0)
  have hP1 := abs_cos_anc_sub_le hab (hclose (π / 2))
  simp only [cos_zero, sin_zero, mul_one, mul_zero, add_zero, cos_pi_div_two, sin_pi_div_two,
    zero_add] at hP0 hP1
  exact arg_proj_mem hε hs hϑ' h₁ h₂ hP0 hP1 hX (by rw [← hYw']; exact hY) ht

/-- **Every tile is seen.** The pair of distances to the rim points `φ` and `φ + π/2` maps the
piece with heights in `(zl, zh]` and longitudes in `(φ - ϑ, φ + ϑ]` onto a set that contains the
image of a slightly smaller tile of the hemisphere. -/
theorem image_subset {F : IsometricFilling M} {ε : ℝ} (hF : ProfileClose F ε) (hε : 0 < ε)
    {zl zh φ ϑ r : ℝ} (hzh : zh ≤ 1) (hεz : ε ≤ 0.092 * zl) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hϑ : ϑ ≤ r * zl) (hϑ' : ϑ ≤ 0.393)
    (h₁ : -π ≤ φ - ϑ) (h₂ : φ + ϑ ≤ π) :
    rimChart '' tileSet (zl + (2.16 + 1.75 * r) * ε) (zh - (2.1 + 1.415 * r) * ε) ϑ (2.9 * ε) ⊆
      (fun p => (anc F φ p, anc F (φ + π / 2) p)) '' piece F zl zh (φ - ϑ) (φ + ϑ) := by
  rintro _ ⟨⟨z, t⟩, hq, rfl⟩
  rw [mem_tileSet] at hq
  obtain ⟨⟨hz1, hz2⟩, ht⟩ := hq
  simp only at hz1 hz2 ht
  have hrε : 0 ≤ r * ε := by positivity
  have hzz : zl ≤ z := by linarith
  have hz : 0 < z := by linarith
  have hz' : z < 1 := by linarith
  have hXY := sq_add_sq hz hz' t
  obtain ⟨p, hp1, hp2⟩ := exists_anc_eq F φ (X := √(1 - z ^ 2) * cos t)
    (Y := √(1 - z ^ 2) * sin t) (by rw [hXY]; nlinarith [sq_nonneg z])
  exact ⟨p, mem_piece_of_close hF hε hεz hr0 hr1 hϑ hϑ' h₁ h₂ hz' hz1 hz2 ht hp1 hp2,
    Prod.ext hp1 hp2⟩

end Stability

end

end
