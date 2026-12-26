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

/-- Heights of two points of the disk whose coordinates have close arccosines. -/
theorem abs_height_diff_le {ε z X Y Xw Yw : ℝ} (hε : 0 ≤ ε) (hz : 0 < z) (hεz : ε ≤ z)
    (hXY : X ^ 2 + Y ^ 2 = 1 - z ^ 2) (hw : Xw ^ 2 + Yw ^ 2 ≤ 1) (hY : |Y| ≤ z)
    (hu : |arccos X - arccos Xw| ≤ ε) (hv : |Y - Yw| ≤ ε) :
    |√(1 - (Xw ^ 2 + Yw ^ 2)) - z| ≤ 8 * ε := by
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
  have hY2 : Y ^ 2 ≤ z ^ 2 := sq_le_sq' (abs_le.1 hY).1 (abs_le.1 hY).2
  have hS2z : S ≤ 2 * z := abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
  have h1 : |T ^ 2 - S ^ 2| ≤ ε * (4 * z + ε) := by
    rw [sq_sub_sq, abs_mul, mul_comm, abs_sub_comm]
    have : |T + S| ≤ 4 * z + ε := by
      rw [abs_of_nonneg (by positivity)]
      linarith [(abs_le.1 hs).1]
    exact mul_le_mul hs this (abs_nonneg _) hε
  have h2 : |Y ^ 2 - Yw ^ 2| ≤ ε * (2 * z + ε) := by
    rw [sq_sub_sq, abs_mul, mul_comm]
    have : |Y + Yw| ≤ 2 * z + ε := by
      have e : Y + Yw = 2 * Y - (Y - Yw) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_two]
      linarith
    exact mul_le_mul hv this (abs_nonneg _) hε
  have h3 : |zw ^ 2 - z ^ 2| ≤ 8 * ε * z := by
    have e : zw ^ 2 - z ^ 2 = (T ^ 2 - S ^ 2) + (Y ^ 2 - Yw ^ 2) := by linarith
    rw [e]
    refine (abs_add_le _ _).trans ?_
    nlinarith
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ zw + z)] at h3
  have h4 : z * |zw - z| ≤ z * (8 * ε) := by
    nlinarith [mul_nonneg hzw0 (abs_nonneg (zw - z))]
  exact le_of_mul_le_mul_left h4 hz

/-- The cosines `u, v` of the distances to `0` and `π/2` determine the longitude, up to `4 ε`. -/
theorem abs_sine_sub_le {ε a b u v φ t s : ℝ} (hε : 0 ≤ ε) (hu : |u - a| ≤ ε) (hv : |v - b| ≤ ε)
    (hX : |s * cos t - (a * cos φ + b * sin φ)| ≤ ε)
    (hY : |s * sin t - (-a * sin φ + b * cos φ)| ≤ ε) (α : ℝ) :
    |(v * cos α - u * sin α) - s * sin (φ + t - α)| ≤ 4 * ε := by
  have e : (v * cos α - u * sin α) - s * sin (φ + t - α) =
      ((v - b) * cos α - (u - a) * sin α) -
      ((s * cos t - (a * cos φ + b * sin φ)) * sin (φ - α) +
        (s * sin t - (-a * sin φ + b * cos φ)) * cos (φ - α)) := by
    rw [show φ + t - α = t + (φ - α) by ring, sin_add, sin_sub, cos_sub]
    linear_combination (a * sin α - b * cos α) * sin_sq_add_cos_sq φ
  have small : ∀ {x y : ℝ}, |x| ≤ ε → |y| ≤ 1 → |x * y| ≤ ε := fun hx hy => by
    rw [abs_mul]
    calc _ ≤ ε * 1 := mul_le_mul hx hy (abs_nonneg _) hε
      _ = ε := mul_one ε
  have i1 := abs_le.1 (small hv (abs_cos_le_one α))
  have i2 := abs_le.1 (small hu (abs_sin_le_one α))
  have i3 := abs_le.1 (small hX (abs_sin_le_one (φ - α)))
  have i4 := abs_le.1 (small hY (abs_cos_le_one (φ - α)))
  rw [e, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- A longitude at distance `x` from the edge of a sector is seen. -/
theorem sine_gt {ε s x : ℝ} (hε : 0 < ε) (hs : 0 < s) (hx : 7 * ε / s < x) (hx' : x ≤ π / 2) :
    4 * ε < s * sin x := by
  have hc : 0 < 7 * ε / s := by positivity
  have h1 := mul_le_sin (hc.trans hx).le hx'
  rw [div_lt_iff₀ hs] at hx
  have hπ := pi_lt_d2
  have h2 : s * (2 / π * x) ≤ s * sin x := by gcongr
  refine lt_of_lt_of_le ?_ h2
  rw [show s * (2 / π * x) = 2 * (x * s) / π by ring, lt_div_iff₀ pi_pos]
  nlinarith

/-- **Every tile is seen.** The pair of distances to the rim points `φ` and `φ + π/2` maps the
piece with heights in `(zl, zh]` and longitudes in `(φ - ϑ, φ + ϑ]` onto a set that contains the
image of a slightly smaller tile of the hemisphere. -/
theorem image_subset {F : IsometricFilling M} {ε : ℝ} (hF : ProfileClose F ε) (hε : 0 < ε)
    {zl zh φ ϑ : ℝ} (hzl : 0 ≤ zl) (hzh : zh ≤ 1) (hϑ : ϑ ≤ zl) (hϑ' : ϑ ≤ π / 4)
    (h₁ : -π ≤ φ - ϑ) (h₂ : φ + ϑ ≤ π) :
    rimChart '' tileSet (zl + 10 * ε) (zh - 9 * ε) ϑ (7 * ε) ⊆
      (fun p => (anc F φ p, anc F (φ + π / 2) p)) '' piece F zl zh (φ - ϑ) (φ + ϑ) := by
  rintro _ ⟨⟨z, t⟩, hq, rfl⟩
  rw [mem_tileSet] at hq
  obtain ⟨⟨hz1, hz2⟩, ht⟩ := hq
  simp only at hz1 hz2 ht
  have hz : 0 < z := by linarith
  have hz' : z < 1 := by linarith
  have hs := sqrt_pos.2 (one_sub_sq_pos hz hz')
  have hs1 : √(1 - z ^ 2) ≤ 1 := sqrt_le_one.2 (by nlinarith [sq_nonneg z])
  have hXY := sq_add_sq hz hz' t
  have hYt := abs_Y_le (z := z) t
  obtain ⟨p, hp1, hp2⟩ := exists_anc_eq F φ (X := √(1 - z ^ 2) * cos t)
    (Y := √(1 - z ^ 2) * sin t) (by rw [hXY]; nlinarith [sq_nonneg z])
  refine ⟨p, ?_, Prod.ext hp1 hp2⟩
  have hc : 0 < 7 * ε / √(1 - z ^ 2) := by positivity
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
    abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  have bX := bd (x := √(1 - z ^ 2) * cos t) (by
    nlinarith [sq_nonneg (√(1 - z ^ 2) * sin t), sq_nonneg z])
  have bY := bd (x := √(1 - z ^ 2) * sin t) (by
    nlinarith [sq_nonneg (√(1 - z ^ 2) * cos t), sq_nonneg z])
  rw [hp1] at hu
  rw [hp1, cos_arccos bX.1 bX.2] at hX
  rw [hp2, cos_arccos bY.1 bY.2] at hY
  have hH := abs_height_sub_le hclose
  rw [← hsum] at hH
  have hD := abs_height_diff_le hε.le hz (by linarith) hXY (by rw [hsum]; exact hab)
    (by linarith) hu hY
  constructor
  · rw [abs_le] at hH hD
    exact ⟨by linarith, by linarith⟩
  -- longitudes
  have hP0 := abs_cos_anc_sub_le hab (hclose 0)
  have hP1 := abs_cos_anc_sub_le hab (hclose (π / 2))
  simp only [cos_zero, sin_zero, mul_one, mul_zero, add_zero, cos_pi_div_two, sin_pi_div_two,
    zero_add] at hP0 hP1
  have key := fun α => abs_sine_sub_le (φ := φ) (t := t) (s := √(1 - z ^ 2)) hε.le hP0 hP1
    hX (by rw [← hYw']; exact hY) α
  have big := fun x => sine_gt (x := x) hε hs
  have ht' := abs_lt.1 ht
  have k1 := abs_le.1 (key (φ - ϑ))
  have k2 := abs_le.1 (key (φ + ϑ))
  have b1 := big (t + ϑ) (by linarith) (by linarith)
  have b2 := big (ϑ - t) (by linarith) (by linarith)
  rw [show φ + t - (φ - ϑ) = t + ϑ by ring] at k1
  rw [show φ + t - (φ + ϑ) = -(ϑ - t) by ring, sin_neg] at k2
  have hϑ0 : 0 ≤ ϑ := (abs_nonneg t).trans (by linarith)
  refine arg_mem_of_signs h₁ (by linarith) h₂ ?_ ?_
  · change 0 < cos (anc F (π / 2) p) * cos (φ - ϑ) - cos (anc F 0 p) * sin (φ - ϑ)
    linarith
  · change cos (anc F (π / 2) p) * cos (φ + ϑ) - cos (anc F 0 p) * sin (φ + ϑ) < 0
    linarith

end Stability

end

end
