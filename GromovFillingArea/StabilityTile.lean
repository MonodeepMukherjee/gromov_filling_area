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
the same distances to the rim, up to `ε`. For such a filling, two rim points `φ` and `φ + π/2` give
a chart: the pair of distances to them.

* The cosines of the two distances map the rim *exactly* to the unit circle, so they cover the disk
  by `disk_covered_of_no_retraction`. Hence every point of the disk is the *exact* image of some
  point `p` of the filling (`exists_anc_eq`).
* `sector F φ ϑ w` is the set of points that this chart places at height at least `w` and at a
  longitude within `ϑ` of `φ`. Points are assigned to the first sector of a list that has them.
* If the chart at `φ` places `p` well after an earlier sector, then `p` is not in that sector, even
  when seen in the chart of that sector (`not_mem_sector`, `not_mem_higher`). So a tile only loses
  a strip along the sides that it shares with earlier tiles.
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

/-! ### Heights -/

/-- A lower bound for a height from a bound for its square. -/
theorem height_lower {ε z zw r : ℝ} (hε : 0 ≤ ε) (hz : 0 < z) (hεz : ε ≤ 0.0794 * z)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hzw : 0 ≤ zw)
    (h : z ^ 2 - zw ^ 2 ≤ ε * (2 * z * (1.0794 + 1.4143 * r))) :
    z - (1.131 + 1.68 * r) * ε ≤ zw := by
  by_contra hlt
  push Not at hlt
  have h7 : 2 * (1.0794 + 1.4143 * r) ≤
      2 * (1.131 + 1.68 * r) - (1.131 + 1.68 * r) ^ 2 * 0.0794 := by nlinarith
  have hD0 : 0 < 1.131 + 1.68 * r := by positivity
  generalize 1.131 + 1.68 * r = D at *
  have h1 : zw ^ 2 < (z - D * ε) ^ 2 := pow_lt_pow_left₀ hlt hzw two_ne_zero
  have h2 : D ^ 2 * ε * ε ≤ D ^ 2 * ε * (0.0794 * z) := by gcongr
  have h3 : ε * z * (2 * (1.0794 + 1.4143 * r)) ≤ ε * z * (2 * D - D ^ 2 * 0.0794) := by gcongr
  linarith

/-- Heights of two points of the disk whose coordinates have close arccosines. -/
theorem abs_height_sq_sub_le {ε z X Y Xw Yw : ℝ} (hε : 0 ≤ ε) (hz : 0 ≤ z)
    (hXY : X ^ 2 + Y ^ 2 = 1 - z ^ 2) (hw : Xw ^ 2 + Yw ^ 2 ≤ 1) (hY : |Y| ≤ z)
    (hu : |arccos X - arccos Xw| ≤ ε) (hv : |Y - Yw| ≤ ε) :
    |(1 - (Xw ^ 2 + Yw ^ 2)) - z ^ 2| ≤ ε * (2 * z + 2.8286 * |Y| + 2 * ε) := by
  have hs := (abs_sin_sub_le (arccos X) (arccos Xw)).trans hu
  rw [sin_arccos, sin_arccos] at hs
  set S := √(1 - X ^ 2) with hS
  set T := √(1 - Xw ^ 2) with hT
  have hS2 : S ^ 2 = 1 - X ^ 2 := sq_sqrt (by nlinarith [sq_nonneg Y, sq_nonneg z])
  have hT2 : T ^ 2 = 1 - Xw ^ 2 := sq_sqrt (by nlinarith [sq_nonneg Yw])
  have hS0 : 0 ≤ S := sqrt_nonneg _
  have hT0 : 0 ≤ T := sqrt_nonneg _
  have hY0 := abs_nonneg Y
  have hSz : S ≤ z + 0.4143 * |Y| := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [sq_abs Y, mul_le_mul_of_nonneg_left hY hY0]
  have h1 : |T ^ 2 - S ^ 2| ≤ ε * (2 * S + ε) := by
    rw [sq_sub_sq, abs_mul, mul_comm, abs_sub_comm]
    have : |T + S| ≤ 2 * S + ε := by
      rw [abs_of_nonneg (by positivity)]
      linarith [(abs_le.1 hs).1]
    exact mul_le_mul hs this (abs_nonneg _) hε
  have h2 : |Y ^ 2 - Yw ^ 2| ≤ ε * (2 * |Y| + ε) := by
    rw [sq_sub_sq, abs_mul, mul_comm]
    have : |Y + Yw| ≤ 2 * |Y| + ε := by
      have e : Y + Yw = 2 * Y - (Y - Yw) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_two]
      linarith
    exact mul_le_mul hv this (abs_nonneg _) hε
  have e : (1 - (Xw ^ 2 + Yw ^ 2)) - z ^ 2 = (T ^ 2 - S ^ 2) + (Y ^ 2 - Yw ^ 2) := by linarith
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) hε

/-- A point at height `z`, well below `W`, is not close to a point at height `W`. -/
theorem height_gap {ε W r z H : ℝ} (hε : 0 < ε) (hεW : ε ≤ 0.0794 * W) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hz : 0 ≤ z) (hzW : z ≤ W - (2.18 + 2.274 * r) * ε)
    (h1 : H ≤ z ^ 2 + ε * (2 * z + 1.4143 * (r * W) + 2 * ε))
    (h2 : (W - (1.131 + 1.344 * r) * ε) ^ 2 ≤ H) : False := by
  set B := W - (2.18 + 2.274 * r) * ε with hB
  have h3 : z ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hz hzW 2
  have h4 : ε * (2 * z) ≤ ε * (2 * B) := by gcongr
  have hW : 0 < W := by linarith
  -- after division by `ε`
  have h5 : (1.049 + 0.93 * r) * (2 * W - (3.311 + 3.618 * r) * ε) ≤
      2 * B + 1.4143 * (r * W) + 2 * ε := by
    refine le_of_mul_le_mul_left ?_ hε
    rw [hB] at *
    linarith
  have h6 : 0 ≤ (0.0794 * W - ε) * ((1.049 + 0.93 * r) * (3.311 + 3.618 * r) -
      2 * (2.18 + 2.274 * r) + 2) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith
  have h7 : 0 < W * ((1.049 + 0.93 * r) * (2 - 0.0794 * (3.311 + 3.618 * r)) -
      2 + 0.0794 * 2 * (2.18 + 2.274 * r) - 1.4143 * r - 0.0794 * 2) := by
    refine mul_pos hW ?_
    nlinarith [mul_nonneg hr0 (sub_nonneg.2 hr1)]
  rw [hB] at h5
  linarith

/-! ### Longitudes -/

/-- `|cos α| + |sin α| ≤ √2`. -/
theorem abs_cos_add_abs_sin_le (α : ℝ) : |cos α| + |sin α| ≤ 1.4143 := by
  refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
  nlinarith [sq_nonneg (|cos α| - |sin α|), sq_abs (cos α), sq_abs (sin α), sin_sq_add_cos_sq α]

/-- Two frames `φ'` and `φ' + ρ` see the same point `(a, b)`, each up to `ε`. -/
theorem abs_frame_sub_le {ε a b u v φ' ρ t s : ℝ}
    (hu : |u - (a * cos φ' + b * sin φ')| ≤ ε) (hv : |v - (-a * sin φ' + b * cos φ')| ≤ ε)
    (hX : |s * cos t - (a * cos (φ' + ρ) + b * sin (φ' + ρ))| ≤ ε)
    (hY : |s * sin t - (-a * sin (φ' + ρ) + b * cos (φ' + ρ))| ≤ ε) (γ : ℝ) :
    |(v * cos γ - u * sin γ) - s * sin (t + (ρ - γ))| ≤
      ((|cos γ| + |sin γ|) + (|cos (ρ - γ)| + |sin (ρ - γ)|)) * ε := by
  have e : (v * cos γ - u * sin γ) - s * sin (t + (ρ - γ)) =
      ((v - (-a * sin φ' + b * cos φ')) * cos γ - (u - (a * cos φ' + b * sin φ')) * sin γ) -
      ((s * cos t - (a * cos (φ' + ρ) + b * sin (φ' + ρ))) * sin (ρ - γ) +
        (s * sin t - (-a * sin (φ' + ρ) + b * cos (φ' + ρ))) * cos (ρ - γ)) := by
    have e1 : a * cos (φ' + ρ) * sin (ρ - γ) - a * sin (φ' + ρ) * cos (ρ - γ) =
        -a * sin (φ' + γ) := by
      rw [show φ' + γ = (φ' + ρ) - (ρ - γ) by ring, sin_sub (φ' + ρ)]; ring
    have e2 : b * sin (φ' + ρ) * sin (ρ - γ) + b * cos (φ' + ρ) * cos (ρ - γ) =
        b * cos (φ' + γ) := by
      rw [show φ' + γ = (φ' + ρ) - (ρ - γ) by ring, cos_sub (φ' + ρ)]; ring
    rw [sin_add t]
    rw [sin_add φ' γ] at e1
    rw [cos_add φ' γ] at e2
    linear_combination -e1 - e2
  have small : ∀ {x y : ℝ}, |x| ≤ ε → |x * y| ≤ ε * |y| := fun hx => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have i1 := abs_le.1 (small (y := cos γ) hv)
  have i2 := abs_le.1 (small (y := sin γ) hu)
  have i3 := abs_le.1 (small (y := sin (ρ - γ)) hX)
  have i4 := abs_le.1 (small (y := cos (ρ - γ)) hY)
  rw [e, abs_le]
  constructor <;> linarith

/-- The width of the strip that is lost at a side of a tile, divided by `ε`. -/
def edge (ϑ : ℝ) : ℝ := 2 + 2.35 * ϑ

/-- A longitude at distance `x` from the side of a sector is seen. -/
theorem sine_near {ε s x ϑ : ℝ} (hε : 0 < ε) (hs : 0 < s) (hϑ0 : 0 < ϑ) (hϑ : ϑ ≤ 0.393)
    (h : edge ϑ * ε / s < x) (hx : x ≤ 2 * ϑ) :
    2 * (|cos ϑ| + |sin ϑ|) * ε < s * sin x := by
  have hπ := pi_gt_three
  have hE : 0 < edge ϑ := by unfold edge; positivity
  set y := edge ϑ * ε / s with hy
  have hy0 : 0 < y := by positivity
  have hys : s * y = edge ϑ * ε := by rw [hy]; field_simp
  have h1 : sin y ≤ sin x := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h).le
  have h2 := sin_gt_sub_cube hy0
  have h3 : y * (1 - 2 / 3 * ϑ ^ 2) ≤ y - y ^ 3 / 6 := by
    have : y ^ 2 ≤ (2 * ϑ) ^ 2 := pow_le_pow_left₀ hy0.le (by linarith) 2
    nlinarith
  have h4 : s * (y * (1 - 2 / 3 * ϑ ^ 2)) < s * sin x := by
    gcongr
    linarith
  have h5 := (abs_le.1 (cos_bound (x := ϑ) (by rw [abs_of_pos hϑ0]; linarith))).2
  have h6 := (abs_le.1 (sin_bound (x := ϑ) (by rw [abs_of_pos hϑ0]; linarith))).2
  rw [abs_of_pos hϑ0] at h5 h6
  have h7 : 2 * (cos ϑ + sin ϑ) ≤ edge ϑ * (1 - 2 / 3 * ϑ ^ 2) := by
    unfold edge
    have q2 : ϑ * ϑ ^ 1 ≤ ϑ * 0.393 := by gcongr; simpa using hϑ
    have q3 : ϑ * ϑ ^ 2 ≤ ϑ * 0.393 ^ 2 := by gcongr
    have q4 : ϑ * ϑ ^ 3 ≤ ϑ * 0.393 ^ 3 := by gcongr
    have q5 : ϑ * ϑ ^ 4 ≤ ϑ * 0.393 ^ 4 := by gcongr
    norm_num at q2 q3 q4 q5
    linarith
  have hc : 0 ≤ cos ϑ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsn : 0 ≤ sin ϑ := sin_nonneg_of_nonneg_of_le_pi hϑ0.le (by linarith)
  rw [abs_of_nonneg hc, abs_of_nonneg hsn]
  calc _ ≤ edge ϑ * (1 - 2 / 3 * ϑ ^ 2) * ε := by gcongr
    _ = s * (y * (1 - 2 / 3 * ϑ ^ 2)) := by rw [← mul_assoc, hys]; ring
    _ < _ := h4

/-- Longitudes that are at least a full sector away are seen. -/
theorem sine_far {ε s x ϑ : ℝ} (hε : 0 < ε) (hs : 0 < s) (hϑ0 : 0 < ϑ) (hϑ : ϑ ≤ 0.393)
    (hsϑ : 2.02 * ε ≤ s * ϑ) (hx1 : 2 * ϑ ≤ x) (hx2 : x ≤ π / 2 + 0.913) :
    2.8286 * ε < s * sin x := by
  have hπ := pi_gt_three
  rcases le_or_gt x (π / 2) with h | h
  · have h1 : sin (2 * ϑ) ≤ sin x := sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hx1
    have h2 := sin_gt_sub_cube (x := 2 * ϑ) (by positivity)
    have h3 : 1.79 * ϑ ≤ sin (2 * ϑ) := by
      have q3 : ϑ * ϑ ^ 2 ≤ ϑ * 0.393 ^ 2 := by gcongr
      norm_num at q3
      linarith
    have h4 : s * (1.79 * ϑ) ≤ s * sin x := by gcongr; linarith
    linarith
  · have hs5 : 5.13 * ε ≤ s := by
      have : s * ϑ ≤ s * 0.393 := by gcongr
      linarith
    have h1 : cos 0.913 ≤ sin x := by
      rw [show x = (x - π / 2) + π / 2 by ring, sin_add_pi_div_two]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have h2 := one_sub_sq_div_two_le_cos (x := 0.913)
    have h3 : s * 0.58 ≤ s * sin x := by
      gcongr
      norm_num at h1 h2 ⊢
      linarith
    linarith

/-- The two cases together, for the sector `n` steps away. -/
theorem sine_step {ε s t ϑ : ℝ} (hε : 0 < ε) (hs : 0 < s) (hϑ0 : 0 < ϑ) (hϑ : ϑ ≤ 0.393)
    (hsϑ : 2.02 * ε ≤ s * ϑ) (ht : |t| ≤ ϑ) {n : ℕ} (hn : 1 ≤ n)
    (h1 : n = 1 → edge ϑ * ε / s < t + ϑ) (hβ : (2 * n - 1) * ϑ ≤ π / 2 + 0.52) :
    ((|cos ϑ| + |sin ϑ|) + (|cos ((2 * n - 1) * ϑ)| + |sin ((2 * n - 1) * ϑ)|)) * ε <
      s * sin (t + (2 * n - 1) * ϑ) := by
  have ht' := abs_le.1 ht
  rcases hn.eq_or_lt with h | h
  · rw [← h]
    have e : (2 * ((1 : ℕ) : ℝ) - 1) * ϑ = ϑ := by norm_num
    rw [e]
    have := sine_near hε hs hϑ0 hϑ (h1 h.symm) (by linarith)
    linarith
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    have h3 := sine_far (x := t + (2 * n - 1) * ϑ) hε hs hϑ0 hϑ hsϑ (by nlinarith) (by linarith)
    refine lt_of_le_of_lt ?_ h3
    gcongr
    linarith [abs_cos_add_abs_sin_le ϑ, abs_cos_add_abs_sin_le ((2 * n - 1) * ϑ)]

/-- **Greedy assignment, longitudes.** A point of sector `i` that keeps its distance from the
earlier neighbours is not in the sector `n` steps before, even when seen from there. The sectors
have half-width `ϑ = π / m`. The right side matters only if that sector is also the next one. -/
theorem not_mem_sector {ε a b u v φ' t s ϑ : ℝ} {n m : ℕ} (hε : 0 < ε) (hs : 0 < s) (hϑ0 : 0 < ϑ)
    (hϑ : ϑ ≤ 0.393) (hsϑ : 2.02 * ε ≤ s * ϑ) (hm : m * ϑ = π) (hn : 1 ≤ n) (hnm : n < m)
    (ht : |t| ≤ ϑ) (hl : edge ϑ * ε / s < t + ϑ) (hr : n + 1 = m → edge ϑ * ε / s < -t + ϑ)
    (hu : |u - (a * cos φ' + b * sin φ')| ≤ ε) (hv : |v - (-a * sin φ' + b * cos φ')| ≤ ε)
    (hX : |s * cos t - (a * cos (φ' + 2 * n * ϑ) + b * sin (φ' + 2 * n * ϑ))| ≤ ε)
    (hY : |s * sin t - (-a * sin (φ' + 2 * n * ϑ) + b * cos (φ' + 2 * n * ϑ))| ≤ ε) :
    ¬ |v| * cos ϑ ≤ u * sin ϑ := by
  intro hmem
  have hπ := pi_gt_three
  have hsin : 0 < sin ϑ := sin_pos_of_pos_of_lt_pi hϑ0 (by linarith)
  have hcos : 0 ≤ cos ϑ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hv1 : v * cos ϑ ≤ u * sin ϑ := (mul_le_mul_of_nonneg_right (le_abs_self v) hcos).trans hmem
  have hv2 : -v * cos ϑ ≤ u * sin ϑ :=
    (mul_le_mul_of_nonneg_right (neg_le_abs v) hcos).trans hmem
  have E := fun γ => abs_le.1 (abs_frame_sub_le hu hv hX hY γ)
  rcases le_or_gt ((2 * n - 1) * ϑ) (π / 2 + 0.52) with h1 | h1
  · -- seen beyond the left side
    have k1 := sine_step hε hs hϑ0 hϑ hsϑ ht hn (fun _ => hl) h1
    have k2 := (E ϑ).1
    rw [show 2 * n * ϑ - ϑ = (2 * n - 1) * ϑ by ring] at k2
    linarith
  obtain ⟨l, hl', hl1⟩ : ∃ l : ℕ, n + l = m ∧ 1 ≤ l := ⟨m - n, by omega, by omega⟩
  have hlm : (n : ℝ) * ϑ + l * ϑ = π := by rw [← hm, ← hl']; push_cast; ring
  rcases le_or_gt ((2 * l - 1) * ϑ) (π / 2 + 0.52) with h2 | h2
  · -- seen beyond the right side
    have k1 := sine_step (t := -t) hε hs hϑ0 hϑ hsϑ (by rwa [abs_neg]) hl1
      (fun h => hr (by omega)) h2
    have k2 := (E (π - ϑ)).1
    have e : 2 * n * ϑ - (π - ϑ) = π - (2 * l - 1) * ϑ := by linarith
    rw [e, cos_pi_sub, sin_pi_sub, cos_pi_sub, sin_pi_sub, abs_neg, abs_neg,
      show t + (π - (2 * l - 1) * ϑ) = π - (-t + (2 * l - 1) * ϑ) by ring, sin_pi_sub] at k2
    linarith
  · -- seen on the opposite side of the disk
    have ht' := abs_le.1 ht
    have k2 := (E (π / 2)).1
    have hs5 : 5.13 * ε ≤ s := by
      have : s * ϑ ≤ s * 0.393 := by gcongr
      linarith
    have k3 := abs_cos_add_abs_sin_le (2 * n * ϑ - π / 2)
    have k4 : 0.479 ≤ sin (t + (2 * n * ϑ - π / 2)) := by
      set w := t + (2 * n * ϑ - π / 2) with hw
      have hw1 : 0.52 ≤ w := by linarith
      have hw2 : w ≤ π - 0.52 := by linarith
      have h3 := sin_gt_sub_cube (x := 0.52) (by norm_num)
      have h4 : sin 0.52 ≤ sin w := by
        rcases le_or_gt w (π / 2) with h | h
        · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hw1
        · rw [← sin_pi_sub w]
          exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      norm_num at h3 h4 ⊢
      linarith
    have k5 : s * 0.479 ≤ s * sin (t + (2 * n * ϑ - π / 2)) := by gcongr
    have k6 : (|cos (2 * n * ϑ - π / 2)| + |sin (2 * n * ϑ - π / 2)|) * ε ≤ 1.4143 * ε := by
      gcongr
    rw [cos_pi_div_two, sin_pi_div_two, abs_zero, abs_one] at k2
    have k7 : u < 0 := by linarith
    nlinarith

/-! ### Sectors of the filling -/

/-- The points at height at least `w` and longitude within `ϑ` of `φ`, seen from `φ`, `φ + π/2`. -/
def sector (F : IsometricFilling M) (φ ϑ w : ℝ) : Set M :=
  {p | |cos (anc F (φ + π / 2) p)| * cos ϑ ≤ cos (anc F φ p) * sin ϑ ∧
    w ^ 2 ≤ 1 - (cos (anc F φ p) ^ 2 + cos (anc F (φ + π / 2) p) ^ 2)}

theorem measurableSet_sector (F : IsometricFilling M) (φ ϑ w : ℝ) :
    MeasurableSet (sector F φ ϑ w) := by
  have h1 := continuous_cos.comp (lipschitz_anc F φ).continuous
  have h2 := continuous_cos.comp (lipschitz_anc F (φ + π / 2)).continuous
  exact ((isClosed_le (h2.abs.mul continuous_const) (h1.mul continuous_const)).inter
    (isClosed_le continuous_const
      (continuous_const.sub ((h1.pow 2).add (h2.pow 2))))).measurableSet

theorem cos_anc_of_eq {F : IsometricFilling M} {φ X : ℝ} {p : M} (hX : X ^ 2 ≤ 1)
    (h : anc F φ p = arccos X) : cos (anc F φ p) = X := by
  have := abs_le.1 ((abs_le_one_iff_mul_self_le_one (a := X)).2 (by rwa [← sq]))
  rw [h, cos_arccos this.1 this.2]

theorem disk_coords {z : ℝ} (hz : 0 < z) (hz' : z < 1) (t : ℝ) :
    (√(1 - z ^ 2) * cos t) ^ 2 ≤ 1 ∧ (√(1 - z ^ 2) * sin t) ^ 2 ≤ 1 := by
  have h := sq_add_sq hz hz' t
  have := sq_nonneg z
  exact ⟨by linarith [sq_nonneg (√(1 - z ^ 2) * sin t)],
    by linarith [sq_nonneg (√(1 - z ^ 2) * cos t)]⟩

/-- A point lies in its own sector. -/
theorem mem_sector_self {F : IsometricFilling M} {φ ϑ w z t : ℝ} {p : M} (hw : 0 ≤ w)
    (hwz : w ≤ z) (hz : 0 < z) (hz' : z < 1) (hϑ : ϑ ≤ 0.393) (ht : |t| ≤ ϑ)
    (hX : cos (anc F φ p) = √(1 - z ^ 2) * cos t)
    (hY : cos (anc F (φ + π / 2) p) = √(1 - z ^ 2) * sin t) : p ∈ sector F φ ϑ w := by
  have hπ := pi_gt_three
  have ht0 := abs_nonneg t
  constructor
  · rw [hX, hY, abs_mul, abs_of_nonneg (sqrt_nonneg _),
      abs_sin_eq_sin_abs_of_abs_le_pi (by linarith), ← cos_abs t]
    have h : 0 ≤ sin (ϑ - |t|) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [sin_sub] at h
    have := mul_nonneg (sqrt_nonneg (1 - z ^ 2)) h
    linarith
  · rw [hX, hY, sq_add_sq hz hz']
    have := pow_le_pow_left₀ hw hwz 2
    linarith

/-- The coordinates of a partner in the frame `φ`. -/
theorem partner_frame {F : IsometricFilling M} {ε a b : ℝ} {p : M} (hab : a ^ 2 + b ^ 2 ≤ 1)
    (h : ∀ t : ℝ, |dist (F.ι (t : Circle2Pi)) p - arccos (a * cos t + b * sin t)| ≤ ε) (φ : ℝ) :
    |anc F φ p - arccos (a * cos φ + b * sin φ)| ≤ ε ∧
      |cos (anc F φ p) - (a * cos φ + b * sin φ)| ≤ ε ∧
      |cos (anc F (φ + π / 2) p) - (-a * sin φ + b * cos φ)| ≤ ε := by
  refine ⟨abs_anc_sub_le (h φ), abs_cos_anc_sub_le hab (h φ), ?_⟩
  have h1 := abs_cos_anc_sub_le hab (h (φ + π / 2))
  rwa [cos_add_pi_div_two, sin_add_pi_div_two,
    show a * -sin φ + b * cos φ = -a * sin φ + b * cos φ by ring] at h1

theorem frame_sq (a b φ : ℝ) :
    (a * cos φ + b * sin φ) ^ 2 + (-a * sin φ + b * cos φ) ^ 2 = a ^ 2 + b ^ 2 := by
  linear_combination (a ^ 2 + b ^ 2) * sin_sq_add_cos_sq φ

/-- A partner of a point of a sector of height `w'` is not much lower than `w'`. -/
theorem partner_height_ge {F : IsometricFilling M} {ε a b φ ϑ w r : ℝ} {p : M} (hε : 0 < ε)
    (hab : a ^ 2 + b ^ 2 ≤ 1)
    (h : ∀ t : ℝ, |dist (F.ι (t : Circle2Pi)) p - arccos (a * cos t + b * sin t)| ≤ ε)
    (hw : 0 < w) (hεw : ε ≤ 0.0794 * w) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hϑ0 : 0 < ϑ)
    (hϑ : ϑ ≤ 0.393) (hϑr : ϑ ≤ r * w) (hp : p ∈ sector F φ ϑ w) :
    w - (1.131 + 1.68 * r) * ε ≤ √(1 - (a ^ 2 + b ^ 2)) := by
  have hπ := pi_gt_three
  obtain ⟨hu, -, hv⟩ := partner_frame hab h φ
  obtain ⟨h1, h2⟩ := hp
  have hacos : arccos (cos (anc F φ p)) = anc F φ p :=
    arccos_cos (anc_mem F φ p).1 (anc_mem F φ p).2
  rw [← hacos] at hu
  generalize cos (anc F φ p) = X at *
  generalize cos (anc F (φ + π / 2) p) = Y at *
  set z := √(1 - (X ^ 2 + Y ^ 2)) with hz
  have hz2 : z ^ 2 = 1 - (X ^ 2 + Y ^ 2) := sq_sqrt (by nlinarith)
  have hwz : w ≤ z := le_sqrt_of_sq_le h2
  have hz0 : 0 < z := hw.trans_le hwz
  have hsin : 0 < sin ϑ := sin_pos_of_pos_of_lt_pi hϑ0 (by linarith)
  have hcos : 0 ≤ cos ϑ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hYs : |Y| ≤ sin ϑ := by
    refine (abs_le_of_sq_le_sq' ?_ hsin.le).2
    have h3 : (|Y| * cos ϑ) ^ 2 ≤ (X * sin ϑ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h4 : X ^ 2 + Y ^ 2 ≤ 1 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (sin ϑ))
    rw [mul_pow, mul_pow, sq_abs, cos_sq'] at h3
    rw [sq_abs]
    linarith
  have hYr : |Y| ≤ r * z := by
    have : r * w ≤ r * z := by gcongr
    linarith [sin_le hϑ0.le]
  have hYz : |Y| ≤ z := hYr.trans (mul_le_of_le_one_left hz0.le hr1)
  have k := abs_height_sq_sub_le hε.le hz0.le (by linarith) (by rw [frame_sq]; exact hab) hYz hu hv
  rw [frame_sq] at k
  have k1 := (abs_le.1 k).1
  have k2 : ε * (2 * z + 2.8286 * |Y| + 2 * ε) ≤ ε * (2 * z * (1.0794 + 1.4143 * r)) := by
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    linarith
  have he : √(1 - (a ^ 2 + b ^ 2)) ^ 2 = 1 - (a ^ 2 + b ^ 2) := sq_sqrt (by linarith)
  have k3 := height_lower hε.le hz0 (by linarith) hr0 hr1 (sqrt_nonneg (1 - (a ^ 2 + b ^ 2)))
    (by rw [he]; linarith)
  linarith

/-- **Greedy assignment, heights.** A point placed well below the height `W ≤ w'` is not in a
sector of height `w'`, even when seen from there. -/
theorem not_mem_higher {F : IsometricFilling M} {ε : ℝ} (hF : ProfileClose F ε) (hε : 0 < ε)
    {φ φ' ϑ' w' W r r' z t : ℝ} {p : M} (hεW : ε ≤ 0.0794 * W) (hWw : W ≤ w')
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr0' : 0 ≤ r') (hr1' : r' ≤ 1) (hrr : 1.68 * r' ≤ 1.344 * r)
    (hϑ0' : 0 < ϑ') (hϑ' : ϑ' ≤ 0.393) (hϑr' : ϑ' ≤ r' * w') (hz : 0 < z) (hz' : z < 1)
    (htz : |t| ≤ z) (ht : |t| ≤ r * W / 2) (hzW : z ≤ W - (2.18 + 2.274 * r) * ε)
    (hp1 : anc F φ p = arccos (√(1 - z ^ 2) * cos t))
    (hY : cos (anc F (φ + π / 2) p) = √(1 - z ^ 2) * sin t) : p ∉ sector F φ' ϑ' w' := by
  intro hp
  obtain ⟨a, b, hab, hclose⟩ := exists_partner hF p
  have hW : 0 < W := by linarith
  have k1 := partner_height_ge hε hab hclose (hW.trans_le hWw) (by linarith) hr0' hr1' hϑ0' hϑ'
    hϑr' hp
  obtain ⟨hu, -, hv⟩ := partner_frame hab hclose φ
  rw [hp1] at hu
  rw [hY] at hv
  have hYt := abs_Y_le (z := z) t
  have k2 := abs_height_sq_sub_le hε.le hz.le (sq_add_sq hz hz' t) (by rw [frame_sq]; exact hab)
    (hYt.trans htz) hu hv
  rw [frame_sq] at k2
  have k3 : ε * (2 * z + 2.8286 * |√(1 - z ^ 2) * sin t| + 2 * ε) ≤
      ε * (2 * z + 1.4143 * (r * W) + 2 * ε) := by
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    linarith
  refine height_gap (H := 1 - (a ^ 2 + b ^ 2)) hε hεW hr0 hr1 hz.le hzW
    (by linarith [(abs_le.1 k2).2]) ?_
  have hrε : r * ε ≤ ε := mul_le_of_le_one_left hε.le hr1
  have hrr' : 1.68 * r' * ε ≤ 1.344 * r * ε := by gcongr
  calc (W - (1.131 + 1.344 * r) * ε) ^ 2 ≤ √(1 - (a ^ 2 + b ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = _ := sq_sqrt (by linarith)

end Stability

end

end
