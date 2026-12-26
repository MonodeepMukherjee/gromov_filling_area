/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.StabilityTile
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Level arcs of a rim distance on the hemisphere

Fix a rim point `φ + π/2`. The points of the hemisphere at distance `π/2 - w` from it form an arc,
a half circle of radius `cos w` with parameter `θ` (`θ = 0` on the rim, `θ = π/2` at the top). In
the frame of `φ` its points are `(cos w cos θ, sin w, cos w sin θ)`.

* `arcDist β w θ` is the distance from such a point to the rim point `φ + β`.
* `arcDist_sub_ge`: for the right `β = tilt w m a`, the distances to `φ + β` along the piece
  `[m - a, m + a]` of the arc grow like the arc length, up to `2 (1 - cos w) (tan a - a)`. The rim
  point is the one on the great circle through both ends, so the loss is the difference of arc and
  chord. It is cubic in `a` and carries the factor `1 - cos w ≤ w²/2`.
* `integral_arc`: the arcs inside the sector `|longitude - φ| < η` have total area `2η`.
-/

open MeasureTheory Set Real InnerProductGeometry

@[expose] public section

noncomputable section

namespace Stability

/-! ### Elementary inequalities -/

theorem abs_arctan_sub_le (x y : ℝ) : |arctan x - arctan y| ≤ |x - y| := by
  have h : LipschitzWith 1 arctan := lipschitzWith_of_nnNorm_deriv_le differentiable_arctan
    fun x => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.deriv_arctan, NNReal.coe_one, norm_eq_abs,
        abs_of_pos (by positivity), div_le_one (by positivity)]
      nlinarith [sq_nonneg x]
  simpa [Real.dist_eq] using h.dist_le_mul x y

/-- The sine lies below its tangent at `a`. -/
theorem sin_sub_le {a h : ℝ} (h0 : 0 ≤ h) (hlt : h ≤ a) (ha' : a < π / 2) :
    sin (a - h) ≤ sin a - h * cos a := by
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, ha'⟩
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : h * cos h ≤ sin h := by
    have := le_tan h0 (by linarith)
    rwa [tan_eq_sin_div_cos, le_div_iff₀ hch] at this
  have h2 : 0 ≤ sin (a - h) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [sin_sub] at h2 ⊢
  have h3 : 0 ≤ cos h * (sin a * (1 - cos h) - cos a * (h - sin h)) := by
    have k1 := mul_nonneg h2 (sub_nonneg.2 (cos_le_one h))
    have k2 := mul_le_mul_of_nonneg_left h1 hc.le
    nlinarith
  have h4 := nonneg_of_mul_nonneg_right h3 hch
  linarith

/-- The function `arcsin (ρ sin a)` of `ρ` lies above its tangent at `ρ = 1`. -/
theorem chord_ge {a ρ : ℝ} (ha : 0 ≤ a) (ha' : a < π / 2) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    ρ * a - (1 - ρ) * (tan a - a) ≤ arcsin (ρ * sin a) := by
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, ha'⟩
  have hs : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
  have ht : 0 ≤ tan a := by rw [tan_eq_sin_div_cos]; positivity
  set h := (1 - ρ) * tan a with hh
  have h0 : 0 ≤ h := mul_nonneg (by linarith) ht
  rw [show ρ * a - (1 - ρ) * (tan a - a) = a - h by rw [hh]; ring]
  rcases le_or_gt a h with hle | hlt
  · exact le_trans (by linarith) (arcsin_nonneg.2 (by positivity))
  have hρs : ρ * sin a ≤ 1 := (mul_le_of_le_one_left hs hρ').trans (sin_le_one a)
  rw [le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ⟨by linarith [mul_nonneg hρ hs], hρs⟩]
  have e : h * cos a = (1 - ρ) * sin a := by
    rw [hh, tan_eq_sin_div_cos]; field_simp
  linarith [sin_sub_le h0 hlt.le ha']

theorem tan_sub_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.7854) : tan a - a ≤ 0.56 * a ^ 3 := by
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have h1 := (abs_le.1 (cos_bound (x := a) (by rw [abs_of_nonneg ha]; linarith))).1
  have h2 := (abs_le.1 (sin_bound (x := a) (by rw [abs_of_nonneg ha]; linarith))).2
  rw [abs_of_nonneg ha] at h1 h2
  rw [tan_eq_sin_div_cos, sub_le_iff_le_add, div_le_iff₀ hc]
  have h3 : (0.56 * a ^ 3 + a) * (1 - a ^ 2 / 2 - a ^ 4 * (5 / 96)) ≤
      (0.56 * a ^ 3 + a) * cos a := by
    refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have q : a ^ 2 ≤ 0.61686 := by nlinarith
  have q3 : 0 ≤ a ^ 3 := by positivity
  have k : a - a ^ 3 / 6 + a ^ 5 / 100 ≤
      (0.56 * a ^ 3 + a) * (1 - a ^ 2 / 2 - a ^ 4 * (5 / 96)) := by
    have k1 : 0 ≤ a ^ 3 * ((0.56 + 1 / 6 - 1 / 2) - (0.28 + 5 / 96 + 1 / 100) * a ^ 2 -
        0.56 * 5 / 96 * a ^ 2 * a ^ 2) := by
      refine mul_nonneg q3 ?_
      nlinarith [sq_nonneg a]
    nlinarith
  linarith

/-! ### Distances along a level arc -/

/-- The distance from the point `θ` of the level arc `w` to the rim point `φ + β`. -/
def arcDist (β w θ : ℝ) : ℝ := arccos (cos w * cos θ * cos β + sin w * sin β)

/-- The point `θ` of the level arc `w`, in the frame of `φ`. -/
def arcPt (w θ : ℝ) (hw : 0 ≤ cos w) (hθ : 0 ≤ sin θ) : Hemisphere.Hemi :=
  ⟨!₂[cos w * cos θ, sin w, cos w * sin θ], by
    refine Hemisphere.eq_one_of_sq (norm_nonneg _) ?_
    rw [Hemisphere.norm_sq_E3]
    simp only [Matrix.cons_val]
    linear_combination cos w ^ 2 * sin_sq_add_cos_sq θ + sin_sq_add_cos_sq w, by
    simpa using mul_nonneg hw hθ⟩

theorem dist_ι_arcPt (β w θ : ℝ) (hw : 0 ≤ cos w) (hθ : 0 ≤ sin θ) :
    dist (Hemisphere.ι (β : Circle2Pi)) (arcPt w θ hw hθ) = arcDist β w θ := by
  rw [Hemisphere.Hemi.dist_def, angle, (Hemisphere.ι _).2.1, (arcPt w θ hw hθ).2.1, mul_one,
    div_one, Hemisphere.inner_E3, arcDist]
  congr 1
  simp [arcPt, Hemisphere.ι, Hemisphere.lift, Hemisphere.toCircle_coe,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_cos]
  ring

theorem dist_arcPt (w θ θ' : ℝ) (hw : 0 ≤ cos w) (hθ : 0 ≤ sin θ) (hθ' : 0 ≤ sin θ') :
    dist (arcPt w θ hw hθ) (arcPt w θ' hw hθ') =
      arccos (cos w ^ 2 * cos (θ' - θ) + sin w ^ 2) := by
  rw [Hemisphere.Hemi.dist_def, angle, (arcPt w θ hw hθ).2.1, (arcPt w θ' hw hθ').2.1, mul_one,
    div_one, Hemisphere.inner_E3]
  congr 1
  simp only [arcPt, PiLp.toLp_apply, Matrix.cons_val]
  rw [cos_sub]
  ring

/-- Chords are shorter than arcs. -/
theorem dist_arcPt_le {w θ θ' : ℝ} (hw : 0 ≤ cos w) (hθ : 0 ≤ sin θ) (hθ' : 0 ≤ sin θ')
    (h : θ ≤ θ') (h' : θ' - θ ≤ π) :
    dist (arcPt w θ hw hθ) (arcPt w θ' hw hθ') ≤ cos w * (θ' - θ) := by
  have hπ := pi_pos
  rw [dist_arcPt]
  set Δ := θ' - θ with hΔ
  have hΔ0 : 0 ≤ Δ := by linarith
  have h1 : cos w * Δ ≤ π := (mul_le_of_le_one_left hΔ0 (cos_le_one w)).trans h'
  have h2 : cos w * sin (Δ / 2) ≤ sin (cos w * (Δ / 2)) := by
    have := strictConcaveOn_sin_Icc.concaveOn.2 (x := Δ / 2) (y := 0)
      ⟨by positivity, by linarith⟩ ⟨le_rfl, hπ.le⟩ hw (sub_nonneg.2 (cos_le_one w)) (by ring)
    simpa using this
  rw [← arccos_cos (by positivity : 0 ≤ cos w * Δ) h1]
  refine antitone_arccos ?_
  have h3 : 0 ≤ cos w * sin (Δ / 2) :=
    mul_nonneg hw (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))
  have h4 := pow_le_pow_left₀ h3 h2 2
  have e1 : cos (cos w * Δ) = 1 - 2 * sin (cos w * (Δ / 2)) ^ 2 := by
    rw [show cos w * Δ = 2 * (cos w * (Δ / 2)) by ring, cos_two_mul, cos_sq']; ring
  have e2 : cos Δ = 1 - 2 * sin (Δ / 2) ^ 2 := by
    rw [show Δ = 2 * (Δ / 2) by ring, cos_two_mul, cos_sq']; ring_nf
  rw [e1, e2, sin_sq w]
  nlinarith

/-- Moving the rim point changes distances by at most as much. -/
theorem abs_arcDist_sub_le {w θ β β' : ℝ} (hw : 0 ≤ cos w) (hθ : 0 ≤ sin θ) :
    |arcDist β w θ - arcDist β' w θ| ≤ |β - β'| := by
  rw [← dist_ι_arcPt β w θ hw hθ, ← dist_ι_arcPt β' w θ hw hθ]
  refine (abs_dist_sub_le _ _ _).trans ?_
  rw [Hemisphere.isometry_ι.dist_eq, dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

/-- Distances along an arc change by at most the arc length. -/
theorem arcDist_sub_le {β w θ θ' : ℝ} (hw : 0 ≤ cos w) (hθ : 0 ≤ θ) (h : θ ≤ θ')
    (hθ' : θ' ≤ π / 2) : arcDist β w θ' - arcDist β w θ ≤ cos w * (θ' - θ) := by
  have hπ := pi_pos
  have s1 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ (by linarith)
  have s2 : 0 ≤ sin θ' := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [← dist_ι_arcPt β w θ hw s1, ← dist_ι_arcPt β w θ' hw s2]
  have := dist_triangle (Hemisphere.ι (β : Circle2Pi)) (arcPt w θ hw s1) (arcPt w θ' hw s2)
  linarith [dist_arcPt_le hw s1 s2 h (by linarith)]

/-- The direction of the rim point on the great circle through `m - a` and `m + a`. -/
def tilt (w m a : ℝ) : ℝ := arctan (cos m / cos a * tan w)

theorem slope_mem {m a : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hm : m + a ≤ π / 2) (ha' : a < π / 2) :
    cos m / cos a ∈ Icc 0 1 := by
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, ha'⟩
  exact ⟨div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩) hc.le,
    (div_le_one hc).2 (cos_le_cos_of_nonneg_of_le_pi ha (by linarith) ham)⟩

theorem abs_tilt_le {w m a : ℝ} (h : cos m / cos a ∈ Icc (0 : ℝ) 1) (hw : |w| < π / 2) :
    |tilt w m a| ≤ |w| := by
  have hw' := abs_lt.1 hw
  have key : ∀ {v : ℝ}, 0 ≤ v → v < π / 2 → |arctan (cos m / cos a * tan v)| ≤ v :=
    fun {v} h0 h1 => by
      have ht : 0 ≤ tan v := tan_nonneg_of_nonneg_of_le_pi_div_two h0 h1.le
      rw [abs_of_nonneg (arctan_nonneg.2 (mul_nonneg h.1 ht))]
      calc _ ≤ arctan (tan v) := arctan_mono (mul_le_of_le_one_left ht h.2)
        _ = v := arctan_tan (by linarith) h1
  unfold tilt
  rcases le_total 0 w with h0 | h0
  · rw [abs_of_nonneg h0]
    exact key h0 hw'.2
  · rw [abs_of_nonpos h0, ← abs_neg, ← arctan_neg, ← mul_neg, ← tan_neg]
    exact key (by linarith) (by linarith)

theorem abs_tilt_sub_le {w w' m a : ℝ} (h : cos m / cos a ∈ Icc (0 : ℝ) 1) (hw : |w| ≤ 0.7)
    (hw' : |w'| ≤ 0.7) : |tilt w m a - tilt w' m a| ≤ 2 * |w - w'| := by
  have hc : ∀ {v : ℝ}, |v| ≤ 0.7 → 0.75 ≤ cos v := fun {v} hv => by
    have := one_sub_sq_div_two_le_cos (x := v)
    nlinarith [sq_abs v, abs_nonneg v]
  have h1 := hc hw
  have h2 := hc hw'
  refine (abs_arctan_sub_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg h.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) h.2).trans ?_
  have e : tan w - tan w' = sin (w - w') / (cos w * cos w') := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_sub]
    field_simp
  have h3 : 0.5625 ≤ cos w * cos w' := by nlinarith
  rw [e, abs_div, abs_of_pos (by linarith : 0 < cos w * cos w'), div_le_iff₀ (by linarith)]
  have h4 := abs_sin_sub_le (w - w') 0
  rw [sin_zero, sub_zero, sub_zero] at h4
  nlinarith [abs_nonneg (w - w')]

/-- The two ends of a piece seen from the rim point on their great circle: the difference of the
distances is the length of the chord. -/
theorem arcDist_tilt_sub {w m a : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hm : m + a ≤ π / 2)
    (ha' : a < π / 2) (hw : 0 < cos w) :
    arcDist (tilt w m a) w (m + a) - arcDist (tilt w m a) w (m - a) =
      arccos (cos w ^ 2 * cos (2 * a) + sin w ^ 2) := by
  have hπ := pi_pos
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, ha'⟩
  set β := tilt w m a with hβ
  have hcβ : 0 < cos β := cos_arctan_pos _
  have htβ : sin β * (cos a * cos w) = cos m * sin w * cos β := by
    have : tan β = cos m / cos a * tan w := tan_arctan _
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos w] at this
    field_simp at this
    linarith
  have s0 : 0 ≤ sin (m - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s1 : 0 ≤ sin (m + a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  -- the components orthogonal to the direction `β`
  set g := sin w * cos β * sin m / cos a with hg
  have hp : ∀ θ : ℝ, cos a - cos θ * cos m = sin m * sin θ →
      sin w * cos β - cos w * cos θ * sin β = g * sin θ := fun θ h => by
    rw [hg]
    field_simp
    linear_combination sin w * cos β * h - cos θ * htβ
  have p0 := hp (m - a) (by
    rw [cos_sub, sin_sub]
    linear_combination (-cos a) * sin_sq_add_cos_sq m)
  have p1 := hp (m + a) (by
    rw [cos_add, sin_add]
    linear_combination (-cos a) * sin_sq_add_cos_sq m)
  set K := √(cos w ^ 2 + g ^ 2) with hK
  have hK2 : K ^ 2 = cos w ^ 2 + g ^ 2 := sq_sqrt (by positivity)
  have hsin : ∀ θ : ℝ, 0 ≤ sin θ → sin w * cos β - cos w * cos θ * sin β = g * sin θ →
      1 - (cos w * cos θ * cos β + sin w * sin β) ^ 2 = (K * sin θ) ^ 2 := fun θ _ h => by
    have h2 : (sin w * cos β - cos w * cos θ * sin β) ^ 2 = (g * sin θ) ^ 2 := by rw [h]
    rw [mul_pow, hK2]
    linear_combination h2 - cos w ^ 2 * sin_sq_add_cos_sq θ - sin_sq_add_cos_sq w -
      (cos w ^ 2 * cos θ ^ 2 + sin w ^ 2) * sin_sq_add_cos_sq β
  have hmem : ∀ θ : ℝ, 0 ≤ sin θ → sin w * cos β - cos w * cos θ * sin β = g * sin θ →
      cos (arcDist β w θ) = cos w * cos θ * cos β + sin w * sin β ∧
        sin (arcDist β w θ) = K * sin θ := fun θ h0 h => by
    have h1 := hsin θ h0 h
    have h2 := abs_le.1 (abs_le_one_iff_mul_self_le_one
      (a := cos w * cos θ * cos β + sin w * sin β) |>.2 (by nlinarith [sq_nonneg (K * sin θ)]))
    exact ⟨cos_arccos h2.1 h2.2, by
      rw [arcDist, sin_arccos, h1, sqrt_sq (mul_nonneg (sqrt_nonneg _) h0)]⟩
  obtain ⟨c0, d0⟩ := hmem _ s0 p0
  obtain ⟨c1, d1⟩ := hmem _ s1 p1
  have hle : arcDist β w (m - a) ≤ arcDist β w (m + a) := by
    refine antitone_arccos ?_
    have := cos_le_cos_of_nonneg_of_le_pi (x := m - a) (y := m + a) (by linarith) (by linarith)
      (by linarith)
    gcongr
  have hc2 : cos (arcDist β w (m + a) - arcDist β w (m - a)) =
      cos w ^ 2 * cos (2 * a) + sin w ^ 2 := by
    rw [cos_sub, c0, c1, d0, d1, show 2 * a = (m + a) - (m - a) by ring, cos_sub (m + a)]
    have h3 : K * sin (m + a) * (K * sin (m - a)) =
        cos w ^ 2 * (sin (m + a) * sin (m - a)) +
          (sin w * cos β - cos w * cos (m + a) * sin β) *
            (sin w * cos β - cos w * cos (m - a) * sin β) := by
      rw [p0, p1]
      linear_combination sin (m + a) * sin (m - a) * hK2
    rw [h3]
    linear_combination
      (cos w ^ 2 * cos (m + a) * cos (m - a) + sin w ^ 2) * sin_sq_add_cos_sq β
  rw [← hc2, arccos_cos (by linarith)]
  linarith [arccos_le_pi (cos w * cos (m + a) * cos β + sin w * sin β),
    arccos_nonneg (cos w * cos (m - a) * cos β + sin w * sin β),
    show arcDist β w (m + a) = arccos (cos w * cos (m + a) * cos β + sin w * sin β) from rfl,
    show arcDist β w (m - a) = arccos (cos w * cos (m - a) * cos β + sin w * sin β) from rfl]

/-- **Lengths seen along a piece of a level arc.** -/
theorem arcDist_sub_ge {w m a A B : ℝ} (ha : 0 ≤ a) (hm : m + a ≤ π / 2) (ha' : a < π / 2)
    (hw : 0 < cos w) (hA0 : 0 ≤ m - a) (hA : m - a ≤ A) (hAB : A ≤ B) (hB : B ≤ m + a) :
    cos w * (B - A) - 2 * (1 - cos w) * (tan a - a) ≤
      arcDist (tilt w m a) w B - arcDist (tilt w m a) w A := by
  have hs : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
  have h1 := arcDist_sub_le (β := tilt w m a) hw.le hA0 hA (by linarith)
  have h2 := arcDist_sub_le (β := tilt w m a) hw.le (by linarith) hB hm
  have h3 := arcDist_tilt_sub ha (by linarith) hm ha' hw
  have h4 := chord_ge ha ha' hw.le (cos_le_one w)
  have h5 : arccos (cos w ^ 2 * cos (2 * a) + sin w ^ 2) = 2 * arcsin (cos w * sin a) := by
    have h0 : 0 ≤ cos w * sin a := by positivity
    have h6 : cos w * sin a ≤ 1 := (mul_le_of_le_one_left hs (cos_le_one w)).trans (sin_le_one a)
    have h7 := arcsin_nonneg.2 h0
    have h8 := arcsin_le_pi_div_two (cos w * sin a)
    rw [← arccos_cos (x := 2 * arcsin (cos w * sin a)) (by linarith) (by linarith)]
    congr 1
    rw [cos_two_mul (arcsin _), cos_sq' (arcsin _), sin_arcsin (by linarith) h6, cos_two_mul,
      cos_sq' a, sin_sq w]
    ring
  rw [h5] at h3
  linarith

/-! ### The arcs inside a sector -/

/-- The end of the level arc `w` inside the sector of half-width `η`. -/
def arcEnd (η w : ℝ) : ℝ := arccos (tan w / tan η)

theorem continuousOn_tan_div {η : ℝ} (hη' : η < π / 2) :
    ContinuousOn (fun w => tan w / tan η) (Icc 0 η) := by
  refine ContinuousOn.div_const (continuousOn_tan_Ioo.mono fun w hw => ?_) _
  exact ⟨by linarith [hw.1, pi_pos], by linarith [hw.2]⟩

theorem arcEnd_deriv {η w : ℝ} (hη' : η < π / 2) (h0 : 0 < w) (h1 : w < η) :
    HasDerivAt (fun w => sin w * arcEnd η w - arccos (cos η / cos w)) (cos w * arcEnd η w) w := by
  have hπ := pi_pos
  have hcη : 0 < cos η := cos_pos_of_mem_Ioo ⟨by linarith, hη'⟩
  have hcw : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsη : 0 < sin η := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsw : 0 < sin w := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have htη : 0 < tan η := tan_pos_of_pos_of_lt_pi_div_two (by linarith) hη'
  have htw : 0 < tan w := tan_pos_of_pos_of_lt_pi_div_two h0 (by linarith)
  have hT : tan w / tan η < 1 := by
    rw [div_lt_one htη]
    exact tan_lt_tan_of_nonneg_of_lt_pi_div_two h0.le hη' h1
  have hC : cos η / cos w < 1 := by
    rw [div_lt_one hcw]
    exact cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith) h1
  have hT0 : 0 < tan w / tan η := by positivity
  have hC0 : 0 < cos η / cos w := by positivity
  have d1 := ((hasDerivAt_tan hcw.ne').div_const (tan η))
  have d2 := (hasDerivAt_arccos (by linarith : tan w / tan η ≠ -1) hT.ne).comp w d1
  have d3 := (hasDerivAt_const w (cos η)).div (hasDerivAt_cos w) hcw.ne'
  have d4 := (hasDerivAt_arccos (by linarith : cos η / cos w ≠ -1) hC.ne).comp w d3
  have d5 := ((hasDerivAt_sin w).mul d2).sub d4
  refine d5.congr_deriv ?_
  have hq : √(1 - (cos η / cos w) ^ 2) = sin η * √(1 - (tan w / tan η) ^ 2) := by
    have e : sin η * √(1 - (tan w / tan η) ^ 2) = √(sin η ^ 2 * (1 - (tan w / tan η) ^ 2)) := by
      rw [sqrt_mul (sq_nonneg _), sqrt_sq hsη.le]
    rw [e]
    congr 1
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]
    field_simp
    linear_combination (-cos w ^ 2) * sin_sq_add_cos_sq η +
      cos η ^ 2 * sin_sq_add_cos_sq w
  have hpos : 0 < √(1 - (tan w / tan η) ^ 2) := sqrt_pos.2 (by nlinarith)
  rw [hq]
  simp only [Function.comp, arcEnd]
  generalize √(1 - (tan w / tan η) ^ 2) = R at *
  rw [tan_eq_sin_div_cos η]
  field_simp
  ring

theorem continuousOn_arcEnd {η : ℝ} (hη' : η < π / 2) :
    ContinuousOn (fun w => cos w * arcEnd η w) (Icc 0 η) :=
  continuous_cos.continuousOn.mul (continuous_arccos.comp_continuousOn (continuousOn_tan_div hη'))

/-- Half of the area of a sector. -/
theorem integral_arc {η : ℝ} (hη : 0 < η) (hη' : η < π / 2) :
    ∫ w in (0 : ℝ)..η, cos w * arcEnd η w = η := by
  have hπ := pi_pos
  have htη : 0 < tan η := tan_pos_of_pos_of_lt_pi_div_two hη hη'
  have hc : ContinuousOn (fun w => sin w * arcEnd η w - arccos (cos η / cos w)) (Icc 0 η) := by
    refine (continuous_sin.continuousOn.mul (continuous_arccos.comp_continuousOn
      (continuousOn_tan_div hη'))).sub (continuous_arccos.comp_continuousOn
      (continuousOn_const.div continuous_cos.continuousOn fun w hw => ?_))
    exact (cos_pos_of_mem_Ioo ⟨by linarith [hw.1], by linarith [hw.2]⟩).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hη.le hc
    (fun w hw => arcEnd_deriv hη' hw.1 hw.2)
    ((continuousOn_arcEnd hη').intervalIntegrable_of_Icc hη.le)]
  have hcη : 0 < cos η := cos_pos_of_mem_Ioo ⟨by linarith, hη'⟩
  rw [arcEnd, div_self htη.ne', div_self hcη.ne', arccos_one, cos_zero, div_one, sin_zero,
    arccos_cos hη.le (by linarith)]
  ring

/-- The arcs lose at most `π/2 · s` when the sector is moved in by `s`. -/
theorem integral_arc_shift {η s : ℝ} (hs : 0 ≤ s) (hsη : s < η) (hη' : η < π / 2) :
    η - π / 2 * s ≤ ∫ w in (0 : ℝ)..(η - s), cos w * arcEnd η (w + s) := by
  have hπ := pi_pos
  have hη : 0 < η := by linarith
  have hcont := continuousOn_arcEnd hη'
  have hi : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ η →
      IntervalIntegrable (fun w => cos w * arcEnd η w) volume a b := fun h0 hab h1 =>
    (hcont.mono (Icc_subset_Icc h0 h1)).intervalIntegrable_of_Icc hab
  have hnn : ∀ {w : ℝ}, 0 ≤ w → w ≤ η → 0 ≤ arcEnd η w ∧ arcEnd η w ≤ π / 2 := fun {w} h0 h1 => by
    refine ⟨arccos_nonneg _, arccos_le_pi_div_two.2 (div_nonneg ?_ ?_)⟩
    · exact tan_nonneg_of_nonneg_of_le_pi_div_two h0 (by linarith)
    · exact tan_nonneg_of_nonneg_of_le_pi_div_two hη.le hη'.le
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hs hsη.le)
    (hi hs hsη.le le_rfl)
  rw [integral_arc hη hη'] at h1
  have h2 : ∫ w in (0 : ℝ)..s, cos w * arcEnd η w ≤ π / 2 * s := by
    have : ∫ w in (0 : ℝ)..s, cos w * arcEnd η w ≤ ∫ _ in (0 : ℝ)..s, π / 2 := by
      refine intervalIntegral.integral_mono_on hs (hi le_rfl hs hsη.le) (by simp) fun w hw => ?_
      have := hnn hw.1 (by linarith [hw.2])
      exact (mul_le_of_le_one_left this.1 (cos_le_one w)).trans this.2
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h3 : ∫ w in s..η, cos w * arcEnd η w =
      ∫ w in (0 : ℝ)..(η - s), cos (w + s) * arcEnd η (w + s) := by
    rw [intervalIntegral.integral_comp_add_right (fun w => cos w * arcEnd η w)]
    simp
  have hsh : ContinuousOn (fun w => arcEnd η (w + s)) (Icc 0 (η - s)) :=
    (continuous_arccos.comp_continuousOn (continuousOn_tan_div hη')).comp
      (by fun_prop) fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have h4 : ∫ w in (0 : ℝ)..(η - s), cos (w + s) * arcEnd η (w + s) ≤
      ∫ w in (0 : ℝ)..(η - s), cos w * arcEnd η (w + s) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (ContinuousOn.intervalIntegrable_of_Icc (by linarith)
        (ContinuousOn.mul (by fun_prop) hsh))
      (ContinuousOn.intervalIntegrable_of_Icc (by linarith)
        (continuous_cos.continuousOn.mul hsh)) fun w hw => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hnn (by linarith [hw.1]) (by linarith [hw.2])).1
    exact cos_le_cos_of_nonneg_of_le_pi hw.1 (by linarith [hw.2]) (by linarith)
  linarith

end Stability

end

end
