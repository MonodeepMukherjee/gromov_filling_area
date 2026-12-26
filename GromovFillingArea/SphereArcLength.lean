/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# On a unit sphere the angle is at most the length

Let `E` be a real inner product space and let `c` be a `C¹` curve on `[a, b]` with values in the
unit sphere of `E`. Then the angle between `c a` and `c b` is at most the length
`∫ ‖c'‖` of the curve (`ofReal_angle_le_lintegral`). This is the sharp comparison between the
round distance and the length of paths, with constant `1`.

The proof avoids `arccos`, which is not differentiable at `±1`. For unit vectors the angle `θ`
and the chord `s = 2 sin (θ / 2)` satisfy `θ (1 - θ² / 24) ≤ s` (`angle_mul_le_norm_sub`), so the
angle from `c a` to `c t` grows at most at the speed of the curve (`frequently_slope_angle_lt`),
and a monotonicity theorem for Dini derivatives gives the bound.
-/

@[expose] public section

namespace SphereArcLength

open MeasureTheory Set Filter Topology InnerProductGeometry Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The chord of two unit vectors is `2 sin (angle / 2)`. -/
theorem norm_sub_eq_two_mul_sin {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ = 2 * sin (angle x y / 2) := by
  have hs : 0 ≤ sin (angle x y / 2) := sin_nonneg_of_nonneg_of_le_pi
    (by linarith [angle_nonneg x y]) (by linarith [angle_le_pi x y, pi_pos])
  have hc : cos (angle x y) = inner ℝ x y := by rw [cos_angle, hx, hy]; simp
  have h2 : cos (angle x y) = 1 - 2 * sin (angle x y / 2) ^ 2 := by
    have h := cos_two_mul (angle x y / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith [sin_sq_add_cos_sq (angle x y / 2)]
  have h3 : ‖x - y‖ ^ 2 = (2 * sin (angle x y / 2)) ^ 2 := by
    rw [norm_sub_sq_real, hx, hy, ← hc, h2]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h3

/-- The angle exceeds the chord only to third order. -/
theorem angle_mul_le_norm_sub {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y * (1 - angle x y ^ 2 / 24) ≤ ‖x - y‖ := by
  rw [norm_sub_eq_two_mul_sin hx hy]
  rcases (angle_nonneg x y).eq_or_lt with h | h
  · rw [← h]; simp
  · have := sin_gt_sub_cube (half_pos h)
    nlinarith

/-- **Dini estimate.** Along a curve on the unit sphere the angle from a fixed vector grows at
most at the speed of the curve. -/
theorem frequently_slope_angle_lt {c : ℝ → E} {b x r : ℝ} {c' : E} (u : E) (hx : x < b)
    (hc : HasDerivWithinAt c c' (Ici x) x) (hS : ∀ t ∈ Ico x b, ‖c t‖ = 1) (hr : ‖c'‖ < r) :
    ∃ᶠ z in 𝓝[>] x, slope (fun t => angle u (c t)) x z < r := by
  have hx1 : ‖c x‖ = 1 := hS x ⟨le_rfl, hx⟩
  have hx0 : c x ≠ 0 := fun h => by simp [h] at hx1
  obtain ⟨r', hr', hr'r⟩ := exists_between hr
  have hr'0 : 0 < r' := (norm_nonneg _).trans_lt hr'
  have hr0 : 0 < r := hr'0.trans hr'r
  have h1 : ∀ᶠ z in 𝓝[>] x, ‖z - x‖⁻¹ * ‖c z - c x‖ < r' := hc.Ioi_of_Ici.limsup_norm_slope_le hr'
  have hθ : Tendsto (fun z => angle (c x) (c z)) (𝓝[>] x) (𝓝 0) := by
    have h2 : Tendsto c (𝓝[>] x) (𝓝 (c x)) := hc.Ioi_of_Ici.continuousWithinAt
    have h3 := (continuousAt_angle (x := (c x, c x)) hx0 hx0).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds h2)
    rwa [angle_self hx0] at h3
  have h4 : ∀ᶠ z in 𝓝[>] x, r' < r * (1 - angle (c x) (c z) ^ 2 / 24) := by
    have h5 : Tendsto (fun z => r * (1 - angle (c x) (c z) ^ 2 / 24)) (𝓝[>] x)
        (𝓝 (r * (1 - 0 ^ 2 / 24))) := ((hθ.pow 2).div_const 24).const_sub 1 |>.const_mul r
    exact h5.eventually (lt_mem_nhds (by simpa using hr'r))
  have h6 : ∀ᶠ z in 𝓝[>] x, z ∈ Ioo x b := Ioo_mem_nhdsGT hx
  refine Eventually.frequently ?_
  filter_upwards [h1, h4, h6] with z hz1 hz2 hz
  have hzx : 0 < z - x := sub_pos.2 hz.1
  rw [Real.norm_of_nonneg hzx.le, inv_mul_lt_iff₀ hzx] at hz1
  have hch := angle_mul_le_norm_sub hx1 (hS z ⟨hz.1.le, hz.2⟩)
  rw [norm_sub_rev] at hch
  have hpos : 0 < 1 - angle (c x) (c z) ^ 2 / 24 := by
    by_contra hneg
    nlinarith [mul_nonneg hr0.le (neg_nonneg.2 (not_lt.1 hneg))]
  have hlt : angle (c x) (c z) < r * (z - x) := by
    by_contra hge
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hge) hpos.le]
  have htri := angle_le_angle_add_angle u (c x) (c z)
  rw [slope_def_field, div_lt_iff₀ hzx]
  linarith

/-- **The angle is at most the length.** -/
theorem ofReal_angle_le_lintegral {c : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hc : ContDiffOn ℝ 1 c (Icc a b)) (hS : ∀ t ∈ Icc a b, ‖c t‖ = 1) :
    ENNReal.ofReal (angle (c a) (c b)) ≤ ∫⁻ t in Icc a b, ‖derivWithin c (Icc a b) t‖ₑ := by
  have h0 : ∀ t ∈ Icc a b, c t ≠ 0 := fun t ht h => by simpa [h] using hS t ht
  rcases hab.eq_or_lt with rfl | hab'
  · simp [angle_self (h0 a (left_mem_Icc.2 le_rfl))]
  have hd : ContinuousOn (fun t => ‖derivWithin c (Icc a b) t‖) (Icc a b) :=
    (hc.continuousOn_derivWithin (uniqueDiffOn_Icc hab') le_rfl).norm
  set G : ℝ → ℝ := IccExtend hab ((Icc a b).domRestrict fun t => ‖derivWithin c (Icc a b) t‖)
    with hGdef
  have hG : Continuous G := (continuousOn_iff_continuous_domRestrict.1 hd).Icc_extend'
  have hGe : ∀ t ∈ Icc a b, G t = ‖derivWithin c (Icc a b) t‖ := fun t ht => by
    rw [hGdef, IccExtend_of_mem _ _ ht, domRestrict_apply]
  have hB : ∀ t, HasDerivAt (fun u => ∫ s in a..u, G s) (G t) t := fun t =>
    (hG.integral_hasStrictDerivAt a t).hasDerivAt
  have key : angle (c a) (c b) ≤ ∫ s in a..b, G s := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun t => angle (c a) (c t))
      (a := a) (b := b) (B := fun u => ∫ s in a..u, G s) (B' := G) ?_ ?_ ?_ ?_ ?_
      (right_mem_Icc.2 hab)
    · intro t ht
      exact (continuousAt_angle (x := (c a, c t)) (h0 a (left_mem_Icc.2 hab)) (h0 t ht)
        ).comp_continuousWithinAt (f := fun t => (c a, c t))
        (continuousWithinAt_const.prodMk (hc.continuousOn t ht))
    · simp [angle_self (h0 a (left_mem_Icc.2 hab))]
    · exact fun t _ => (hB t).continuousAt.continuousWithinAt
    · exact fun t _ => (hB t).hasDerivWithinAt
    · intro x hx r hr
      have hx' : x ∈ Icc a b := Ico_subset_Icc_self hx
      rw [hGe x hx'] at hr
      have hder : HasDerivWithinAt c (derivWithin c (Icc a b) x) (Ici x) x :=
        ((hc.differentiableOn one_ne_zero x hx').hasDerivWithinAt.mono
          (Icc_subset_Icc_left hx.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hx.2)
      exact frequently_slope_angle_lt (c a) hx.2 hder
        (fun t ht => hS t ⟨hx.1.trans ht.1, ht.2.le⟩) hr
  calc ENNReal.ofReal (angle (c a) (c b)) ≤ ENNReal.ofReal (∫ s in a..b, G s) :=
        ENNReal.ofReal_le_ofReal key
    _ = ∫⁻ t in Icc a b, ‖derivWithin c (Icc a b) t‖ₑ := by
        rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
          ofReal_integral_eq_lintegral_ofReal hG.continuousOn.integrableOn_Icc
            (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => by
              simp only [Pi.zero_apply]; rw [hGe t ht]; positivity)]
        refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        simp only [hGe t ht, ofReal_norm]

end SphereArcLength

end
