/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The rim of a spherical cap

The geodesic cap of radius `ρ` in the unit sphere has a rim whose points at angle `θ` have
distance `2 arcsin (s sin (θ / 2))`, with `s = sin ρ`. Its area is `2π (1 - cos ρ)`.

* `profile s t = s cos t + (s cos t)³ / 6`: a trigonometric polynomial close to
  `arcsin (s cos t)`, the signed distance to a diameter.
* `abs_profile_sub_le`: it is `1`-Lipschitz for the distances of the rim.
* `cap_area_sub_le`: `π (s + s³ / 8)²` is the area of the cap up to `(47 / 64) π s⁶`.
-/

@[expose] public section

namespace CapFilling

open Real

/-- The boundary function used for the cap with `sin ρ = s`. -/
noncomputable def profile (s t : ℝ) : ℝ := s * cos t + (s * cos t) ^ 3 / 6

/-- `arcsin x - x - x³ / 6` is increasing on `[-1, 1]`. -/
theorem monotoneOn_arcsin_sub :
    MonotoneOn (fun x : ℝ => arcsin x - (x + x ^ 3 / 6)) (Set.Icc (-1) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact ((differentiableAt_arcsin.2 ⟨hx.1.ne', hx.2.ne⟩).sub
      (by fun_prop)).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have h1 : HasDerivAt (fun x : ℝ => x + x ^ 3 / 6) (1 + x ^ 2 / 2) x := by
      have := (hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 6)
      refine this.congr_deriv ?_
      norm_num
      ring
    rw [((hasDerivAt_arcsin hx.1.ne' hx.2.ne).fun_sub h1).deriv, sub_nonneg]
    have h2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [le_div_iff₀ (sqrt_pos.2 h2)]
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    rw [mul_pow, sq_sqrt h2.le]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), pow_nonneg (sq_nonneg x) 3]

theorem abs_cubic_sub_le {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |(x + x ^ 3 / 6) - (y + y ^ 3 / 6)| ≤ |arcsin x - arcsin y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm (arcsin x)]
    exact this hy hx (le_of_not_ge h)
  have h1 := monotoneOn_arcsin_sub hy hx h
  have h2 : y ^ 3 ≤ x ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone h
  rw [abs_of_nonneg (by linarith)]
  refine le_trans ?_ (le_abs_self _)
  simp only at h1
  linarith

/-- The signed distance to a diameter is `1`-Lipschitz along the rim of the cap. -/
theorem abs_arcsin_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (a b : ℝ) :
    |arcsin (s * cos a) - arcsin (s * cos b)| ≤ 2 * arcsin (s * |sin ((a - b) / 2)|) := by
  have hm : ∀ t, s * cos t ∈ Set.Icc (-1 : ℝ) 1 := fun t =>
    abs_le.1 (by rw [abs_mul, abs_of_nonneg hs0]; nlinarith [abs_cos_le_one t, abs_nonneg (cos t)])
  set u := arcsin (s * cos a) with hu
  set v := arcsin (s * cos b) with hv
  have hr0 : 0 ≤ s * |sin ((a - b) / 2)| := by positivity
  have hu1 := arcsin_mem_Icc (s * cos a)
  have hv1 := arcsin_mem_Icc (s * cos b)
  have huv : |u - v| ≤ π := abs_le.2 ⟨by linarith [hu1.1, hv1.2], by linarith [hu1.2, hv1.1]⟩
  suffices h : |u - v| / 2 ≤ arcsin (s * |sin ((a - b) / 2)|) by linarith
  rw [le_arcsin_iff_sin_le' ⟨by linarith [abs_nonneg (u - v), pi_pos], by linarith⟩]
  refine abs_le_of_sq_le_sq' ?_ hr0 |>.2
  have h1 : sin (|u - v| / 2) ^ 2 = (1 - cos (u - v)) / 2 := by
    have := cos_sq (|u - v| / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, cos_abs] at this
    rw [sin_sq, this]
    ring
  have h2 : sin ((a - b) / 2) ^ 2 = (1 - cos (a - b)) / 2 := by
    have := cos_sq ((a - b) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    rw [sin_sq, this]
    ring
  rw [h1, mul_pow, sq_abs, h2, cos_sub, cos_sub, hu, hv, sin_arcsin (hm a).1 (hm a).2,
    sin_arcsin (hm b).1 (hm b).2, cos_arcsin, cos_arcsin,
    ← sqrt_mul (by nlinarith [(hm a).1, (hm a).2])]
  have h3 : 1 - s ^ 2 + s ^ 2 * (sin a * sin b) ≤
      √((1 - (s * cos a) ^ 2) * (1 - (s * cos b) ^ 2)) := by
    refine le_sqrt_of_sq_le ?_
    have ha := sin_sq_add_cos_sq a
    have hb := sin_sq_add_cos_sq b
    have e1 : 1 - (s * cos a) ^ 2 = (1 - s ^ 2) + s ^ 2 * sin a ^ 2 := by
      linear_combination (-s ^ 2) * ha
    have e2 : 1 - (s * cos b) ^ 2 = (1 - s ^ 2) + s ^ 2 * sin b ^ 2 := by
      linear_combination (-s ^ 2) * hb
    rw [e1, e2]
    have hc : 0 ≤ (1 - s ^ 2) * s ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg s)
    nlinarith [mul_nonneg hc (sq_nonneg (sin a - sin b))]
  nlinarith [h3]

/-- **The boundary function is `1`-Lipschitz for the rim distances of the cap.** -/
theorem abs_profile_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (a b : ℝ) :
    |profile s a - profile s b| ≤ 2 * arcsin (s * |sin ((a - b) / 2)|) := by
  have hm : ∀ t, s * cos t ∈ Set.Icc (-1 : ℝ) 1 := fun t =>
    abs_le.1 (by rw [abs_mul, abs_of_nonneg hs0]; nlinarith [abs_cos_le_one t, abs_nonneg (cos t)])
  exact (abs_cubic_sub_le (hm a) (hm b)).trans (abs_arcsin_sub_le hs0 hs1 a b)

theorem profile_eq (s t : ℝ) :
    profile s t = (s + s ^ 3 / 8) * cos t + s ^ 3 / 24 * cos (3 * t) := by
  rw [profile, cos_three_mul]
  ring

/-- The distance on the circle of length `2π`, read through the sine. -/
theorem sin_half_dist (a b : ℝ) :
    sin (dist (a : AddCircle (2 * π)) (b : AddCircle (2 * π)) / 2) = |sin ((a - b) / 2)| := by
  have hd : dist (a : AddCircle (2 * π)) (b : AddCircle (2 * π)) =
      |(a - b) - round ((2 * π)⁻¹ * (a - b)) * (2 * π)| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  have hle : dist (a : AddCircle (2 * π)) (b : AddCircle (2 * π)) ≤ π := by
    rw [dist_eq_norm]
    refine (AddCircle.norm_le_half_period _ (by positivity)).trans_eq ?_
    rw [abs_of_pos (by positivity)]
    ring
  have h0 : 0 ≤ sin (dist (a : AddCircle (2 * π)) (b : AddCircle (2 * π)) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  have hc : cos (dist (a : AddCircle (2 * π)) (b : AddCircle (2 * π))) = cos (a - b) := by
    rw [hd, cos_abs, cos_sub_int_mul_two_pi]
  have h2 : ∀ x : ℝ, sin (x / 2) ^ 2 = (1 - cos x) / 2 := fun x => by
    have := cos_sq (x / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    rw [sin_sq, this]
    ring
  rw [← abs_of_nonneg h0, ← sq_eq_sq_iff_abs_eq_abs, h2, h2, hc]

/-- **The bound is the area of the cap up to sixth order**: `2π (1 - cos ρ)` exceeds
`π (s + s³ / 8)²` by at most `(47 / 64) π s⁶`, where `s = sin ρ`. -/
theorem cap_area_sub_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ π / 2) :
    2 * π * (1 - cos ρ) - 47 / 64 * π * sin ρ ^ 6 ≤ π * (sin ρ + sin ρ ^ 3 / 8) ^ 2 := by
  have hc0 : 0 ≤ cos ρ := cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have hc1 := cos_le_one ρ
  have hs := sin_sq ρ
  set c := cos ρ
  have key : 2 * (1 - c) - 47 / 64 * sin ρ ^ 6 ≤ (sin ρ + sin ρ ^ 3 / 8) ^ 2 := by
    have e : (sin ρ + sin ρ ^ 3 / 8) ^ 2 + 47 / 64 * sin ρ ^ 6 =
        (sin ρ ^ 2) + (sin ρ ^ 2) ^ 2 / 4 + 3 / 4 * (sin ρ ^ 2) ^ 3 := by ring
    have f : (1 - c ^ 2) + (1 - c ^ 2) ^ 2 / 4 + 3 / 4 * (1 - c ^ 2) ^ 3 - 2 * (1 - c) =
        c * (1 - c) ^ 3 * (3 * c ^ 2 + 9 * c + 8) / 4 := by ring
    have g : 0 ≤ c * (1 - c) ^ 3 * (3 * c ^ 2 + 9 * c + 8) / 4 := by
      have : 0 ≤ 1 - c := by linarith
      positivity
    rw [hs] at e
    linarith
  nlinarith [mul_le_mul_of_nonneg_left key pi_pos.le]

end CapFilling
