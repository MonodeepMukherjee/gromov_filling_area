/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.StabilitySums

/-!
# Margins at a cut for the rim point on the chord

`Close.cut_sharp` holds for every rim point near the axis of a sector. Its error grows like
`1 / sin c` near the rim. Here we use that the rim point of a piece lies on the great circle
through the two ends of the piece. The errors of the level and of the distance then almost
decouple, and the strip lost at a cut has width `ε (1 + O(ω))` with a constant that does not
depend on the cut (`Piece.cut_lower`, `Piece.cut_upper`).
-/

open MeasureTheory Set Real

@[expose] public section

noncomputable section

namespace Stability

/-! ### The slope of the chord -/

/-- The slope of the chord lies between the cosines of the ends. -/
theorem slope_between {m a : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hm : m + a ≤ π / 2)
    (ha' : a < π / 2) :
    cos (m + a) ≤ cos m / cos a ∧ cos m / cos a ≤ cos (m - a) := by
  have hπ := pi_pos
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, ha'⟩
  have hs : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
  have h1 : cos m = cos (m + a) * cos a + sin (m + a) * sin a := by
    rw [← cos_sub, add_sub_cancel_right]
  have h2 : cos m = cos (m - a) * cos a - sin (m - a) * sin a := by
    rw [← cos_add, sub_add_cancel]
  have h3 := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ m + a) (by linarith)) hs
  have h4 := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ m - a) (by linarith)) hs
  exact ⟨(le_div_iff₀ hc).2 (by linarith), (div_le_iff₀ hc).2 (by linarith)⟩

theorem slope_sub_le {m a θ : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hm : m + a ≤ π / 2)
    (ha' : a < π / 2) (h1 : m - a ≤ θ) (h2 : θ ≤ m + a) :
    |cos m / cos a - cos θ| ≤ 2 * sin m * sin a := by
  have hπ := pi_pos
  obtain ⟨g1, g2⟩ := slope_between ha ham hm ha'
  have g3 := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ m - a) (by linarith) h1
  have g4 := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ θ) (by linarith) h2
  have e : cos (m - a) - cos (m + a) = 2 * sin m * sin a := by rw [cos_sub, cos_add]; ring
  rw [← e]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tan_diff_le {w w' σ : ℝ} (hw : |w| ≤ 0.26) (hw' : |w'| ≤ 0.26) (h : |w - w'| ≤ σ) :
    |tan w - tan w'| ≤ 2 * σ := by
  have key : ∀ {v : ℝ}, |v| ≤ 0.26 → 0.96 ≤ cos v := fun {v} hv => by
    have := one_sub_sq_div_two_le_cos (x := v)
    nlinarith [sq_abs v, abs_nonneg v]
  have c1 := key hw
  have c2 := key hw'
  have e : tan w - tan w' = sin (w - w') / (cos w * cos w') := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_sub]
    field_simp
  have h1 := abs_sin_sub_le (w - w') 0
  rw [sin_zero, sub_zero, sub_zero] at h1
  have h2 : 0.96 * 0.96 ≤ cos w * cos w' := by gcongr
  have hσ : 0 ≤ σ := (abs_nonneg _).trans h
  have h3 : 0 < cos w * cos w' := by linarith
  rw [e, abs_div, abs_of_pos h3, div_le_iff₀ h3]
  nlinarith

/-- The two angles between the level arc and the direction to the rim point. -/
theorem tilt_errors {w w' m a θ ω σ : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hm : m + a ≤ π / 2)
    (ha' : a < π / 2) (h1 : m - a ≤ θ) (h2 : θ ≤ m + a) (hw : |tan w| ≤ ω)
    (hd : |tan w - tan w'| ≤ 2 * σ) :
    |tan (tilt w' m a) - cos θ * tan w| ≤ 2 * ω * sin m * sin a + 2 * σ ∧
      |tan w - cos θ * tan (tilt w' m a)| ≤ ω * sin (m + a) ^ 2 + 2 * σ := by
  have hπ := pi_pos
  have hω : 0 ≤ ω := (abs_nonneg _).trans hw
  have hk := slope_mem ha ham hm ha'
  have g0 := (slope_between ha ham hm ha').1
  have g1 := slope_sub_le ha ham hm ha' h1 h2
  have g4 := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ θ) (by linarith) h2
  have hB : 0 ≤ cos (m + a) := cos_nonneg_of_mem_Icc ⟨by linarith, hm⟩
  have hθ1 := cos_le_one θ
  rw [tilt, tan_arctan]
  set k := cos m / cos a
  have hk0 : 0 ≤ k := hk.1
  have hk1 : k ≤ 1 := hk.2
  have hθ0 : 0 ≤ cos θ := hB.trans g4
  have hkd : |k * (tan w' - tan w)| ≤ 2 * σ := by
    rw [abs_mul, abs_of_nonneg hk0, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk1).trans hd
  constructor
  · calc |k * tan w' - cos θ * tan w| = |(k - cos θ) * tan w + k * (tan w' - tan w)| := by
          congr 1; ring
      _ ≤ |(k - cos θ) * tan w| + |k * (tan w' - tan w)| := abs_add_le _ _
      _ ≤ 2 * sin m * sin a * ω + 2 * σ := by
          refine add_le_add ?_ hkd
          rw [abs_mul]
          exact mul_le_mul g1 hw (abs_nonneg _) ((abs_nonneg _).trans g1)
      _ = _ := by ring
  · have h3 : cos (m + a) * cos (m + a) ≤ cos θ * k := mul_le_mul g4 g0 hB hθ0
    have h4 : cos θ * k ≤ 1 := (mul_le_of_le_one_left hk0 hθ1).trans hk1
    have h5 := sin_sq_add_cos_sq (m + a)
    calc |tan w - cos θ * (k * tan w')| =
          |(1 - cos θ * k) * tan w - cos θ * (k * (tan w' - tan w))| := by congr 1; ring
      _ ≤ |(1 - cos θ * k) * tan w| + |cos θ * (k * (tan w' - tan w))| := abs_sub _ _
      _ ≤ sin (m + a) ^ 2 * ω + 2 * σ := by
          refine add_le_add ?_ ?_
          · rw [abs_mul, abs_of_nonneg (by linarith)]
            exact mul_le_mul (by linarith) hw (abs_nonneg _) (sq_nonneg _)
          · rw [abs_mul, abs_of_nonneg hθ0]
            exact (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans hkd
      _ = _ := by ring

/-! ### The position of a partner along the arc -/

/-- The error of the level, seen by the rim point. -/
theorem level_error {ε β w θ xh ω e : ℝ} (hx : |sin w - xh| ≤ ε) (hω : ω ≤ 0.26)
    (hwε : |sin w| + ε ≤ ω) (hcw : 0.96 ≤ cos w) (hβ : 0 < cos β) (hθ : 0 ≤ cos θ)
    (he : |tan β - cos θ * tan w| ≤ e) :
    |(√(1 - xh ^ 2) - cos w) * (cos β * cos θ) + (xh - sin w) * sin β| ≤ ε * (e + ε) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hx
  have hxω : |xh| ≤ ω := by
    have := abs_sub_abs_le_abs_sub xh (sin w)
    rw [abs_sub_comm] at this
    linarith
  have hx2 : xh ^ 2 ≤ 0.26 ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hxω.trans hω) 2
  norm_num at hx2
  have hC2 : √(1 - xh ^ 2) ^ 2 = 1 - xh ^ 2 := sq_sqrt (by linarith)
  have hC : 0.96 ≤ √(1 - xh ^ 2) := le_sqrt_of_sq_le (by norm_num; linarith)
  set C := √(1 - xh ^ 2)
  obtain ⟨d, hd⟩ : ∃ d, d = xh - sin w := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = C - cos w := ⟨_, rfl⟩
  have hdε : |d| ≤ ε := by rw [hd, abs_sub_comm]; exact hx
  have hsw := sin_sq_add_cos_sq w
  have e1 : X * (C + cos w) = -(d * (xh + sin w)) := by
    rw [hX, hd]; linear_combination hC2 - hsw
  have e2 : |X| ≤ 0.3 * |d| := by
    have g1 : |X| * 1.92 ≤ |X| * (C + cos w) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have g2 : |X| * (C + cos w) = |d| * |xh + sin w| := by
      rw [← abs_of_pos (by linarith : 0 < C + cos w), ← abs_mul, e1, abs_neg, abs_mul]
    have g3 : |xh + sin w| ≤ 0.52 := (abs_add_le _ _).trans (by linarith)
    have g4 := mul_le_mul_of_nonneg_left g3 (abs_nonneg d)
    linarith [abs_nonneg d]
  have e3 : X = -(d * tan w) - (d ^ 2 + X ^ 2) / (2 * cos w) := by
    rw [tan_eq_sin_div_cos]
    field_simp
    rw [hX, hd]
    linear_combination hC2 - hsw
  have hq : (d ^ 2 + X ^ 2) / (2 * cos w) ≤ ε * ε := by
    rw [div_le_iff₀ (by linarith)]
    have g1 : X ^ 2 ≤ (0.3 * |d|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e2 2
    have g2 : |d| ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdε 2
    rw [mul_pow, sq_abs] at g1
    rw [sq_abs] at g2
    nlinarith [sq_nonneg ε]
  have hq0 : 0 ≤ (d ^ 2 + X ^ 2) / (2 * cos w) := by positivity
  have hsβ : sin β = cos β * tan β := by rw [tan_eq_sin_div_cos]; field_simp
  have e4 : (C - cos w) * (cos β * cos θ) + (xh - sin w) * sin β =
      cos β * (d * (tan β - cos θ * tan w)) -
        cos β * cos θ * ((d ^ 2 + X ^ 2) / (2 * cos w)) := by
    rw [← hX, ← hd, hsβ]
    linear_combination (cos β * cos θ) * e3
  rw [e4]
  have hβ1 := cos_le_one β
  have g5 : |cos β * (d * (tan β - cos θ * tan w))| ≤ ε * e := by
    rw [abs_mul, abs_of_pos hβ, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) hβ1).trans
      (mul_le_mul hdε he (abs_nonneg _) hε)
  have g6 : |cos β * cos θ * ((d ^ 2 + X ^ 2) / (2 * cos w))| ≤ ε * ε := by
    rw [abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left hq0 ?_).trans hq
    exact (mul_le_of_le_one_left hθ hβ1).trans (cos_le_one θ)
  calc _ ≤ _ := abs_sub _ _
    _ ≤ ε * e + ε * ε := add_le_add g5 g6
    _ = _ := by ring

/-- The position of a partner along the arc, compared with `θ`. -/
theorem Close.along {ε β w θ yh xh ω e₁ e₂ : ℝ} (h : Close ε β w θ yh xh) (hω : ω ≤ 0.26)
    (hwε : |sin w| + ε ≤ ω) (hcw : 0.96 ≤ cos w) (hβ : 0 < cos β) (hθ : 0 ≤ cos θ)
    (hsθ : 0 ≤ sin θ) (he₁ : |tan β - cos θ * tan w| ≤ e₁) (he₂ : |tan w - cos θ * tan β| ≤ e₂) :
    |√(1 - xh ^ 2) * cos θ * cos β - yh * cos β| ≤ ε * (sin θ + e₁ + e₂ + 2 * ε) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h.level
  have he0 : 0 ≤ e₂ := (abs_nonneg _).trans he₂
  have k1 := level_error h.level hω hwε hcw hβ hθ he₁
  have hS : sin (arcDist β w θ) ≤ sin θ + e₂ := by
    have hid : 1 - (cos w * cos θ * cos β + sin w * sin β) ^ 2 =
        (cos w * sin θ) ^ 2 + (cos w * cos β * (tan w - cos θ * tan β)) ^ 2 := by
      have t1 : cos w * cos β * (tan w - cos θ * tan β) =
          sin w * cos β - cos w * cos θ * sin β := by
        rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]
        field_simp
      rw [t1]
      linear_combination (-cos w ^ 2) * sin_sq_add_cos_sq θ - sin_sq_add_cos_sq w -
        (cos w ^ 2 * cos θ ^ 2 + sin w ^ 2) * sin_sq_add_cos_sq β
    rw [arcDist, sin_arccos, hid]
    refine sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have t1 : cos w * sin θ ≤ sin θ := mul_le_of_le_one_left hsθ (cos_le_one w)
    have t2 := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ cos w) hsθ) t1 2
    have t3 : |cos w * cos β * (tan w - cos θ * tan β)| ≤ e₂ := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) hβ.le)]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans he₂
      exact (mul_le_of_le_one_left hβ.le (cos_le_one w)).trans (cos_le_one β)
    have t4 := pow_le_pow_left₀ (abs_nonneg _) t3 2
    rw [sq_abs] at t4
    nlinarith [mul_nonneg hsθ he0]
  have k2 := abs_cos_sub_le_mul h.dist
    (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _))
  rw [h.cos_partner, (arcDist_cos_sin (by linarith) hsθ).1] at k2
  have e : √(1 - xh ^ 2) * cos θ * cos β - yh * cos β =
      ((√(1 - xh ^ 2) - cos w) * (cos β * cos θ) + (xh - sin w) * sin β) +
        (cos w * cos θ * cos β + sin w * sin β - (yh * cos β + xh * sin β)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have k3 : ε * (sin (arcDist β w θ) + ε) ≤ ε * (sin θ + e₂ + ε) := by gcongr
  linarith

/-- The gap of the cosines beats the errors. -/
theorem tilt_gap {ε ω S T t : ℝ} (hε : 0 < ε) (hω0 : 0 ≤ ω) (hω : ω ≤ 0.26) (hS : 0 < S)
    (hSε : 100 * ε ≤ S) (hT : 0 ≤ T) (ht : S + 4.6 * ω * S + 10 * ε ≤ t * S)
    (hd : |T - S| ≤ ε * t) :
    T + 3.6 * ω * S + 2.1 * ε < (1 - 1.5 * ω ^ 2) * (t / 2 * (S + T)) := by
  have hωS : 0 ≤ ω * S := by positivity
  have hω2 : ω ^ 2 ≤ 0.26 * ω := by nlinarith
  have hC : 0.8986 ≤ 1 - 1.5 * ω ^ 2 := by nlinarith
  have ht1 : 1 ≤ t := by
    by_contra h
    nlinarith
  rcases le_or_gt 3 t with h3 | h3
  · have k1 : 0.8986 * (1.5 * (S + T)) ≤ (1 - 1.5 * ω ^ 2) * (t / 2 * (S + T)) :=
      mul_le_mul hC (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)
        (by linarith)
    have k2 : ω * S ≤ 0.26 * S := by gcongr
    linarith
  · obtain ⟨u, rfl⟩ : ∃ u, T = S + u := ⟨T - S, by ring⟩
    rw [add_sub_cancel_left] at hd
    have hu : |u| ≤ 3 * ε := by nlinarith
    have k1 : (1 - 1.5 * ω ^ 2) * (S + 4.6 * ω * S + 10 * ε) ≤ (1 - 1.5 * ω ^ 2) * (t * S) :=
      mul_le_mul_of_nonneg_left ht (by linarith)
    have k2 : |u * ((1 - 1.5 * ω ^ 2) * (t / 2) - 1)| ≤ 3 * ε * 0.6 := by
      rw [abs_mul]
      refine mul_le_mul hu (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) (by linarith)
      · nlinarith
      · nlinarith [sq_nonneg ω]
    have k3 := (abs_le.1 k2).1
    have k4 : ω ^ 2 * S ≤ 0.26 * ω * S := by gcongr
    have k5 : ω ^ 2 * (ω * S) ≤ 0.26 ^ 2 * (ω * S) := by gcongr
    have k6 : 0.8986 * (10 * ε) ≤ (1 - 1.5 * ω ^ 2) * (10 * ε) := by gcongr
    have e1 : (1 - 1.5 * ω ^ 2) * (t / 2 * (S + (S + u))) =
        (1 - 1.5 * ω ^ 2) * (t * S) + u * ((1 - 1.5 * ω ^ 2) * (t / 2) - 1) + u := by ring
    have e2 : (1 - 1.5 * ω ^ 2) * (S + 4.6 * ω * S + 10 * ε) =
        S - 1.5 * (ω ^ 2 * S) + 4.6 * (ω * S) - 6.9 * (ω ^ 2 * (ω * S)) +
          (1 - 1.5 * ω ^ 2) * (10 * ε) := by ring
    rw [e1]
    rw [e2] at k1
    norm_num at k5
    linarith

/-! ### The two cuts of a piece -/

/-- What we know about a level `w`, a slab level `w'`, and a piece `[m - a, m + a]`. -/
structure Piece (ε ω σ w w' m a : ℝ) : Prop where
  eps_pos : 0 < ε
  ω_le : ω ≤ 0.26
  σ_le : σ ≤ 0.01 * ε
  w_le : |w| ≤ ω
  w'_le : |w'| ≤ ω
  tan_le : |tan w| ≤ ω
  sinw_le : |sin w| + ε ≤ ω
  near : |w - w'| ≤ σ
  a_pos : 0 < a
  a_le : a ≤ m
  end_le : m + a ≤ π / 2

variable {ε ω σ w w' m a : ℝ}

/-- The error along the arc, at a cut with sine `S`. -/
theorem Piece.along (P : Piece ε ω σ w w' m a) {θ yh xh S : ℝ}
    (h : Close ε (tilt w' m a) w θ yh xh) (h1 : m - a ≤ θ) (h2 : θ ≤ m + a)
    (hS : 2 * sin m * sin a + sin (m + a) ^ 2 ≤ 3.6 * S) :
    |√(1 - xh ^ 2) * cos θ * cos (tilt w' m a) - yh * cos (tilt w' m a)| ≤
        ε * (sin θ + 3.6 * ω * S + 2.1 * ε) ∧
      1 - 1.5 * ω ^ 2 ≤ √(1 - xh ^ 2) * cos (tilt w' m a) ∧ 0 < cos (tilt w' m a) := by
  have hπ := pi_gt_three
  have ha := P.a_pos
  have ham := P.a_le
  have hm := P.end_le
  have hω := P.ω_le
  have hε := P.eps_pos
  have hω0 : 0 ≤ ω := (abs_nonneg _).trans P.w_le
  have key : ∀ {v : ℝ}, |v| ≤ ω → 1 - ω ^ 2 / 2 ≤ cos v := fun {v} hv => by
    have g1 := one_sub_sq_div_two_le_cos (x := v)
    have g2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
    rw [sq_abs] at g2
    linarith
  have hω2 : ω ^ 2 ≤ 0.0676 := by nlinarith
  have hcw := key P.w_le
  have hβ : |tilt w' m a| ≤ ω := (abs_tilt_le (slope_mem ha.le ham hm (by linarith))
    (by linarith [P.w'_le])).trans P.w'_le
  have hcβ := key hβ
  obtain ⟨e1, e2⟩ := tilt_errors ha.le ham hm (by linarith) h1 h2 P.tan_le
    (tan_diff_le (P.w_le.trans hω) (P.w'_le.trans hω) P.near)
  have k := h.along hω P.sinw_le (by linarith) (by linarith)
    (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) e1 e2
  refine ⟨k.trans (mul_le_mul_of_nonneg_left ?_ hε.le), ?_, by linarith⟩
  · have := mul_le_mul_of_nonneg_left hS hω0
    linarith [P.σ_le]
  · have hx : xh ^ 2 ≤ ω ^ 2 := by
      have g1 := abs_sub_abs_le_abs_sub xh (sin w)
      rw [abs_sub_comm] at g1
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [h.level, P.sinw_le]) 2
    have hC : 1 - ω ^ 2 ≤ √(1 - xh ^ 2) := le_sqrt_of_sq_le (by nlinarith [sq_nonneg ω])
    calc 1 - 1.5 * ω ^ 2 ≤ (1 - ω ^ 2) * (1 - ω ^ 2 / 2) := by nlinarith [sq_nonneg (ω ^ 2)]
      _ ≤ _ := mul_le_mul hC hcβ (by linarith) (sqrt_nonneg _)

/-- **Margin at the lower cut of a piece.** -/
theorem Piece.cut_lower (P : Piece ε ω σ w w' m a) {θ yh xh κ : ℝ}
    (h : Close ε (tilt w' m a) w θ yh xh) (hma : 2 * a ≤ m - a)
    (hκ : ε ≤ κ * sin (m - a)) (hεS : 100 * ε ≤ sin (m - a))
    (h1 : m - a + ε * (1 + 4.6 * ω + 10 * κ) ≤ θ) (h2 : θ ≤ m + a) :
    yh < √(1 - xh ^ 2) * cos (m - a) := by
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  have ha := P.a_pos
  have hm := P.end_le
  have hε := P.eps_pos
  have hω0 : 0 ≤ ω := (abs_nonneg _).trans P.w_le
  have hS0 : 0 < sin (m - a) := by linarith
  have hκ0 : 0 < κ := pos_of_mul_pos_left (hε.trans_le hκ) hS0.le
  have hθ1 : m - a ≤ θ := by
    have : 0 ≤ ε * (1 + 4.6 * ω + 10 * κ) := by positivity
    linarith
  have hB : sin (m + a) ≤ 2 * sin (m - a) := by
    have g1 : sin (2 * a) ≤ sin (m - a) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hma
    have g2 : 0 ≤ sin (2 * a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [show m + a = (m - a) + 2 * a by ring, sin_add]
    have g3 := mul_le_mul_of_nonneg_left (cos_le_one (2 * a)) hS0.le
    have g4 := mul_le_mul_of_nonneg_right (cos_le_one (m - a)) g2
    linarith
  have hmB : sin m ≤ sin (m + a) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) hm (by linarith)
  have hB0 : 0 ≤ sin (m + a) := by
    have := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ m) (by linarith)
    linarith
  have hsa : sin a ≤ 0.3927 := (sin_le ha.le).trans (by linarith)
  have hsa0 : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha.le (by linarith)
  have hS : 2 * sin m * sin a + sin (m + a) ^ 2 ≤ 3.6 * sin (m - a) := by
    have g1 : sin m * sin a ≤ 2 * sin (m - a) * 0.3927 :=
      mul_le_mul (hmB.trans hB) hsa hsa0 (by linarith)
    have g2 : sin (m + a) ^ 2 ≤ sin (m + a) * 1 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (sin_le_one _) hB0
    linarith
  obtain ⟨k1, k2, k3⟩ := P.along h hθ1 h2 hS
  have hT : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  obtain ⟨t, ht⟩ : ∃ t, θ - (m - a) = ε * t := ⟨(θ - (m - a)) / ε, by field_simp⟩
  have ht1 : 1 + 4.6 * ω + 10 * κ ≤ t := le_of_mul_le_mul_left (by linarith) hε
  have hgap := tilt_gap hε hω0 P.ω_le hS0 hεS hT (t := t)
    (by nlinarith [mul_le_mul_of_nonneg_right ht1 hS0.le])
    (((abs_sin_sub_le θ (m - a)).trans_eq (abs_of_nonneg (by linarith))).trans_eq ht)
  have hcos := cos_gap (by linarith) hθ1 (by linarith : θ ≤ π / 2)
  rw [ht] at hcos
  have ht0 : 0 ≤ t := by linarith
  have hfin : ε * (sin θ + 3.6 * ω * sin (m - a) + 2.1 * ε) <
      √(1 - xh ^ 2) * cos (tilt w' m a) * (cos (m - a) - cos θ) := by
    calc _ < ε * ((1 - 1.5 * ω ^ 2) * (t / 2 * (sin (m - a) + sin θ))) :=
          mul_lt_mul_of_pos_left hgap hε
      _ = (1 - 1.5 * ω ^ 2) * (ε * t / 2 * (sin (m - a) + sin θ)) := by ring
      _ ≤ _ := mul_le_mul k2 hcos (by positivity) (by
          have : ω ^ 2 ≤ 0.26 ^ 2 := pow_le_pow_left₀ hω0 P.ω_le 2
          norm_num at this
          linarith)
  refine lt_of_mul_lt_mul_right ?_ k3.le
  linarith [(abs_le.1 k1).1]

/-- **Margin at the upper cut of a piece.** -/
theorem Piece.cut_upper (P : Piece ε ω σ w w' m a) {θ yh xh κ : ℝ}
    (h : Close ε (tilt w' m a) w θ yh xh)
    (hκ : ε ≤ κ * sin (m + a)) (hεS : 100 * ε ≤ sin (m + a))
    (h1 : m - a ≤ θ) (h2 : θ ≤ m + a - ε * (1 + 4.6 * ω + 10 * κ)) :
    √(1 - xh ^ 2) * cos (m + a) < yh := by
  have hπ0 := pi_pos
  have ha := P.a_pos
  have ham := P.a_le
  have hm := P.end_le
  have hε := P.eps_pos
  have hω0 : 0 ≤ ω := (abs_nonneg _).trans P.w_le
  have hS0 : 0 < sin (m + a) := by linarith
  have hκ0 : 0 < κ := pos_of_mul_pos_left (hε.trans_le hκ) hS0.le
  have hθ1 : θ ≤ m + a := by
    have : 0 ≤ ε * (1 + 4.6 * ω + 10 * κ) := by positivity
    linarith
  have hmB : sin m ≤ sin (m + a) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) hm (by linarith)
  have hsa0 : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha.le (by linarith)
  have hS : 2 * sin m * sin a + sin (m + a) ^ 2 ≤ 3.6 * sin (m + a) := by
    have g1 : sin m * sin a ≤ sin (m + a) * 1 := mul_le_mul hmB (sin_le_one a) hsa0 hS0.le
    have g2 : sin (m + a) ^ 2 ≤ sin (m + a) * 1 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (sin_le_one _) hS0.le
    linarith
  obtain ⟨k1, k2, k3⟩ := P.along h h1 hθ1 hS
  have hT : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  obtain ⟨t, ht⟩ : ∃ t, m + a - θ = ε * t := ⟨(m + a - θ) / ε, by field_simp⟩
  have ht1 : 1 + 4.6 * ω + 10 * κ ≤ t := le_of_mul_le_mul_left (by linarith) hε
  have hgap := tilt_gap hε hω0 P.ω_le hS0 hεS hT (t := t)
    (by nlinarith [mul_le_mul_of_nonneg_right ht1 hS0.le])
    (((abs_sin_sub_le θ (m + a)).trans_eq (by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)])).trans_eq ht)
  have hcos := cos_gap (by linarith) hθ1 hm
  rw [ht] at hcos
  have ht0 : 0 ≤ t := by linarith
  have hfin : ε * (sin θ + 3.6 * ω * sin (m + a) + 2.1 * ε) <
      √(1 - xh ^ 2) * cos (tilt w' m a) * (cos θ - cos (m + a)) := by
    calc _ < ε * ((1 - 1.5 * ω ^ 2) * (t / 2 * (sin (m + a) + sin θ))) :=
          mul_lt_mul_of_pos_left hgap hε
      _ = (1 - 1.5 * ω ^ 2) * (ε * t / 2 * (sin θ + sin (m + a))) := by ring
      _ ≤ _ := mul_le_mul k2 hcos (by positivity) (by
          have : ω ^ 2 ≤ 0.26 ^ 2 := pow_le_pow_left₀ hω0 P.ω_le 2
          norm_num at this
          linarith)
  refine lt_of_mul_lt_mul_right ?_ k3.le
  linarith [(abs_le.1 k1).2]

/-! ### Lengths of chords -/

theorem tan_sub_le_wide {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.7854) :
    tan a - a ≤ a ^ 3 / 3 * (1 + 1.2 * a ^ 2) := by
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have h1 := (abs_le.1 (cos_bound (x := a) (by rw [abs_of_nonneg ha]; linarith))).1
  have h2 := (abs_le.1 (sin_bound (x := a) (by rw [abs_of_nonneg ha]; linarith))).2
  rw [abs_of_nonneg ha] at h1 h2
  rw [tan_eq_sin_div_cos, sub_le_iff_le_add, div_le_iff₀ hc]
  have h3 : (a ^ 3 / 3 * (1 + 1.2 * a ^ 2) + a) * (1 - a ^ 2 / 2 - a ^ 4 * (5 / 96)) ≤
      (a ^ 3 / 3 * (1 + 1.2 * a ^ 2) + a) * cos a :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have q : a ^ 2 ≤ 0.61686 := by nlinarith
  have k1 : 0 ≤ a ^ 5 * (0.4 - 1 / 6 - 5 / 96 - 1 / 100 - (0.2 + 5 / 288) * a ^ 2 -
      0.4 * 5 / 96 * (a ^ 2 * a ^ 2)) := by
    refine mul_nonneg (by positivity) ?_
    nlinarith [sq_nonneg a]
  linarith

/-- `arccos` is Hölder continuous. -/
theorem arccos_shift {x y d : ℝ} (hx : -1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hd : y - x ≤ 2 * d ^ 2)
    (h0 : 0 ≤ d) : arccos x ≤ arccos y + π * d := by
  have hπ := pi_pos
  have a1 := arccos_nonneg y
  have a2 := arccos_le_pi x
  have a3 : arccos y ≤ arccos x := arccos_le_arccos hxy
  set A := arccos x with hA
  set B := arccos y with hB
  have e : y - x = 2 * sin ((A + B) / 2) * sin ((A - B) / 2) := by
    rw [← cos_arccos (by linarith : -1 ≤ y) hy, ← cos_arccos hx (by linarith : x ≤ 1), ← hA, ← hB,
      cos_sub_cos, show (B - A) / 2 = -((A - B) / 2) by ring, sin_neg, add_comm B A]
    ring
  have s0 : 0 ≤ sin ((A - B) / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s1 : sin ((A - B) / 2) ≤ sin ((A + B) / 2) := by
    rcases le_total ((A + B) / 2) (π / 2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith)
    · rw [← sin_pi_sub ((A + B) / 2)]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by
        linarith [arccos_le_pi y])
  have s2 : sin ((A - B) / 2) ≤ d := by
    refine (abs_le_of_sq_le_sq' ?_ h0).2
    nlinarith
  have s3 := mul_le_sin (x := (A - B) / 2) (by linarith) (by linarith)
  have s4 : 2 / π * ((A - B) / 2) = (A - B) / π := by ring
  rw [s4] at s3
  have := (div_le_iff₀ hπ).1 (s3.trans s2)
  linarith

end Stability

end

end
