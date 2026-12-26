/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.StabilityCell

/-!
# Sharp margins and trigonometric sums for the stability theorem

* `Close.cut_sharp`: near a cut of the level arcs at angle `c`, a point is seen on the correct side
  as soon as it keeps the angular distance `cutWidth ε ω c = ε (1 + (3.5 ω + 64 ε) / sin c)`. Here
  `ω` bounds the level of the arc. The leading term `ε` is the best possible for this method.
* `sum_cos_le`, `sum_cos_cube_le`, `sum_cos_sq_div_sin_le`: sums over the cuts `c = i ℓ`.
* `integral_arc_sym`, `integral_quad`: the integrals over the levels of a sector.
-/

open MeasureTheory Set Real

@[expose] public section

noncomputable section

namespace Stability

/-! ### Margins at a cut -/

/-- The width of the strip lost on each side of a cut at angle `c`, on levels up to `ω`. -/
def cutWidth (ε ω c : ℝ) : ℝ := ε * (1 + (3.5 * ω + 64 * ε) / sin c)

/-- The rim point used for a level is turned towards the arc, up to the width `σ` of a slab. -/
theorem abs_perp_le {w w' β Q σ : ℝ} (hw : |w| ≤ 1) (hw' : |w'| ≤ 1) (hd : |w - w'| ≤ σ)
    (hβ : |β| ≤ |w'|) (hs : 0 ≤ β * w') (h0 : 0 ≤ Q) (h1 : Q ≤ 1) :
    |sin w * cos β - Q * sin β| ≤ |w| + σ := by
  have hπ := pi_gt_three
  have a1 : |sin w * cos β| ≤ |w| := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one β)).trans ?_
    simpa using abs_sin_sub_le w 0
  have a2 : |Q * sin β| ≤ |β| := by
    rw [abs_mul, abs_of_nonneg h0]
    refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ?_
    simpa using abs_sin_sub_le β 0
  have a3 : |w'| ≤ |w| + σ := by
    have := abs_sub_abs_le_abs_sub w' w
    rw [abs_sub_comm] at this
    linarith
  have hσ : 0 ≤ σ := (abs_nonneg _).trans hd
  have hβ1 := abs_le.1 (hβ.trans hw')
  have hw1 := abs_le.1 hw
  have hcβ : 0 ≤ cos β := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  -- same signs: the difference is at most the larger one
  have same : ∀ {x y : ℝ}, 0 ≤ x * y → |x - y| ≤ max |x| |y| := fun {x y} h => by
    refine abs_le_of_sq_le_sq' ?_ (le_max_of_le_left (abs_nonneg _)) |> abs_le.2
    rcases le_total |x| |y| with h2 | h2
    · rw [max_eq_right h2, sq_abs]
      have := mul_le_mul_of_nonneg_left h2 (abs_nonneg x)
      rw [abs_mul_abs_self, ← abs_mul, abs_of_nonneg h] at this
      nlinarith
    · rw [max_eq_left h2, sq_abs]
      have := mul_le_mul_of_nonneg_right h2 (abs_nonneg y)
      rw [abs_mul_abs_self, ← abs_mul, abs_of_nonneg h] at this
      nlinarith
  rcases le_or_gt 0 (w * w') with h | h
  · have hsign : 0 ≤ sin w * cos β * (Q * sin β) := by
      have hb : 0 ≤ sin w * sin β := by
        rcases eq_or_ne w' 0 with h2 | h2
        · have : β = 0 := by simpa [h2] using hβ
          simp [this]
        · rcases lt_or_gt_of_ne h2 with h3 | h3
          · exact mul_nonneg_of_nonpos_of_nonpos
              (sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by linarith))
              (sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by linarith))
          · exact mul_nonneg
              (sin_nonneg_of_nonneg_of_le_pi (nonneg_of_mul_nonneg_left h h3) (by linarith))
              (sin_nonneg_of_nonneg_of_le_pi (nonneg_of_mul_nonneg_left hs h3) (by linarith))
      calc 0 ≤ cos β * Q * (sin w * sin β) := by positivity
        _ = _ := by ring
    exact (same hsign).trans (max_le (by linarith) (by linarith))
  · have h2 : |w| + |w'| = |w - w'| := by
      rcases lt_or_gt_of_ne (show w ≠ 0 by rintro rfl; simp at h) with h3 | h3
      · have h4 : 0 < w' := by nlinarith
        rw [abs_of_neg h3, abs_of_pos h4, abs_of_neg (by linarith)]; ring
      · have h4 : w' < 0 := by nlinarith
        rw [abs_of_pos h3, abs_of_neg h4, abs_of_pos (by linarith)]; ring
    refine (abs_sub _ _).trans ?_
    linarith [abs_nonneg w]

/-- The case of a wide gap in `cut_gap`. -/
theorem gap_far {ε ω S T t : ℝ} (hε : 0 < ε) (hω0 : 0 ≤ ω) (hω : ω ≤ 0.221) (hSω : ω ≤ S)
    (hSε : 100 * ε ≤ S) (hT : 0 ≤ T) (ht : 10 ≤ t) :
    (T + 2 * ω + ε) * (1 + 0.1135 * ω) + (2 * ω + ε) * 0.556 <
      (1 - 0.1105 * ω) * (t / 2 * (S + T)) := by
  have k1 : 5 * (S + T) ≤ t / 2 * (S + T) := by gcongr <;> linarith
  have k2 : 0.9755 * (5 * (S + T)) ≤ (1 - 0.1105 * ω) * (t / 2 * (S + T)) :=
    mul_le_mul (by linarith) k1 (by linarith) (by linarith)
  have k3 : (T + 2 * ω + ε) * (1 + 0.1135 * ω) ≤ (T + 2 * ω + ε) * 1.03 := by
    gcongr
    linarith
  linarith

/-- The case of a narrow gap in `cut_gap`. -/
theorem gap_near {ε ω S u t : ℝ} (hε : 0 < ε) (hω0 : 0 ≤ ω) (hω : ω ≤ 0.221)
    (hS1 : S ≤ 1) (hSε : 100 * ε ≤ S) (hu : |u| ≤ 10 * ε) (ht0 : 0 < t) (ht : t ≤ 10)
    (h : S + 3.5 * ω + 64 * ε ≤ t * S) :
    (S + u + 2 * ω + ε) * (1 + 0.1135 * ω) + (2 * ω + ε) * 0.556 <
      (1 - 0.1105 * ω) * (t / 2 * (S + (S + u))) := by
  have hC0 : 0 < 1 - 0.1105 * ω := by linarith
  have k1 : (1 - 0.1105 * ω) * (S + 3.5 * ω + 64 * ε) ≤ (1 - 0.1105 * ω) * (t * S) :=
    mul_le_mul_of_nonneg_left h hC0.le
  have k2 : -(50 * ε) ≤ (1 - 0.1105 * ω) * (t / 2 * u) := by
    have a1 : |t / 2 * u| ≤ 5 * (10 * ε) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < t / 2)]
      exact mul_le_mul (by linarith) hu (abs_nonneg _) (by norm_num)
    have a2 : |(1 - 0.1105 * ω) * (t / 2 * u)| ≤ 1 * (5 * (10 * ε)) := by
      rw [abs_mul, abs_of_pos hC0]
      exact mul_le_mul (by linarith) a1 (abs_nonneg _) (by norm_num)
    linarith [(abs_le.1 a2).1]
  have k3 : S * ω ≤ 1 * ω := mul_le_mul_of_nonneg_right hS1 hω0
  have k4 : (u + ε) * (1 + 0.1135 * ω) ≤ 11 * ε * 1.03 :=
    mul_le_mul (by linarith [(abs_le.1 hu).2]) (by linarith) (by linarith) (by linarith)
  have k5 : 0.9755 * (3.5 * ω + 64 * ε) ≤ (1 - 0.1105 * ω) * (3.5 * ω + 64 * ε) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have k6 : ω * ω ≤ 0.221 * ω := mul_le_mul_of_nonneg_right hω hω0
  have e1 : (1 - 0.1105 * ω) * (t / 2 * (S + (S + u))) =
      (1 - 0.1105 * ω) * (t * S) + (1 - 0.1105 * ω) * (t / 2 * u) := by ring
  have e2 : (S + u + 2 * ω + ε) * (1 + 0.1135 * ω) =
      S + 0.1135 * (S * ω) + 2 * ω + 0.227 * (ω * ω) + (u + ε) * (1 + 0.1135 * ω) := by ring
  have e3 : (1 - 0.1105 * ω) * (S + 3.5 * ω + 64 * ε) =
      S - 0.1105 * (S * ω) + (1 - 0.1105 * ω) * (3.5 * ω + 64 * ε) := by ring
  rw [e1, e2]
  linarith

/-- The gap of the cosines at a cut beats the errors. Here `S = sin c` and `T = sin θ`. -/
theorem cut_gap {ε ω c T g : ℝ} (hε : 0 < ε) (hω0 : 0 ≤ ω) (hω : ω ≤ 0.221) (hS0 : 0 < sin c)
    (hS1 : sin c ≤ 1) (hSω : ω ≤ sin c) (hSε : 100 * ε ≤ sin c) (hT : 0 ≤ T)
    (h1 : cutWidth ε ω c ≤ g) (h2 : |T - sin c| ≤ g) :
    ε * ((T + 2 * ω + ε) * (1 + 0.1135 * ω)) + ε * ((2 * ω + ε) * 0.556) <
      (1 - 0.1105 * ω) * (g / 2 * (sin c + T)) := by
  unfold cutWidth at h1
  generalize sin c = S at *
  obtain ⟨t, rfl⟩ : ∃ t, g = ε * t := ⟨g / ε, by field_simp⟩
  have ht : 1 + (3.5 * ω + 64 * ε) / S ≤ t := le_of_mul_le_mul_left h1 hε
  have ht1 : S + 3.5 * ω + 64 * ε ≤ t * S := by
    have := mul_le_mul_of_nonneg_right ht hS0.le
    rw [add_mul, div_mul_cancel₀ _ hS0.ne'] at this
    linarith
  have hq : 0 ≤ (3.5 * ω + 64 * ε) / S := by positivity
  have key : (T + 2 * ω + ε) * (1 + 0.1135 * ω) + (2 * ω + ε) * 0.556 <
      (1 - 0.1105 * ω) * (t / 2 * (S + T)) := by
    rcases le_or_gt 10 t with h10 | h10
    · exact gap_far hε hω0 hω hSω hSε hT h10
    · have hu : |T - S| ≤ 10 * ε := h2.trans (by nlinarith)
      have := gap_near hε hω0 hω hS1 hSε hu (by linarith) h10.le ht1
      rwa [add_sub_cancel] at this
  have k := mul_lt_mul_of_pos_left key hε
  calc _ = ε * ((T + 2 * ω + ε) * (1 + 0.1135 * ω) + (2 * ω + ε) * 0.556) := by ring
    _ < _ := k
    _ = _ := by ring

/-- **Sharp margin at a cut** `c` of the arcs. -/
theorem Close.cut_sharp {ε β w θ yh xh ω c : ℝ} (h : Close ε β w θ yh xh) (hε : 0 < ε)
    (hω : ω ≤ 0.221) (hβ : |β| ≤ ω) (hw : |w| ≤ ω)
    (hp : |sin w * cos β - cos w * cos θ * sin β| ≤ ω) (hc0 : 0 ≤ c) (hc : c ≤ π / 2)
    (hcω : ω ≤ sin c) (hcε : 100 * ε ≤ sin c) (hθ0 : 0 ≤ θ) (hθ : θ ≤ π / 2) :
    (c + cutWidth ε ω c ≤ θ → yh < √(1 - xh ^ 2) * cos c) ∧
      (θ ≤ c - cutWidth ε ω c → √(1 - xh ^ 2) * cos c < yh) := by
  have hπ := pi_pos
  have hω0 : 0 ≤ ω := (abs_nonneg _).trans hw
  have hsc1 := sin_le_one c
  have hsc : 0 < sin c := by linarith
  have small : ∀ {v : ℝ}, |v| ≤ ω → 1 - 0.1105 * ω ≤ cos v ∧ |sin v| ≤ ω := fun {v} hv => by
    have h1 := one_sub_sq_div_two_le_cos (x := v)
    have h2 := abs_sin_sub_le v 0
    rw [sin_zero, sub_zero, sub_zero] at h2
    exact ⟨by nlinarith [sq_abs v, abs_nonneg v], h2.trans hv⟩
  obtain ⟨cw, -⟩ := small hw
  obtain ⟨cb, sb⟩ := small hβ
  have hsθ : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hcc : 0 ≤ cos c := cos_nonneg_of_mem_Icc ⟨by linarith, hc⟩
  have hcw0 : 0 ≤ cos w := by linarith
  have hcb0 : 0 < cos β := by linarith
  have r1 := abs_radius_sub_le h.level (by linarith : ω ≤ 0.25) (by linarith) hw
  have hS : sin (arcDist β w θ) ≤ sin θ + ω := by
    have hid : 1 - (cos w * cos θ * cos β + sin w * sin β) ^ 2 =
        (cos w * sin θ) ^ 2 + (sin w * cos β - cos w * cos θ * sin β) ^ 2 := by
      linear_combination (-cos w ^ 2) * sin_sq_add_cos_sq θ - sin_sq_add_cos_sq w -
        (cos w ^ 2 * cos θ ^ 2 + sin w ^ 2) * sin_sq_add_cos_sq β
    rw [arcDist, sin_arccos, hid]
    refine sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have t1 : cos w * sin θ ≤ sin θ := mul_le_of_le_one_left hsθ (cos_le_one w)
    have t2 := pow_le_pow_left₀ (mul_nonneg hcw0 hsθ) t1 2
    have t3 := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs] at t3
    nlinarith [mul_nonneg hsθ hω0]
  have r2 := h.abs_sub_le hcw0 hsθ hcb0.le
    (abs_cos_sub_le_mul h.dist (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)))
  have r3 : |cos w * cos θ - yh| ≤ ε * ((sin θ + 2 * ω + ε) * (1 + 0.1135 * ω)) := by
    have t2 : |cos w * cos θ - yh| * cos β ≤ ε * (sin θ + 2 * ω + ε) := by
      calc _ ≤ _ := r2
        _ = ε * (sin (arcDist β w θ) + ε + |sin β|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hε.le
    have t3 : 1 ≤ cos β * (1 + 0.1135 * ω) := by
      have : (1 - 0.1105 * ω) * (1 + 0.1135 * ω) ≤ cos β * (1 + 0.1135 * ω) := by gcongr
      nlinarith
    calc |cos w * cos θ - yh| ≤ |cos w * cos θ - yh| * (cos β * (1 + 0.1135 * ω)) :=
          le_mul_of_one_le_right (abs_nonneg _) t3
      _ = |cos w * cos θ - yh| * cos β * (1 + 0.1135 * ω) := by ring
      _ ≤ ε * (sin θ + 2 * ω + ε) * (1 + 0.1135 * ω) := by gcongr
      _ = _ := by ring
  have r4 : |√(1 - xh ^ 2) * cos c - cos w * cos c| ≤ ε * ((2 * ω + ε) * 0.556) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hcc]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cos_le_one c)).trans r1
  -- the gap of the cosines beats both errors
  have gap : ∀ {g G : ℝ}, cutWidth ε ω c ≤ g → |sin θ - sin c| ≤ g →
      g / 2 * (sin c + sin θ) ≤ G →
      ε * ((sin θ + 2 * ω + ε) * (1 + 0.1135 * ω)) + ε * ((2 * ω + ε) * 0.556) < cos w * G :=
    fun {g G} h1 h2 h3 => by
      refine (cut_gap hε hω0 hω hsc hsc1 hcω hcε hsθ h1 h2).trans_le ?_
      have hg : 0 ≤ g := (abs_nonneg _).trans h2
      exact mul_le_mul cw h3 (by positivity) hcw0
  have e3 := abs_le.1 r3
  have e4 := abs_le.1 r4
  have hα : 0 ≤ cutWidth ε ω c := by unfold cutWidth; positivity
  constructor
  · intro hle
    have := gap (by linarith : cutWidth ε ω c ≤ θ - c)
      ((abs_sin_sub_le θ c).trans_eq (abs_of_nonneg (by linarith))) (cos_gap hc0 (by linarith) hθ)
    linarith
  · intro hle
    have := gap (by linarith : cutWidth ε ω c ≤ c - θ)
      ((abs_sin_sub_le θ c).trans_eq (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]))
      ((by rw [add_comm (sin c)] : _ = _).le.trans (cos_gap hθ0 (by linarith) hc))
    linarith

/-! ### Sums over the cuts -/

/-- `∑ cos (i ℓ) ≤ 1/ℓ - 1/2` over the interior cuts. -/
theorem sum_cos_le {n : ℕ} {l : ℝ} (hl : 0 < l) (hn : (n + 1) * l = π / 2) :
    ∑ i ∈ Finset.range n, cos ((i + 1) * l) ≤ 1 / l - 1 / 2 := by
  have hπ := pi_pos
  have hl2 : l ≤ π / 2 := by
    have : 0 ≤ (n : ℝ) * l := by positivity
    linarith
  have hs : 0 < sin (l / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos (l / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have tel : ∀ k : ℕ, 2 * sin (l / 2) * ∑ i ∈ Finset.range k, cos ((i + 1) * l) =
      sin (k * l + l / 2) - sin (l / 2) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      have e1 : ((k : ℝ) + 1) * l + l / 2 = (k + 1) * l + l / 2 := rfl
      have e2 : (k : ℝ) * l + l / 2 = (k + 1) * l - l / 2 := by ring
      rw [e2, sin_add, sin_sub]
      ring
  have h1 := tel n
  rw [show (n : ℝ) * l + l / 2 = π / 2 - l / 2 by linarith, sin_pi_div_two_sub] at h1
  have h2 : l / 2 * cos (l / 2) ≤ sin (l / 2) := by
    have := le_tan (x := l / 2) (by linarith) (by linarith)
    rwa [tan_eq_sin_div_cos, le_div_iff₀ hc] at this
  have h3 : cos (l / 2) ≤ sin (l / 2) * (2 / l) := by
    rw [← mul_div_assoc, le_div_iff₀ hl]
    linarith
  have h4 : 2 * sin (l / 2) * ∑ i ∈ Finset.range n, cos ((i + 1) * l) ≤
      2 * sin (l / 2) * (1 / l - 1 / 2) := by
    rw [h1]
    calc _ ≤ sin (l / 2) * (2 / l) - sin (l / 2) := by linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- `∑ cos³ (j ℓ) ≤ 1 + 2/(3 ℓ)`. -/
theorem sum_cos_cube_le {n : ℕ} {l : ℝ} (hl : 0 < l) (hn : (n + 1) * l = π / 2) :
    ∑ j ∈ Finset.range (n + 1), cos (j * l) ^ 3 ≤ 1 + 2 / 3 / l := by
  have hπ := pi_pos
  set f : ℝ → ℝ := fun x => sin x - sin x ^ 3 / 3 with hf
  have hd : ∀ x, HasDerivAt f (cos x ^ 3) x := fun x => by
    refine ((hasDerivAt_sin x).sub (((hasDerivAt_sin x).pow 3).div_const 3)).congr_deriv ?_
    norm_num
    linear_combination (-cos x) * sin_sq_add_cos_sq x
  have step : ∀ i : ℕ, i < n → cos ((i + 1) * l) ^ 3 * l ≤ f ((i + 1) * l) - f (i * l) :=
    fun i hi => by
      have hi1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      have b1 : ((i : ℝ) + 1) * l ≤ π / 2 := by nlinarith
      have b0 : 0 ≤ (i : ℝ) * l := by positivity
      have h1 : ∫ _ in (i * l)..((i + 1) * l), cos ((i + 1) * l) ^ 3 ≤
          ∫ x in (i * l)..((i + 1) * l), cos x ^ 3 := by
        refine intervalIntegral.integral_mono_on (by linarith) (by simp)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
        refine pow_le_pow_left₀ (cos_nonneg_of_mem_Icc ⟨by linarith, b1⟩) ?_ 3
        exact cos_le_cos_of_nonneg_of_le_pi (b0.trans hx.1) (by linarith) hx.2
      rw [intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          (Continuous.intervalIntegrable (by fun_prop) _ _)] at h1
      linarith
  have h2 : ∑ i ∈ Finset.range n, cos ((i + 1) * l) ^ 3 * l ≤ 2 / 3 := by
    refine (Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)).trans ?_
    have h3 := Finset.sum_range_sub (fun i : ℕ => f (i * l)) n
    push_cast at h3
    rw [h3, hf]
    simp only [zero_mul, sin_zero]
    have h4 : 0 ≤ sin (n * l) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    have h5 := sin_le_one (n * l)
    generalize sin (n * l) = x at *
    nlinarith [mul_nonneg (sq_nonneg (1 - x)) (by linarith : 0 ≤ x + 2)]
  rw [← Finset.sum_mul] at h2
  rw [Finset.sum_range_succ']
  push_cast
  rw [zero_mul, cos_zero, one_pow]
  have h6 : ∑ i ∈ Finset.range n, cos ((i + 1) * l) ^ 3 ≤ 2 / 3 / l := (le_div_iff₀ hl).2 h2
  linarith

theorem cos_le_quad {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ π / 2) : cos c ≤ 1 - 0.4 * c ^ 2 := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simp
  have h2 := sin_gt_sub_cube (x := c / 2) (by positivity)
  have h3 : c ^ 2 ≤ 2.4675 := by nlinarith [pi_lt_d4]
  have h4 : 0.897 * (c / 2) ≤ sin (c / 2) := by nlinarith
  have h5 := pow_le_pow_left₀ (by positivity) h4 2
  have e : cos c = 1 - 2 * sin (c / 2) ^ 2 := by
    rw [show c = 2 * (c / 2) by ring, cos_two_mul, cos_sq']; ring_nf
  rw [e]
  nlinarith

/-- The harmonic sum, in the form needed below. -/
theorem harmonic_le {n : ℕ} (hn : 5 ≤ n) :
    ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ 0.77 * √(n + 1) + 0.4934 * (1 - 1 / (n + 1)) := by
  have hb : ∀ {x y : ℝ}, 0 ≤ x → x ^ 2 ≤ y → x ≤ √y := fun _ h => le_sqrt_of_sq_le h
  induction n, hn using Nat.le_induction with
  | base =>
    have := hb (x := 2.449) (y := (5 : ℕ) + 1) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ] at this ⊢
    linarith
  | succ n hn ih =>
    rcases Nat.lt_or_ge n 7 with h7 | h7
    · interval_cases n
      · have := hb (x := 2.6457) (y := (5 + 1 : ℕ) + 1) (by norm_num) (by norm_num)
        norm_num [Finset.sum_range_succ] at this ⊢
        linarith
      · have := hb (x := 2.8284) (y := (6 + 1 : ℕ) + 1) (by norm_num) (by norm_num)
        norm_num [Finset.sum_range_succ] at this ⊢
        linarith
    rw [Finset.sum_range_succ]
    push_cast
    have hn7 : (7 : ℝ) ≤ n := by exact_mod_cast h7
    set m : ℝ := (n : ℝ) + 1 with hm
    have hm8 : 8 ≤ m := by linarith
    have a1 : √m ^ 2 = m := sq_sqrt (by linarith)
    have a2 : √(m + 1) ^ 2 = m + 1 := sq_sqrt (by linarith)
    have a3 : √m ≤ √(m + 1) := sqrt_le_sqrt (by linarith)
    have a4 : 0 < √(m + 1) := sqrt_pos.2 (by linarith)
    have a5 : 1 / m ≤ 0.77 * (√(m + 1) - √m) := by
      have b1 : 1 / m ≤ 0.385 / √(m + 1) := by
        rw [div_le_div_iff₀ (by linarith) a4, one_mul]
        refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
        rw [a2]
        nlinarith
      have b2 : 0.385 / √(m + 1) ≤ 0.77 * (√(m + 1) - √m) := by
        rw [div_le_iff₀ a4]
        nlinarith [mul_le_mul_of_nonneg_left a3 (sqrt_nonneg m)]
      linarith
    have a6 : 1 / (m + 1) ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith

/-- `∑ cos² c / sin c` over the interior cuts. -/
theorem sum_cos_sq_div_sin_le {n : ℕ} (hn5 : 5 ≤ n) {l : ℝ} (hl : 0 < l)
    (hn : (n + 1) * l = π / 2) :
    ∑ i ∈ Finset.range n, cos ((i + 1) * l) ^ 2 / sin ((i + 1) * l) ≤
      0.77 * √(n + 1) / l := by
  have hπ := pi_gt_d4
  have term : ∀ i ∈ Finset.range n, cos ((i + 1) * l) ^ 2 / sin ((i + 1) * l) ≤
      1 / ((i : ℝ) + 1) * (1 / l) - 0.4 * l * ((i : ℝ) + 1) := fun i hi => by
    have hi1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
    set c := ((i : ℝ) + 1) * l with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c < π / 2 := by nlinarith
    have hs : 0 < sin c := sin_pos_of_pos_of_lt_pi hc0 (by linarith)
    have hcc : 0 < cos c := cos_pos_of_mem_Ioo ⟨by linarith, hc1⟩
    have h1 : c * cos c ≤ sin c := by
      have := le_tan hc0.le hc1
      rwa [tan_eq_sin_div_cos, le_div_iff₀ hcc] at this
    have h2 := cos_le_quad hc0.le hc1.le
    have e : 1 / ((i : ℝ) + 1) * (1 / l) - 0.4 * l * ((i : ℝ) + 1) = (1 - 0.4 * c ^ 2) / c := by
      rw [hc]
      field_simp
    rw [e, div_le_div_iff₀ hs hc0]
    calc cos c ^ 2 * c = c * cos c * cos c := by ring
      _ ≤ sin c * (1 - 0.4 * c ^ 2) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hg : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) = n * (n + 1) / 2 := by
    clear term hn hn5
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [hg]
  have h1 := mul_le_mul_of_nonneg_right (harmonic_le hn5) (by positivity : 0 ≤ 1 / l)
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have h2 : 0.4934 * (1 - 1 / ((n : ℝ) + 1)) * (1 / l) ≤ 0.4 * l * (n * (n + 1) / 2) := by
    have e1 : 0.4934 * (1 - 1 / ((n : ℝ) + 1)) * (1 / l) =
        0.4934 * (n / ((n + 1) * l)) := by
      field_simp
      ring
    have e2 : 0.4 * l * ((n : ℝ) * (n + 1) / 2) = 0.2 * n * ((n + 1) * l) := by ring
    rw [e1, e2, hn, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    have : 2.467 ≤ π / 2 * (π / 2) := by nlinarith
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have e3 : 0.77 * √((n : ℝ) + 1) / l = 0.77 * √((n : ℝ) + 1) * (1 / l) := by ring
  rw [e3]
  linarith

/-! ### Small angles -/

theorem tan_sub_le_sharp {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.25) :
    tan a - a ≤ a ^ 3 / 3 * (1 + 0.75 * a ^ 2) := by
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have h1 := (abs_le.1 (cos_bound (x := a) (by rw [abs_of_nonneg ha]; linarith))).1
  have h2 := (abs_le.1 (sin_bound (x := a) (by rw [abs_of_nonneg ha]; linarith))).2
  rw [abs_of_nonneg ha] at h1 h2
  rw [tan_eq_sin_div_cos, sub_le_iff_le_add, div_le_iff₀ hc]
  have h3 : (a ^ 3 / 3 * (1 + 0.75 * a ^ 2) + a) * (1 - a ^ 2 / 2 - a ^ 4 * (5 / 96)) ≤
      (a ^ 3 / 3 * (1 + 0.75 * a ^ 2) + a) * cos a :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have q : a ^ 2 ≤ 0.0625 := by nlinarith
  have k1 : 0 ≤ a ^ 5 * (0.25 - 1 / 6 - 5 / 96 - 1 / 100 - (0.125 + 5 / 288) * a ^ 2 -
      0.25 * 5 / 96 * (a ^ 2 * a ^ 2)) := by
    refine mul_nonneg (by positivity) ?_
    nlinarith [sq_nonneg a]
  linarith

/-! ### Integrals over the levels -/

/-- The area of a sector that is moved in by `s`. -/
theorem integral_arc_sym {η s : ℝ} (hs : 0 ≤ s) (hsη : s < η) (hη' : η < π / 2) :
    ContinuousOn (fun w => cos w * arcEnd η (|w| + s)) (Icc (-(η - s)) (η - s)) ∧
    2 * η - π * s ≤ ∫ w in Icc (-(η - s)) (η - s), cos w * arcEnd η (|w| + s) := by
  set f : ℝ → ℝ := fun w => cos w * arcEnd η (|w| + s) with hf
  have hcont : ContinuousOn f (Icc (-(η - s)) (η - s)) :=
    continuous_cos.continuousOn.mul
      ((continuous_arccos.comp_continuousOn (continuousOn_tan_div hη')).comp
        (by fun_prop) fun w hw => by
          have := abs_le.2 hw
          exact ⟨by positivity, by linarith⟩)
  refine ⟨hcont, ?_⟩
  set c := η - s with hc
  have hc0 : 0 ≤ c := by linarith
  have hi1 : IntervalIntegrable f volume (-c) 0 :=
    (hcont.mono (Icc_subset_Icc le_rfl hc0)).intervalIntegrable_of_Icc (by linarith)
  have hi2 : IntervalIntegrable f volume 0 c :=
    (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hc0
  have hsym : ∫ w in (-c)..0, f w = ∫ w in (0 : ℝ)..c, f w := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := c) f
    rw [neg_zero] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun w _ => by simp only [hf, cos_neg, abs_neg]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hsym]
  have e : ∫ w in (0 : ℝ)..c, f w = ∫ w in (0 : ℝ)..c, cos w * arcEnd η (w + s) := by
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le hc0] at hw
    simp only [hf, abs_of_nonneg hw.1]
  rw [e]
  linarith [integral_arc_shift hs hsη hη']

/-- `∫ (a + b |w| + d w²)` over a symmetric interval. -/
theorem integral_quad (a b d : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    ∫ w in Icc (-W) W, (a + b * |w| + d * w ^ 2) = 2 * a * W + b * W ^ 2 + 2 / 3 * d * W ^ 3 := by
  set f : ℝ → ℝ := fun w => a + b * |w| + d * w ^ 2 with hf
  have hcont : Continuous f := by fun_prop
  have hsym : ∫ w in (-W)..0, f w = ∫ w in (0 : ℝ)..W, f w := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := W) f
    rw [neg_zero] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun w _ => by simp only [hf, abs_neg, neg_sq]
  have e : ∫ w in (0 : ℝ)..W, f w = a * W + b * (W ^ 2 / 2) + d * (W ^ 3 / 3) := by
    have e1 : ∫ w in (0 : ℝ)..W, f w = ∫ w in (0 : ℝ)..W, (a + b * w + d * w ^ 2) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [uIcc_of_le hW] at hw
      simp only [hf, abs_of_nonneg hw.1]
    rw [e1, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w => a * w + b * (w ^ 2 / 2) + d * (w ^ 3 / 3))
      (fun w _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · ring
    · refine ((((hasDerivAt_id w).const_mul a).add
        (((hasDerivAt_pow 2 w).div_const 2).const_mul b)).add
        (((hasDerivAt_pow 3 w).div_const 3).const_mul d)).congr_deriv ?_
      norm_num
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _), hsym, e]
  ring

end Stability

end

end
