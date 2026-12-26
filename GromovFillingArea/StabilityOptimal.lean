/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.StabilityLevel
public import GromovFillingArea.StabilitySmall

/-!
# Stability of the hemisphere with tiles adapted to the level

If a filling is `ε`-close to the hemisphere in the sense of `ProfileClose`, then its area is at
least `2π - 10.1 ε^(4/5) - 72 ε` for `ε ≤ 10⁻⁵`.

We use the tiles of `StabilityLevel` with `N ≈ 1.284 ε^(-1/5)` sectors. The slab at level `w` is
cut into pieces of length about `ε^(1/5) / (0.63 (w/η)^(2/3))`. A cut costs `2ε` and a piece of
length `l` costs `w² l³ / 24`, so this choice balances the two losses on every level.
-/

open MeasureTheory Metric Set Real
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace Stability

/-! ### A polynomial bound for `t^(2/3)` and its integral -/

/-- An upper bound for `t^(2/3)` on `[0, 1]`. -/
def capPoly (t : ℝ) : ℝ := 0.0778 + 1.5114 * t - 1.037 * t ^ 2 + 0.4692 * t ^ 3

theorem two_thirds_le_line {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) :
    t ^ (2 / 3 : ℝ) ≤ (2 * t + v ^ 3) / (3 * v) := by
  have h1 : (t ^ (1 / 3 : ℝ)) ^ 3 = t := by
    rw [← rpow_natCast, ← rpow_mul ht]; norm_num
  have h2 : (t ^ (1 / 3 : ℝ)) ^ 2 = t ^ (2 / 3 : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul ht]; norm_num
  have h0 : 0 ≤ t ^ (1 / 3 : ℝ) := by positivity
  rw [← h2, le_div_iff₀ (by positivity)]
  nth_rewrite 2 [← h1]
  generalize t ^ (1 / 3 : ℝ) = x at *
  nlinarith [mul_nonneg (sq_nonneg (x - v)) (by linarith : 0 ≤ 2 * x + v)]

theorem two_thirds_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ^ (2 / 3 : ℝ) ≤ capPoly t := by
  have key : ∀ {a b v : ℝ}, 0 < v → a ≤ t → t ≤ b →
      (0 ≤ t - a → 0 ≤ b - t → 2 * t + v ^ 3 ≤ capPoly t * (3 * v)) →
      t ^ (2 / 3 : ℝ) ≤ capPoly t := fun {a b v} hv ha hb h =>
    (two_thirds_le_line h0 hv).trans
      ((div_le_iff₀ (by positivity)).2 (h (by linarith) (by linarith)))
  rcases le_total t 0.132 with h2 | h2
  · refine key (a := 0) (b := 0.132) (v := 0.482) (by norm_num) h0 h2 fun g1 g2 => ?_
    have e1 := mul_nonneg (mul_nonneg g1 g1) g1
    have e2 := mul_nonneg (mul_nonneg g1 g1) g2
    have e3 := mul_nonneg (mul_nonneg g1 g2) g2
    have e4 := mul_nonneg (mul_nonneg g2 g2) g2
    unfold capPoly
    nlinarith
  rcases le_total t 0.171 with h3 | h3
  · refine key (a := 0.132) (b := 0.171) (v := 0.542) (by norm_num) h2 h3 fun g1 g2 => ?_
    have e1 := mul_nonneg (mul_nonneg g1 g1) g1
    have e2 := mul_nonneg (mul_nonneg g1 g1) g2
    have e3 := mul_nonneg (mul_nonneg g1 g2) g2
    have e4 := mul_nonneg (mul_nonneg g2 g2) g2
    unfold capPoly
    nlinarith
  rcases le_total t 0.204 with h4 | h4
  · refine key (a := 0.171) (b := 0.204) (v := 0.569) (by norm_num) h3 h4 fun g1 g2 => ?_
    have e1 := mul_nonneg (mul_nonneg g1 g1) g1
    have e2 := mul_nonneg (mul_nonneg g1 g1) g2
    have e3 := mul_nonneg (mul_nonneg g1 g2) g2
    have e4 := mul_nonneg (mul_nonneg g2 g2) g2
    unfold capPoly
    nlinarith
  rcases le_total t 0.277 with h5 | h5
  · refine key (a := 0.204) (b := 0.277) (v := 0.609) (by norm_num) h4 h5 fun g1 g2 => ?_
    have e1 := mul_nonneg (mul_nonneg g1 g1) g1
    have e2 := mul_nonneg (mul_nonneg g1 g1) g2
    have e3 := mul_nonneg (mul_nonneg g1 g2) g2
    have e4 := mul_nonneg (mul_nonneg g2 g2) g2
    unfold capPoly
    nlinarith
  rcases le_total t 0.428 with h6 | h6
  · refine key (a := 0.277) (b := 0.428) (v := 0.696) (by norm_num) h5 h6 fun g1 g2 => ?_
    have e1 := mul_nonneg (mul_nonneg g1 g1) g1
    have e2 := mul_nonneg (mul_nonneg g1 g1) g2
    have e3 := mul_nonneg (mul_nonneg g1 g2) g2
    have e4 := mul_nonneg (mul_nonneg g2 g2) g2
    unfold capPoly
    nlinarith
  rcases le_total t 0.604 with h7 | h7
  · refine key (a := 0.428) (b := 0.604) (v := 0.811) (by norm_num) h6 h7 fun g1 g2 => ?_
    have e1 := mul_nonneg (mul_nonneg g1 g1) g1
    have e2 := mul_nonneg (mul_nonneg g1 g1) g2
    have e3 := mul_nonneg (mul_nonneg g1 g2) g2
    have e4 := mul_nonneg (mul_nonneg g2 g2) g2
    unfold capPoly
    nlinarith
  rcases le_total t 0.716 with h8 | h8
  · refine key (a := 0.604) (b := 0.716) (v := 0.88) (by norm_num) h7 h8 fun g1 g2 => ?_
    have e1 := mul_nonneg (mul_nonneg g1 g1) g1
    have e2 := mul_nonneg (mul_nonneg g1 g1) g2
    have e3 := mul_nonneg (mul_nonneg g1 g2) g2
    have e4 := mul_nonneg (mul_nonneg g2 g2) g2
    unfold capPoly
    nlinarith
  refine key (a := 0.716) (b := 1) (v := 0.895) (by norm_num) h8 h1 fun g1 g2 => ?_
  have e1 := mul_nonneg (mul_nonneg g1 g1) g1
  have e2 := mul_nonneg (mul_nonneg g1 g1) g2
  have e3 := mul_nonneg (mul_nonneg g1 g2) g2
  have e4 := mul_nonneg (mul_nonneg g2 g2) g2
  unfold capPoly
  nlinarith

/-- An antiderivative of `capPoly t * arccos t`, for general coefficients. -/
theorem integral_cubic_arccos (p₀ p₁ p₂ p₃ : ℝ) :
    ∫ t in (0 : ℝ)..1, (p₀ + p₁ * t + p₂ * t ^ 2 + p₃ * t ^ 3) * arccos t =
      (p₁ / 4 + 3 * p₃ / 32) * (π / 2) + p₀ + 2 * p₂ / 9 := by
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun t => (p₀ * t + p₁ * t ^ 2 / 2 + p₂ * t ^ 3 / 3 + p₃ * t ^ 4 / 4) * arccos t +
        (p₁ / 4 + 3 * p₃ / 32) * arcsin t -
        √(1 - t ^ 2) * (p₀ + p₁ * t / 4 + p₂ * (t ^ 2 + 2) / 9 + p₃ * (t * (3 + 2 * t ^ 2)) / 32))
      ((p₀ + p₁ * t + p₂ * t ^ 2 + p₃ * t ^ 3) * arccos t) t := fun t ht => by
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hu : 0 < √(1 - t ^ 2) := sqrt_pos.2 hpos
    have hu2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := sq_sqrt hpos.le
    have d1 := hasDerivAt_arccos (x := t) (by linarith [ht.1]) (by linarith [ht.2])
    have d2 := hasDerivAt_arcsin (x := t) (by linarith [ht.1]) (by linarith [ht.2])
    have d3 : HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) (-(2 * t) / (2 * √(1 - t ^ 2))) t := by
      have := ((hasDerivAt_pow 2 t).const_sub 1).sqrt hpos.ne'
      simpa using this
    have q1 : HasDerivAt (fun t : ℝ => p₀ * t + p₁ * t ^ 2 / 2 + p₂ * t ^ 3 / 3 + p₃ * t ^ 4 / 4)
        (p₀ + p₁ * t + p₂ * t ^ 2 + p₃ * t ^ 3) t := by
      refine (((((hasDerivAt_id t).const_mul p₀).add
        (((hasDerivAt_pow 2 t).const_mul p₁).div_const 2)).add
        (((hasDerivAt_pow 3 t).const_mul p₂).div_const 3)).add
        (((hasDerivAt_pow 4 t).const_mul p₃).div_const 4)).congr_deriv ?_
      norm_num
      ring
    have q2 : HasDerivAt (fun t : ℝ => p₀ + p₁ * t / 4 + p₂ * (t ^ 2 + 2) / 9 +
        p₃ * (t * (3 + 2 * t ^ 2)) / 32) (p₁ / 4 + p₂ * (2 * t) / 9 + p₃ * (3 + 6 * t ^ 2) / 32)
        t := by
      refine ((((((hasDerivAt_id t).const_mul p₁).div_const 4).const_add p₀).add
        ((((hasDerivAt_pow 2 t).add_const 2).const_mul p₂).div_const 9)).add
        ((((hasDerivAt_id t).mul (((hasDerivAt_pow 2 t).const_mul 2).const_add 3)).const_mul
          p₃).div_const 32)).congr_deriv ?_
      norm_num
      left
      ring
    refine (((q1.mul d1).add (d2.const_mul _)).sub (d3.mul q2)).congr_deriv ?_
    generalize √(1 - t ^ 2) = u at *
    field_simp
    linear_combination (-6912 * (p₁ / 4 + p₂ * (2 * t) / 9 + p₃ * (3 + 6 * t ^ 2) / 32)) * hu2
  have hcont : ContinuousOn
      (fun t => (p₀ * t + p₁ * t ^ 2 / 2 + p₂ * t ^ 3 / 3 + p₃ * t ^ 4 / 4) * arccos t +
        (p₁ / 4 + 3 * p₃ / 32) * arcsin t -
        √(1 - t ^ 2) * (p₀ + p₁ * t / 4 + p₂ * (t ^ 2 + 2) / 9 + p₃ * (t * (3 + 2 * t ^ 2)) / 32))
      (Icc 0 1) := by
    have := continuous_arccos
    have := continuous_arcsin
    exact Continuous.continuousOn (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hd
    (Continuous.intervalIntegrable (by have := continuous_arccos; fun_prop) _ _)]
  norm_num
  ring

theorem integral_capPoly_le : ∫ t in (0 : ℝ)..1, capPoly t * arccos t ≤ 0.51 := by
  have h := integral_cubic_arccos 0.0778 1.5114 (-1.037) 0.4692
  have e : ∀ t : ℝ, capPoly t * arccos t =
      (0.0778 + 1.5114 * t + -1.037 * t ^ 2 + 0.4692 * t ^ 3) * arccos t := fun t => by
    unfold capPoly; ring
  simp only [e]
  rw [h]
  linarith [pi_lt_d4]

theorem integral_arccos_one : ∫ t in (0 : ℝ)..1, arccos t = 1 := by
  have h := integral_cubic_arccos 1 0 0 0
  norm_num at h
  exact h

theorem capPoly_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ capPoly t :=
  (by positivity : (0 : ℝ) ≤ t ^ (2 / 3 : ℝ)).trans (two_thirds_le h0 h1)

theorem capPoly_le {t : ℝ} (h1 : t ≤ 1) : capPoly t ≤ 1.6 := by
  unfold capPoly
  have h2 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  nlinarith [sq_nonneg t]

theorem capPoly_shift {t e : ℝ} (h0 : 0 ≤ t) (he : 0 ≤ e) (h1 : t + e ≤ 1) :
    capPoly (t + e) ≤ capPoly t + 3 * e := by
  have hq : (t + e) ^ 2 + (t + e) * t + t ^ 2 ≤ 3 := by nlinarith
  have e1 : capPoly (t + e) - capPoly t =
      e * (1.5114 - 1.037 * (2 * t + e) + 0.4692 * ((t + e) ^ 2 + (t + e) * t + t ^ 2)) := by
    unfold capPoly; ring
  have h2 : e * (1.5114 - 1.037 * (2 * t + e) +
      0.4692 * ((t + e) ^ 2 + (t + e) * t + t ^ 2)) ≤ e * 3 :=
    mul_le_mul_of_nonneg_left (by linarith) he
  linarith

/-! ### Slabs -/

/-- The largest level in slab `k`. -/
def slabTop (σ : ℝ) (k : ℤ) : ℝ := max |(k : ℝ) * σ| |((k : ℝ) + 1) * σ|

theorem slabTop_ge {σ : ℝ} (hσ : 0 < σ) (k : ℤ) : σ ≤ slabTop σ k := by
  rcases le_or_gt 0 k with h | h
  · have h1 : (0 : ℝ) ≤ k := by exact_mod_cast h
    refine le_trans ?_ (le_max_right _ _)
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    refine le_trans ?_ (le_max_left _ _)
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith

theorem slabTop_near {σ w : ℝ} (hσ : 0 < σ) :
    |w| ≤ slabTop σ ⌊w / σ⌋ ∧ slabTop σ ⌊w / σ⌋ ≤ |w| + σ := by
  have f1 : (⌊w / σ⌋ : ℝ) * σ ≤ w := by
    have := Int.floor_le (w / σ)
    rwa [le_div_iff₀ hσ] at this
  have f2 : w < ((⌊w / σ⌋ : ℝ) + 1) * σ := by
    have := Int.lt_floor_add_one (w / σ)
    rwa [div_lt_iff₀ hσ] at this
  have f3 : ((⌊w / σ⌋ : ℝ) + 1) * σ = ⌊w / σ⌋ * σ + σ := by ring
  refine ⟨abs_le_max_abs_abs f1 f2.le, max_le ?_ ?_⟩
  · have g1 := neg_abs_le w
    have g2 := le_abs_self w
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have g1 := neg_abs_le w
    have g2 := le_abs_self w
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The longest arc in slab `k`. -/
def slabArc (η σ : ℝ) (k : ℤ) : ℝ := arcEnd η (slabTop σ k - σ)

/-- The density of cuts in slab `k`. -/
def slabRate (d η σ : ℝ) (k : ℤ) : ℝ := 0.63 * (slabTop σ k / tan η) ^ (2 / 3 : ℝ) / d

open Classical in
/-- The number of pieces of slab `k`. -/
def slabNum (d η s σ : ℝ) (k : ℤ) : ℕ :=
  if ∃ w, |w| ≤ η - s ∧ ⌊w / σ⌋ = k then ⌈slabArc η σ k * slabRate d η σ k⌉₊ else 0

/-- The length of the pieces of slab `k`. -/
def slabLen (d η s σ : ℝ) (k : ℤ) : ℝ := slabArc η σ k / slabNum d η s σ k

/-! ### The parameters -/

/-- The parameters of the tiling. Here `d = ε^(1/5)`. -/
structure Fifth (d : ℝ) (N : ℕ) (η : ℝ) : Prop where
  pos : 0 < d
  le : d ≤ 0.1
  N_ge : 1.284 ≤ N * d
  N_le : N * d ≤ 1.284 + d
  mul_η : N * η = π

theorem exists_fifth {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 0.1) : ∃ N η, Fifth d N η := by
  have g1 := Nat.le_ceil (1.284 / d)
  have g2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1.284 / d)).le
  rw [div_le_iff₀ h0] at g1
  have hN : (0 : ℝ) < ⌈1.284 / d⌉₊ := pos_of_mul_pos_left (by linarith) h0.le
  refine ⟨⌈1.284 / d⌉₊, π / ⌈1.284 / d⌉₊, h0, h1, g1, ?_, by field_simp⟩
  refine (mul_le_mul_of_nonneg_right g2 h0.le).trans_eq ?_
  field_simp

namespace Fifth

variable {d : ℝ} {N : ℕ} {η : ℝ}

theorem N_pos (h : Fifth d N η) : (0 : ℝ) < N :=
  pos_of_mul_pos_left (by linarith [h.N_ge]) h.pos.le

theorem η_pos (h : Fifth d N η) : 0 < η :=
  pos_of_mul_pos_right (by rw [h.mul_η]; exact pi_pos) h.N_pos.le

theorem η_le (h : Fifth d N η) : η ≤ 2.4468 * d := by
  have h1 : η * 1.284 ≤ η * (N * d) := mul_le_mul_of_nonneg_left h.N_ge h.η_pos.le
  have h2 : η * (N * d) = π * d := by rw [← h.mul_η]; ring
  have h3 : π * d ≤ 3.1416 * d := mul_le_mul_of_nonneg_right pi_lt_d4.le h.pos.le
  linarith [h.pos]

theorem η_ge (h : Fifth d N η) : 2 * d ≤ η := by
  have h1 : η * (N * d) ≤ η * 1.384 :=
    mul_le_mul_of_nonneg_left (by linarith [h.N_le, h.le]) h.η_pos.le
  have h2 : η * (N * d) = π * d := by rw [← h.mul_η]; ring
  have h3 : 3.1415 * d ≤ π * d := mul_le_mul_of_nonneg_right pi_gt_d4.le h.pos.le
  linarith [h.pos]

theorem pow_le (h : Fifth d N η) (k : ℕ) : d ^ (k + 1) ≤ 0.1 ^ k * d := by
  rw [pow_succ]
  have := h.le
  have := h.pos
  gcongr

theorem tan_le (h : Fifth d N η) : tan η ≤ η * (1 + 0.21 * d) := by
  have hη := h.η_pos
  have h1 := h.η_le
  have h2 := h.le
  have hd := h.pos
  have h3 := tan_sub_le_sharp hη.le (by linarith)
  have h4 : η ^ 2 ≤ (2.4468 * d) ^ 2 := by gcongr
  have h5 := h.pow_le 1
  norm_num at h5
  have h6 : η ^ 2 ≤ 0.59869 * d := by nlinarith
  have h7 : η ^ 2 / 3 * (1 + 0.75 * η ^ 2) ≤ 0.59869 * d / 3 * (1 + 0.75 * 0.059869) := by
    gcongr
    linarith
  have h8 : η * (η ^ 2 / 3 * (1 + 0.75 * η ^ 2)) ≤ η * (0.21 * d) :=
    mul_le_mul_of_nonneg_left (by linarith) hη.le
  linarith

theorem le_tan' (h : Fifth d N η) : η ≤ tan η :=
  le_tan h.η_pos.le (by linarith [h.η_le, h.le, pi_gt_three])

theorem tan_le' (h : Fifth d N η) : tan η ≤ 2.4468 * d * (1 + 0.21 * d) := by
  have := h.pos
  exact h.tan_le.trans (by gcongr; exact h.η_le)

theorem tan_le_num (h : Fifth d N η) : tan η ≤ 2.4982 * d := by
  have h1 := h.tan_le'
  have h2 : d * d ≤ d * 0.1 := mul_le_mul_of_nonneg_left h.le h.pos.le
  linarith [h.pos]

/-- Width of the strips at the sides. -/
def side (d η : ℝ) : ℝ := d ^ 5 * (1 + 1.55 * η)

theorem side_lt (h : Fifth d N η) : side d η < η ∧ d ^ 5 ≤ side d η := by
  have p5 := h.pow_le 4
  norm_num at p5
  have h1 := h.η_le
  have h2 := h.η_ge
  have h3 := h.le
  have h4 := h.pos
  have h5 : 0 < d ^ 5 := by positivity
  have h6 := h.η_pos
  have h7 : d ^ 5 * η ≤ d ^ 5 * 1 := mul_le_mul_of_nonneg_left (by linarith) h5.le
  have h8 : 0 ≤ d ^ 5 * η := by positivity
  unfold side
  constructor <;> linarith

theorem side_large (h : Fifth d N η) : d ^ 5 * (1 + sin η) < side d η * cos η ^ 3 := by
  have hη := h.η_pos
  have hd := h.pos
  have h1 := h.η_le
  have h2 := h.le
  have hs : sin η ≤ η := sin_le hη.le
  have hc : 1 - η ^ 2 / 2 ≤ cos η := one_sub_sq_div_two_le_cos
  have hη2 : η ≤ 0.2447 := by linarith
  have q : η ^ 2 ≤ 0.2447 * η := by nlinarith
  have hc3 : 1 - 1.5 * η ^ 2 ≤ cos η ^ 3 := by
    have g1 : (1 - η ^ 2 / 2) ^ 3 ≤ cos η ^ 3 := pow_le_pow_left₀ (by nlinarith) hc 3
    have g2 : 0 ≤ (η ^ 2) ^ 2 * (0.75 - η ^ 2 / 8) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  have hm : 1 + sin η < (1 + 1.55 * η) * cos η ^ 3 := by
    have g1 : (1 + 1.55 * η) * (1 - 1.5 * η ^ 2) ≤ (1 + 1.55 * η) * cos η ^ 3 := by gcongr
    have g2 : η * η ^ 2 ≤ 0.2447 * (0.2447 * η) := by
      calc _ ≤ 0.2447 * η ^ 2 := by gcongr
        _ ≤ _ := by gcongr
    linarith
  calc _ < d ^ 5 * ((1 + 1.55 * η) * cos η ^ 3) := by gcongr
    _ = _ := by unfold side; ring

/-- Facts about one slab. -/
theorem slab (h : Fifth d N η) {w : ℝ} (hw : |w| ≤ η - side d η) :
    let k := ⌊w / d ^ 10⌋
    arcEnd η (|w| + side d η) ≤ slabArc η (d ^ 10) k ∧ 0 < slabArc η (d ^ 10) k ∧
      slabArc η (d ^ 10) k ≤ π / 2 ∧ 0 < slabRate d η (d ^ 10) k ∧
      slabRate d η (d ^ 10) k ≤ 0.63 / d ∧ slabTop (d ^ 10) k ≤ tan η := by
  intro k
  have hπ := pi_gt_three
  have hd := h.pos
  have hσ : 0 < d ^ 10 := by positivity
  have p5 := h.pow_le 4
  norm_num at p5
  have hσ5 : d ^ 10 ≤ d ^ 5 := pow_le_pow_of_le_one hd.le (by linarith [h.le]) (by norm_num)
  obtain ⟨s1, s2⟩ := h.side_lt
  obtain ⟨t1, t2⟩ := slabTop_near (w := w) hσ
  have t3 := slabTop_ge hσ k
  change |w| ≤ slabTop (d ^ 10) k at t1
  change slabTop (d ^ 10) k ≤ |w| + d ^ 10 at t2
  have hη := h.η_pos
  have hη1 : η ≤ 0.25 := by linarith [h.η_le, h.le]
  have hH : 0 < tan η := hη.trans_le h.le_tan'
  have t4 : slabTop (d ^ 10) k ≤ tan η := by linarith [h.le_tan']
  have mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ η → tan x ≤ tan y := fun {x y} g1 g2 g3 =>
    strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ g2
  refine ⟨?_, ?_, ?_, ?_, ?_, t4⟩
  · exact arccos_le_arccos (div_le_div_of_nonneg_right
      (mono (by linarith) (by linarith) (by linarith)) hH.le)
  · refine arccos_pos.2 ((div_lt_one hH).2 ?_)
    exact strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  · refine arccos_le_pi_div_two.2 (div_nonneg ?_ hH.le)
    exact tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  · have : 0 < slabTop (d ^ 10) k / tan η := div_pos (by linarith) hH
    unfold slabRate
    positivity
  · have g0 : 0 ≤ slabTop (d ^ 10) k / tan η := div_nonneg (by linarith) hH.le
    have g1 := rpow_le_one (z := (2 / 3 : ℝ)) g0 ((div_le_one hH).2 t4) (by norm_num)
    unfold slabRate
    gcongr
    linarith

theorem slabNum_eq (d η s σ : ℝ) {w : ℝ} (hw : |w| ≤ η - s) :
    slabNum d η s σ ⌊w / σ⌋ = ⌈slabArc η σ ⌊w / σ⌋ * slabRate d η σ ⌊w / σ⌋⌉₊ :=
  ite_eq_left ⟨w, hw, rfl⟩

theorem cuts (h : Fifth d N η) {w : ℝ} (hw : |w| ≤ η - side d η) :
    Cuts (d ^ 5) (1.3 * d ^ 4) η (side d η) (slabNum d η (side d η) (d ^ 10) ⌊w / d ^ 10⌋)
      (slabLen d η (side d η) (d ^ 10) ⌊w / d ^ 10⌋) w := by
  have hπ := pi_gt_three
  have hd := h.pos
  have hd1 := h.le
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h.slab hw
  have hJ := slabNum_eq d η (side d η) (d ^ 10) hw
  unfold slabLen
  set k := ⌊w / d ^ 10⌋
  set Θ := slabArc η (d ^ 10) k
  set lam := slabRate d η (d ^ 10) k
  set J := slabNum d η (side d η) (d ^ 10) k
  have hX : 0 < Θ * lam := by positivity
  have hJ0 : 0 < J := by rw [hJ]; exact Nat.ceil_pos.2 hX
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ0
  have hJl : (J : ℝ) * (Θ / J) = Θ := by field_simp
  refine ⟨hJ0, by positivity, by rw [hJl]; exact a3, by rw [hJl]; exact a1, fun h2 => ?_⟩
  have g1 : 1 < Θ * lam := by
    by_contra g
    have : J ≤ 1 := by rw [hJ]; exact Nat.ceil_le.2 (by push_cast; linarith)
    omega
  have g2 : (J : ℝ) < Θ * lam + 1 := by rw [hJ]; exact Nat.ceil_lt_add_one hX.le
  have g3 : 0.79 * d ≤ Θ / J := by
    rw [le_div_iff₀ hJ']
    have g4 : lam * d ≤ 0.63 := (le_div_iff₀ hd).1 a5
    calc 0.79 * d * J ≤ 0.79 * d * (2 * (Θ * lam)) := by gcongr; linarith
      _ = 1.58 * Θ * (lam * d) := by ring
      _ ≤ 1.58 * Θ * 0.63 := by gcongr
      _ ≤ _ := by linarith
  have g5 : Θ / J ≤ π / 2 := by
    refine (div_le_self a2.le ?_).trans a3
    exact_mod_cast hJ0
  have g6 : sin (0.79 * d) ≤ sin (Θ / J) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) g5 g3
  have g7 := sin_gt_sub_cube (x := 0.79 * d) (by positivity)
  have p3 := h.pow_le 2
  have p5 := h.pow_le 4
  norm_num at p3 p5
  have g8 : 0.78 * d ≤ sin (Θ / J) := by nlinarith
  constructor
  · have := mul_le_mul_of_nonneg_left g8 (by positivity : 0 ≤ 1.3 * d ^ 4)
    have : 0 < d ^ 5 := by positivity
    linarith
  · linarith

theorem level (h : Fifth d N η) : Level N (d ^ 5) (d ^ 5 * (1 + 11.51 * d)) (1.3 * d ^ 4) η
    (side d η) (d ^ 10) (slabNum d η (side d η) (d ^ 10)) (slabLen d η (side d η) (d ^ 10)) := by
  have hd := h.pos
  have hd1 := h.le
  have p4 := h.pow_le 3
  have p5 := h.pow_le 4
  norm_num at p4 p5
  obtain ⟨s1, s2⟩ := h.side_lt
  have ht := h.tan_le'
  have ht2 := h.tan_le_num
  refine ⟨by positivity, by positivity, ?_, h.η_pos, by linarith [h.η_le], by linarith, s2, s1,
    h.side_large, h.mul_η, ?_, by positivity, fun w hw => h.cuts hw⟩
  · have : d ^ 5 * d ^ 5 ≤ 0.01 * d ^ 5 := by gcongr; linarith
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : d * d ≤ d * 0.1 := mul_le_mul_of_nonneg_left hd1 hd.le
    linarith

/-! ### The loss on a level -/

/-- The main coefficient of the loss. -/
def coef (d η : ℝ) : ℝ := 1.26 * (d ^ 4 * (1 + 11.51 * d)) + tan η ^ 2 * d ^ 2 / 9.5256

theorem coef_le (h : Fifth d N η) : 0 ≤ coef d η ∧ coef d η ≤ d ^ 4 * (1.8886 + 14.78 * d) := by
  have hd := h.pos
  have hd1 := h.le
  have hH : 0 < tan η := h.η_pos.trans_le h.le_tan'
  refine ⟨by unfold coef; positivity, ?_⟩
  have h1 : tan η ^ 2 ≤ (2.4468 * d * (1 + 0.21 * d)) ^ 2 :=
    pow_le_pow_left₀ hH.le h.tan_le' 2
  have h2 : (1 + 0.21 * d) ^ 2 ≤ 1 + 0.4245 * d := by nlinarith
  have h3 : tan η ^ 2 ≤ d ^ 2 * (5.98684 * (1 + 0.4245 * d)) := by
    calc _ ≤ _ := h1
      _ = d ^ 2 * (2.4468 ^ 2 * (1 + 0.21 * d) ^ 2) := by ring
      _ ≤ _ := by gcongr; norm_num
  have h4 : tan η ^ 2 * d ^ 2 ≤ d ^ 4 * (5.98684 * (1 + 0.4245 * d)) := by
    calc _ ≤ d ^ 2 * (5.98684 * (1 + 0.4245 * d)) * d ^ 2 := by gcongr
      _ = _ := by ring
  have h5 : 0 < d ^ 4 := by positivity
  have h6 : 0 < d ^ 4 * d := by positivity
  have h7 : tan η ^ 2 * d ^ 2 / 9.5256 ≤ d ^ 4 * (0.62851 + 0.26681 * d) := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  unfold coef
  linarith

/-- The loss in terms of the data of the slab. -/
theorem slab_loss (h : Fifth d N η) {w : ℝ} (hw : |w| ≤ η - side d η) :
    let k := ⌊w / d ^ 10⌋
    let J := slabNum d η (side d η) (d ^ 10) k
    let l := slabLen d η (side d η) (d ^ 10) k
    2 * ((J : ℝ) - 1) * (d ^ 5 * (1 + 11.51 * d)) + J * (w ^ 2 * (tan (l / 2) - l / 2)) +
      4 * J * d ^ 10 ≤ slabArc η (d ^ 10) k *
        (coef d η * (slabTop (d ^ 10) k / tan η) ^ (2 / 3 : ℝ) + 0.4902 * d ^ 5) +
          4.4 * d ^ 9 := by
  intro k J l
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  have hd := h.pos
  have hd1 := h.le
  obtain ⟨-, a2, a3, a4, a5, -⟩ := h.slab hw
  have hcu := h.cuts hw
  have hJ := slabNum_eq d η (side d η) (d ^ 10) hw
  have hH : 0 < tan η := h.η_pos.trans_le h.le_tan'
  have hwt : |w| ≤ slabTop (d ^ 10) k := (slabTop_near (by positivity)).1
  have hy : 0 < slabTop (d ^ 10) k / tan η :=
    div_pos ((by positivity : 0 < d ^ 10).trans_le (slabTop_ge (by positivity) k)) hH
  have hr3 : ((slabTop (d ^ 10) k / tan η) ^ (2 / 3 : ℝ)) ^ 3 =
      (slabTop (d ^ 10) k / tan η) ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul hy.le, ← rpow_natCast]
    norm_num
  have hr : 0 < (slabTop (d ^ 10) k / tan η) ^ (2 / 3 : ℝ) := by positivity
  have hlam : slabRate d η (d ^ 10) k = 0.63 * (slabTop (d ^ 10) k / tan η) ^ (2 / 3 : ℝ) / d :=
    rfl
  have hJ1 : (J : ℝ) < slabArc η (d ^ 10) k * slabRate d η (d ^ 10) k + 1 := by
    change ((slabNum d η (side d η) (d ^ 10) ⌊w / d ^ 10⌋ : ℕ) : ℝ) < _
    rw [hJ]
    exact Nat.ceil_lt_add_one (by positivity)
  have hJ2 : slabArc η (d ^ 10) k * slabRate d η (d ^ 10) k ≤ J := by
    change _ ≤ ((slabNum d η (side d η) (d ^ 10) ⌊w / d ^ 10⌋ : ℕ) : ℝ)
    rw [hJ]
    exact Nat.le_ceil _
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hcu.J_pos
  have hl0 : 0 < l := hcu.l_pos
  have hJl : (J : ℝ) * l = slabArc η (d ^ 10) k := by
    change (J : ℝ) * (slabArc η (d ^ 10) k / J) = _
    field_simp
  have hJge : (1 : ℝ) ≤ J := by exact_mod_cast hcu.J_pos
  have htop : slabTop (d ^ 10) k = tan η * (slabTop (d ^ 10) k / tan η) := by field_simp
  set T := slabTop (d ^ 10) k
  set y := T / tan η
  set r := y ^ (2 / 3 : ℝ)
  set lam := slabRate d η (d ^ 10) k
  set Θ := slabArc η (d ^ 10) k
  have hl2 : l ≤ π / 2 := by nlinarith
  have hll : l * lam ≤ 1 := by
    have : J * (l * lam) ≤ J * 1 := by rw [← mul_assoc, hJl, mul_one]; exact hJ2
    exact le_of_mul_le_mul_left this hJ0
  have hlr : l * (0.63 * r) ≤ d := by
    rw [hlam] at hll
    have : l * (0.63 * r / d) = l * (0.63 * r) / d := by ring
    rw [this, div_le_one hd] at hll
    exact hll
  have hlr0 : 0 ≤ l * (0.63 * r) := by positivity
  -- the chord
  have c1 : tan (l / 2) - l / 2 ≤ l ^ 3 / 24 * (1 + 0.3 * l ^ 2) := by
    have := tan_sub_le_wide (a := l / 2) (by linarith) (by linarith)
    calc _ ≤ _ := this
      _ = _ := by ring
  have c0 : 0 ≤ tan (l / 2) - l / 2 := by
    have := le_tan (x := l / 2) (by linarith) (by linarith [pi_gt_three])
    linarith
  have c2 : w ^ 2 ≤ tan η ^ 2 * r ^ 3 := by
    rw [hr3, ← mul_pow, ← htop, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hwt 2
  have c3 : r ^ 2 * l ^ 2 ≤ d ^ 2 / 0.3969 := by
    have := pow_le_pow_left₀ hlr0 hlr 2
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have c4 : r * l ^ 2 ≤ d * 2.4934 := by
    have : r * l * l ≤ r * l * 1.5708 := by gcongr; linarith
    linarith
  have c5 : w ^ 2 * (tan (l / 2) - l / 2) ≤
      l * (tan η ^ 2 * d ^ 2 / 9.5256 * r + 0.4902 * d ^ 5) := by
    have g1 : tan η ^ 2 ≤ (2.4982 * d) ^ 2 := pow_le_pow_left₀ hH.le h.tan_le_num 2
    calc _ ≤ tan η ^ 2 * r ^ 3 * (l ^ 3 / 24 * (1 + 0.3 * l ^ 2)) :=
          mul_le_mul c2 c1 c0 (by positivity)
      _ = l * (tan η ^ 2 / 24 * (r ^ 2 * l ^ 2) * r +
          0.0125 * tan η ^ 2 * (r ^ 2 * l ^ 2) * (r * l ^ 2)) := by ring
      _ ≤ l * (tan η ^ 2 / 24 * (d ^ 2 / 0.3969) * r +
          0.0125 * (2.4982 * d) ^ 2 * (d ^ 2 / 0.3969) * (d * 2.4934)) := by gcongr
      _ = l * (tan η ^ 2 * d ^ 2 / 9.5256 * r +
          0.0125 * 2.4982 ^ 2 * 2.4934 / 0.3969 * d ^ 5) := by ring
      _ ≤ _ := by gcongr; norm_num
  have c6 := mul_le_mul_of_nonneg_left c5 hJ0.le
  rw [← mul_assoc (J : ℝ) l, hJl] at c6
  -- the cuts
  have k1 : 2 * ((J : ℝ) - 1) * (d ^ 5 * (1 + 11.51 * d)) ≤
      Θ * (1.26 * (d ^ 4 * (1 + 11.51 * d)) * r) := by
    calc _ ≤ 2 * (Θ * lam) * (d ^ 5 * (1 + 11.51 * d)) := by gcongr; linarith
      _ = _ := by rw [hlam]; field_simp; ring
  have k2 : 4 * J * d ^ 10 ≤ 4.4 * d ^ 9 := by
    have g1 : Θ * lam ≤ 1.5708 * (0.63 / d) := mul_le_mul (by linarith) a5 a4.le (by norm_num)
    have g2 : 1.5708 * (0.63 / d) * d = 0.989604 := by field_simp; norm_num
    have g3 : J * d ≤ 1.1 := by
      calc _ ≤ (1.5708 * (0.63 / d) + 1) * d := by gcongr; linarith
        _ = 0.989604 + d := by rw [add_mul, g2, one_mul]
        _ ≤ _ := by linarith
    calc _ = 4 * (J * d) * d ^ 9 := by ring
      _ ≤ 4 * 1.1 * d ^ 9 := by gcongr
      _ = _ := by ring
  unfold coef
  linarith

/-- The bound for the loss on level `w` that we integrate. -/
def lossBound (d η w : ℝ) : ℝ :=
  coef d η * (capPoly (|w| / tan η) * arccos (|w| / tan η)) +
    0.4902 * d ^ 5 * arccos (|w| / tan η) + 0.05 * d ^ 5

theorem loss_le (h : Fifth d N η) {w : ℝ} (hw : |w| ≤ η - side d η) :
    let k := ⌊w / d ^ 10⌋
    let J := slabNum d η (side d η) (d ^ 10) k
    let l := slabLen d η (side d η) (d ^ 10) k
    2 * ((J : ℝ) - 1) * (d ^ 5 * (1 + 11.51 * d)) + J * (w ^ 2 * (tan (l / 2) - l / 2)) +
      4 * J * d ^ 10 ≤ lossBound d η w := by
  intro k J l
  refine (h.slab_loss hw).trans ?_
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  have hd := h.pos
  have hd1 := h.le
  have hσ : 0 < d ^ 10 := by positivity
  obtain ⟨-, a2, a3, -, -, a6⟩ := h.slab hw
  obtain ⟨t1, t2⟩ := slabTop_near (w := w) hσ
  have t3 := slabTop_ge hσ ⌊w / d ^ 10⌋
  obtain ⟨A0, A1⟩ := h.coef_le
  have hH : 0 < tan η := h.η_pos.trans_le h.le_tan'
  have hH2 : 2 * d ≤ tan η := h.η_ge.trans h.le_tan'
  set T := slabTop (d ^ 10) ⌊w / d ^ 10⌋ with hT
  set z := |w| / tan η with hz
  obtain ⟨e, he⟩ : ∃ e, e = d ^ 10 / tan η := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he1 : e ≤ d ^ 9 := by
    rw [he, div_le_iff₀ hH]
    have := mul_le_mul_of_nonneg_left hH2 (by positivity : 0 ≤ d ^ 9)
    have : 0 < d ^ 10 := hσ
    linarith
  have hz0 : 0 ≤ z := by positivity
  have hy1 : T / tan η ≤ 1 := (div_le_one hH).2 a6
  have hy0 : 0 ≤ T / tan η := div_nonneg (hσ.le.trans t3) hH.le
  have hzy : z ≤ T / tan η := div_le_div_of_nonneg_right t1 hH.le
  have hyz : T / tan η ≤ z + e := by
    rw [hz, he, ← add_div]
    exact div_le_div_of_nonneg_right t2 hH.le
  -- the polynomial
  have hr : (T / tan η) ^ (2 / 3 : ℝ) ≤ capPoly z + 3 * d ^ 9 := by
    refine (two_thirds_le hy0 hy1).trans ?_
    have := capPoly_shift hz0 (sub_nonneg.2 hzy) (by linarith)
    rw [add_sub_cancel] at this
    linarith
  -- the arc
  have hΘ : slabArc η (d ^ 10) ⌊w / d ^ 10⌋ ≤ arccos z + π * d ^ 4 := by
    have g1 : T - d ^ 10 ≤ tan (T - d ^ 10) :=
      le_tan (by linarith) (by linarith [h.tan_le_num, pi_gt_three])
    have g2 : slabArc η (d ^ 10) ⌊w / d ^ 10⌋ ≤ arccos (z - e) := by
      refine arccos_le_arccos ?_
      rw [hz, he, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hH.le
    have p9 := h.pow_le 8
    norm_num at p9
    refine g2.trans (arccos_shift (by linarith) (by linarith) (by linarith) ?_ (by positivity))
    have : d ^ 9 ≤ d ^ 8 := pow_le_pow_of_le_one hd.le (by linarith) (by norm_num)
    have : 0 ≤ d ^ 8 := by positivity
    calc _ = e := by ring
      _ ≤ 2 * d ^ 8 := by linarith
      _ = _ := by ring
  have hacc : 0 ≤ arccos z := arccos_nonneg _
  have hacc1 : arccos z ≤ 1.5708 := by
    have := arccos_le_pi_div_two.2 hz0
    linarith
  have hP := capPoly_nonneg hz0 (hzy.trans hy1)
  have hP1 := capPoly_le (hzy.trans hy1)
  have hA2 : coef d η ≤ 3.4 * d ^ 4 := by
    refine A1.trans ?_
    have : d ^ 4 * d ≤ d ^ 4 * 0.1 := by gcongr
    linarith
  have hrn : 0 ≤ (T / tan η) ^ (2 / 3 : ℝ) := by positivity
  have p4 := h.pow_le 3
  have p8 : d ^ 9 ≤ d ^ 5 / 10000 := by
    have : d ^ 4 ≤ 0.1 ^ 4 := by gcongr
    calc d ^ 9 = d ^ 5 * d ^ 4 := by ring
      _ ≤ d ^ 5 * 0.1 ^ 4 := by gcongr
      _ = _ := by ring
  have p88 : d ^ 8 ≤ d ^ 5 / 1000 := by
    have : d ^ 3 ≤ 0.1 ^ 3 := by gcongr
    calc d ^ 8 = d ^ 5 * d ^ 3 := by ring
      _ ≤ d ^ 5 * 0.1 ^ 3 := by gcongr
      _ = _ := by ring
  have d5 : 0 < d ^ 5 := by positivity
  have d9 : d ^ 9 ≤ 0.001 := by
    have : d ^ 9 ≤ 0.1 ^ 9 := by gcongr
    norm_num at this ⊢
    linarith
  have j1 : coef d η * (T / tan η) ^ (2 / 3 : ℝ) + 0.4902 * d ^ 5 ≤
      coef d η * capPoly z + 0.4902 * d ^ 5 + 0.0011 * d ^ 5 := by
    have g1 := mul_le_mul_of_nonneg_left hr A0
    have g2 : coef d η * (3 * d ^ 9) ≤ 0.34 * (3 * d ^ 9) := by
      gcongr
      have : d ^ 4 ≤ 0.1 ^ 4 := by gcongr
      norm_num at this
      linarith
    linarith
  have j2 : coef d η * capPoly z + 0.4902 * d ^ 5 + 0.0011 * d ^ 5 ≤ 5.6 * d ^ 4 := by
    have g1 : coef d η * capPoly z ≤ 3.4 * d ^ 4 * 1.6 := mul_le_mul hA2 hP1 hP (by positivity)
    have g2 : d ^ 5 ≤ d ^ 4 * 0.1 := by
      calc d ^ 5 = d ^ 4 * d := by ring
        _ ≤ _ := by gcongr
    linarith
  have j0 : 0 ≤ coef d η * capPoly z + 0.4902 * d ^ 5 + 0.0011 * d ^ 5 := by positivity
  calc _ ≤ (arccos z + π * d ^ 4) *
        (coef d η * capPoly z + 0.4902 * d ^ 5 + 0.0011 * d ^ 5) + 4.4 * d ^ 9 := by
        have := mul_le_mul hΘ j1 (by positivity) (by positivity)
        linarith
    _ = coef d η * (capPoly z * arccos z) + 0.4902 * d ^ 5 * arccos z +
        (0.0011 * d ^ 5 * arccos z + π * d ^ 4 *
          (coef d η * capPoly z + 0.4902 * d ^ 5 + 0.0011 * d ^ 5) + 4.4 * d ^ 9) := by ring
    _ ≤ coef d η * (capPoly z * arccos z) + 0.4902 * d ^ 5 * arccos z +
        (0.0011 * d ^ 5 * 1.5708 + 3.1416 * d ^ 4 * (5.6 * d ^ 4) + 4.4 * d ^ 9) := by
        gcongr
    _ ≤ _ := by
        unfold lossBound
        have : 3.1416 * d ^ 4 * (5.6 * d ^ 4) = 17.59296 * d ^ 8 := by ring
        rw [this]
        linarith

theorem continuous_capPoly : Continuous capPoly := by unfold capPoly; fun_prop

theorem integral_lossBound (h : Fifth d N η) :
    IntegrableOn (lossBound d η) (Icc (-(η - side d η)) (η - side d η)) ∧
    ∫ w in Icc (-(η - side d η)) (η - side d η), lossBound d η w ≤
      2 * tan η * (0.51 * coef d η + 0.5402 * d ^ 5) := by
  have hd := h.pos
  have hH : 0 < tan η := h.η_pos.trans_le h.le_tan'
  obtain ⟨A0, -⟩ := h.coef_le
  obtain ⟨s1, s2⟩ := h.side_lt
  have hs0 : 0 ≤ side d η := (by positivity : 0 ≤ d ^ 5).trans s2
  have hP := continuous_capPoly
  have hacc := continuous_arccos
  have hcont : Continuous (lossBound d η) := by unfold lossBound; fun_prop
  refine ⟨hcont.continuousOn.integrableOn_Icc, ?_⟩
  set c := η - side d η with hc
  have hc0 : 0 ≤ c := by linarith
  have hcH : c ≤ tan η := by linarith [h.le_tan']
  have hsym : ∫ w in (-c)..0, lossBound d η w = ∫ w in (0 : ℝ)..c, lossBound d η w := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := c) (lossBound d η)
    rw [neg_zero] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun w _ => by simp only [lossBound, abs_neg]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _), hsym]
  have hmono : ∫ w in (0 : ℝ)..c, lossBound d η w ≤ ∫ w in (0 : ℝ)..tan η, lossBound d η w := by
    refine intervalIntegral.integral_mono_interval le_rfl hc0 hcH ?_
      (hcont.intervalIntegrable _ _)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun w hw => ?_)
    have g1 : |w| / tan η ≤ 1 := by
      rw [abs_of_pos hw.1]; exact (div_le_one hH).2 hw.2
    have g2 := capPoly_nonneg (by positivity : 0 ≤ |w| / tan η) g1
    have g3 := arccos_nonneg (|w| / tan η)
    change 0 ≤ lossBound d η w
    unfold lossBound
    positivity
  have hval : ∫ w in (0 : ℝ)..tan η, lossBound d η w =
      tan η * (coef d η * (∫ t in (0 : ℝ)..1, capPoly t * arccos t) + 0.4902 * d ^ 5 +
        0.05 * d ^ 5) := by
    set g : ℝ → ℝ := fun t => coef d η * (capPoly t * arccos t) + 0.4902 * d ^ 5 * arccos t +
      0.05 * d ^ 5 with hg
    have e1 : ∫ w in (0 : ℝ)..tan η, lossBound d η w = ∫ w in (0 : ℝ)..tan η, g (w / tan η) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [uIcc_of_le hH.le] at hw
      simp only [lossBound, hg, abs_of_nonneg hw.1]
    rw [e1, intervalIntegral.integral_comp_div g hH.ne', zero_div, div_self hH.ne', smul_eq_mul]
    congr 1
    rw [hg, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_arccos_one, intervalIntegral.integral_const]
    simp
  rw [hval] at hmono
  have h1 := mul_le_mul_of_nonneg_left integral_capPoly_le A0
  have h2 : tan η * (coef d η * (∫ t in (0 : ℝ)..1, capPoly t * arccos t) + 0.4902 * d ^ 5 +
      0.05 * d ^ 5) ≤ tan η * (0.51 * coef d η + 0.5402 * d ^ 5) :=
    mul_le_mul_of_nonneg_left (by linarith) hH.le
  linarith

/-- The total loss. -/
theorem total_loss (h : Fifth d N η) :
    N * (π * side d η + 2 * tan η * (0.51 * coef d η + 0.5402 * d ^ 5)) ≤
      d ^ 4 * (10.1 + 72 * d) := by
  have hd := h.pos
  have hd1 := h.le
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  obtain ⟨A0, A1⟩ := h.coef_le
  have d4 : 0 < d ^ 4 := by positivity
  have k1 : N * (π * side d η) ≤ d ^ 4 * (4.0339 + 18.44 * d) := by
    have e : N * (π * side d η) = d ^ 4 * (π * (N * d) + 1.55 * (π * π) * d) := by
      unfold side
      linear_combination (1.55 * π * d ^ 5) * h.mul_η
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ d4.le
    have h1 : π * (N * d) ≤ 3.1416 * (1.284 + d) :=
      mul_le_mul hπ.le h.N_le (mul_nonneg h.N_pos.le hd.le) (by norm_num)
    have h2 : π * π * d ≤ 3.1416 * 3.1416 * d := by gcongr
    linarith
  have k2 : N * tan η ≤ 3.1416 * (1 + 0.21 * d) := by
    have := mul_le_mul_of_nonneg_left h.tan_le h.N_pos.le
    have e : N * (η * (1 + 0.21 * d)) = π * (1 + 0.21 * d) := by rw [← h.mul_η]; ring
    rw [e] at this
    exact this.trans (by gcongr)
  have k3 : 0.51 * coef d η + 0.5402 * d ^ 5 ≤ d ^ 4 * (0.9632 + 8.079 * d) := by
    have : d ^ 5 = d ^ 4 * d := by ring
    rw [this]
    have := mul_pos d4 hd
    linarith
  have k4 : N * tan η * (0.51 * coef d η + 0.5402 * d ^ 5) ≤
      3.1416 * (1 + 0.21 * d) * (d ^ 4 * (0.9632 + 8.079 * d)) :=
    mul_le_mul k2 k3 (by positivity) (by positivity)
  have k5 : (1 + 0.21 * d) * (0.9632 + 8.079 * d) ≤ 0.9632 + 8.452 * d := by nlinarith
  calc _ = N * (π * side d η) + 2 * (N * tan η * (0.51 * coef d η + 0.5402 * d ^ 5)) := by ring
    _ ≤ d ^ 4 * (4.0339 + 18.44 * d) +
        2 * (3.1416 * (1 + 0.21 * d) * (d ^ 4 * (0.9632 + 8.079 * d))) := by linarith
    _ = d ^ 4 * (4.0339 + 18.44 * d + 6.2832 * ((1 + 0.21 * d) * (0.9632 + 8.079 * d))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) d4.le

end Fifth

/-! ### The bound -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The bound in terms of `d = ε^(1/5)`. -/
theorem area_ge_level_fifth {F : IsometricFilling M} {d : ℝ} (hF : ProfileClose F (d ^ 5))
    (h0 : 0 < d) (h1 : d ≤ 0.1) {c : ℝ≥0∞} (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (2 * π - 10.1 * d ^ 4 - 72 * d ^ 5) ≤ c * μH[2] (univ : Set M) := by
  obtain ⟨N, η, h⟩ := exists_fifth h0 h1
  obtain ⟨i1, i2⟩ := h.integral_lossBound
  refine (ENNReal.ofReal_le_ofReal ?_).trans (area_ge_of_level hF h.level (fun k => ?_) hc i1
    fun w hw => h.loss_le hw)
  · have t := h.total_loss
    have m := mul_le_mul_of_nonneg_left i2 h.N_pos.le
    have e : N * (2 * η) = 2 * π := by rw [← h.mul_η]; ring
    have e5 : d ^ 5 = d ^ 4 * d := by ring
    rw [e5] at *
    linarith
  · by_cases hk : ∃ w, |w| ≤ η - Fifth.side d η ∧ ⌊w / d ^ 10⌋ = k
    · exact Or.inl hk
    · exact Or.inr (ite_eq_right hk)

theorem rpow_fifth {ε : ℝ} (hε : 0 ≤ ε) :
    (ε ^ (1 / 5 : ℝ)) ^ 5 = ε ∧ (ε ^ (1 / 5 : ℝ)) ^ 4 = ε ^ (4 / 5 : ℝ) := by
  constructor <;> rw [← rpow_natCast, ← rpow_mul hε] <;> norm_num

/-- The two-term bound with leading constant `10.1`. -/
theorem area_ge_level {F : IsometricFilling M} {ε : ℝ} (hF : ProfileClose F ε) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100000) {c : ℝ≥0∞} (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (2 * π - 10.1 * ε ^ (4 / 5 : ℝ) - 72 * ε) ≤ c * μH[2] (univ : Set M) := by
  rcases hε.eq_or_lt with h0 | h0
  · subst h0
    have := area_ge_four_fifths hF le_rfl hc
    rw [zero_rpow (by norm_num)] at this ⊢
    simpa using this
  obtain ⟨e1, e2⟩ := rpow_fifth hε
  have := area_ge_level_fifth (F := F) (d := ε ^ (1 / 5 : ℝ)) (by rwa [e1]) (by positivity)
    (by
      refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
      rw [e1]
      norm_num
      linarith) hc
  rwa [e1, e2] at this

/-- For `ε ≥ 10⁻⁵` the bound with constant `31` is better than the two-term bound with `209`. -/
theorem level_terms_ge {ε : ℝ} (hε1 : 1 / 100000 ≤ ε) :
    31 * ε ^ (4 / 5 : ℝ) ≤ 10.1 * ε ^ (4 / 5 : ℝ) + 209 * ε := by
  have hε : 0 ≤ ε := by linarith
  obtain ⟨e1, e2⟩ := rpow_fifth hε
  have h0 : 0 ≤ ε ^ (1 / 5 : ℝ) := by positivity
  have hr : 0.1 ≤ ε ^ (1 / 5 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) h0 ?_
    rw [e1]
    refine le_trans ?_ hε1
    norm_num
  rw [← e2]
  nth_rewrite 3 [← e1]
  generalize ε ^ (1 / 5 : ℝ) = r at *
  have : r ^ 4 * 0.1 ≤ r ^ 4 * r := by gcongr
  calc _ ≤ 10.1 * r ^ 4 + 209 * (r ^ 4 * r) := by linarith
    _ = _ := by ring

/-! ### Main theorems -/

/-- **Stability with constant `10.1`, compact metric fillings.** For `ε ≤ 10⁻⁵`, the Hausdorff
area of an `ε`-close filling is at least `2π - 10.1 ε^(4/5) - 72 ε`. -/
theorem metric_stability_level (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100000) (h : ProfileClose F ε) :
    ENNReal.ofReal (2 * π - 10.1 * ε ^ (4 / 5 : ℝ) - 72 * ε) ≤ μH[2] (univ : Set M) := by
  have := area_ge_level h hε hε1 (c := 1) fun t₁ t₂ A _ =>
    volume_pair_image_le_metric (lipschitz_anc F t₁) (lipschitz_anc F t₂) A
  rwa [one_mul] at this

/-- **Two terms, for every `ε`.** -/
theorem metric_stability_level_all (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ProfileClose F ε) :
    ENNReal.ofReal (2 * π - 10.1 * ε ^ (4 / 5 : ℝ) - 209 * ε) ≤ μH[2] (univ : Set M) := by
  rcases le_total ε (1 / 100000) with h1 | h1
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (metric_stability_level F hε h1 h)
  · exact (ENNReal.ofReal_le_ofReal (by linarith [level_terms_ge h1])).trans
      (metric_stability_four_fifths F hε h)

open Bundle Manifold in
/-- **Stability with constant `10.1`, Riemannian fillings of any genus.** For `ε ≤ 10⁻⁵`, the area
of an `ε`-close filling is at least `2π - 10.1 ε^(4/5) - 72 ε`. In Mathlib's normalization `μH[2]`
is `4/π` times the area. -/
theorem riemannian_stability_level [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (F : IsometricFilling M)
    (hbd : (𝓡∂ 2).boundary M = range F.ι) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 100000)
    (h : ProfileClose F ε) :
    ENNReal.ofReal (4 / π * (2 * π - 10.1 * ε ^ (4 / 5 : ℝ) - 72 * ε)) ≤
      μH[2] (univ : Set M) := by
  have hπ := pi_pos
  have h1 := area_ge_level h hε hε1 fun t₁ t₂ A hA =>
    volume_pair_image_le F.isometry_ι hbd (lipschitz_anc F t₁) (lipschitz_anc F t₂) hA
  rw [ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ENNReal.ofReal (4 / π) * (ENNReal.ofReal (π / 4) * μH[2] (univ : Set M)) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show 4 / π * (π / 4) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

end Stability

end

end
