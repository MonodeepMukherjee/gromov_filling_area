/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnStarPod
public import GromovFillingArea.HemisphereWitness

/-!
# Sharp widths of the round hemisphere

For the round hemisphere `Hemi` (`HemisphereWitness`, great-circle metric):

* `widthInto_real_hemi`: `widthInto Hemi ℝ = π`, and `urysohnWidth_zero_hemi`: `UW_0 = π`.
  The lower bounds hold for every filling (`UrysohnFilling`); the hemisphere has diameter `π`.
* `widthInto_pod_three_hemi`: `widthInto Hemi (Pod 3) = 2π/3`. The lower bound holds for every
  filling (`UrysohnStarPod`). The upper bound is the explicit **tripod map** `tri`: with
  boundary meridians at azimuths `π/3, π, 5π/3`, leg `k` is the open `120°` sector centred at
  azimuth `2πk/3`, and the leg coordinate is a positive part of linear forms vanishing on its
  bounding meridians. Non-central fibres lie in one closed `120°` sector and the central fibre in
  the three meridians, so every fibre has angular diameter `≤ 2π/3`.
* `widthInto_pod_three_lt_real_hemi`: a tree target strictly beats an interval target.
-/

open Set Metric UrysohnWidth UrysohnStarPod Hemisphere InnerProductGeometry
open scoped ENNReal

@[expose] public section

noncomputable section

namespace UrysohnHemisphere

/-! ### Diameter `π` and the interval width -/

theorem ediam_hemi_le : ediam (univ : Set Hemi) ≤ ENNReal.ofReal Real.pi :=
  ediam_le fun x _ y _ => by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (angle_le_pi _ _)

/-- **`widthInto Hemi ℝ = π`.** -/
theorem widthInto_real_hemi : widthInto Hemi ℝ = ENNReal.ofReal Real.pi :=
  le_antisymm ((widthInto_le (ContinuousMap.const Hemi (0 : ℝ))).trans
      ((fibreWidth_const_le (0 : ℝ)).trans ediam_hemi_le))
    (UrysohnFilling.ofReal_pi_le_widthInto_real hemiIsometricFilling)

/-- **`UW_0(Hemi) = π`.** -/
theorem urysohnWidth_zero_hemi : urysohnWidth 0 Hemi = ENNReal.ofReal Real.pi :=
  le_antisymm ((urysohnWidth_le_ediam 0).trans ediam_hemi_le)
    (UrysohnFilling.ofReal_pi_le_urysohnWidth_zero hemiIsometricFilling)

/-! ### Planar sector inequalities -/

/-- `√3`. -/
abbrev s3 : ℝ := √3

theorem s3_pos : 0 < s3 := Real.sqrt_pos.2 (by norm_num)

theorem s3_mul_self : s3 * s3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- **Two points of the closed sector `|q| ≤ √3 p` in the unit disk are at most `120°` apart:**
`p p' + q q' ≥ -1/2`. -/
theorem sector_inner_ge {p q p' q' : ℝ} (h1 : |q| ≤ s3 * p) (h2 : |q'| ≤ s3 * p')
    (hn : p ^ 2 + q ^ 2 ≤ 1) (hn' : p' ^ 2 + q' ^ 2 ≤ 1) : -1 / 2 ≤ p * p' + q * q' := by
  have hs := s3_pos
  have h3 := s3_mul_self
  have ha := abs_nonneg q
  have hb := abs_nonneg q'
  have hp : 0 ≤ p := by nlinarith
  have hp' : 0 ≤ p' := by nlinarith
  have hq2 : q ^ 2 ≤ 3 * p ^ 2 := by
    have := mul_le_mul h1 h1 ha (by nlinarith)
    rw [← sq_abs q]; nlinarith
  have hq2' : q' ^ 2 ≤ 3 * p' ^ 2 := by
    have := mul_le_mul h2 h2 hb (by nlinarith)
    rw [← sq_abs q']; nlinarith
  have hab : |q| * |q'| ≤ 3 * (p * p') := by
    have := mul_le_mul h1 h2 hb (by nlinarith)
    have e : s3 * p * (s3 * p') = 3 * (p * p') := by
      rw [show s3 * p * (s3 * p') = s3 * s3 * (p * p') by ring, h3]
    linarith
  have hab2 : (|q| * |q'|) ^ 2 ≤ 9 / 16 := by
    rw [mul_pow, sq_abs, sq_abs]
    have : q ^ 2 ≤ 3 / 4 := by nlinarith
    have : q' ^ 2 ≤ 3 / 4 := by nlinarith
    have := mul_le_mul this ‹q ^ 2 ≤ 3 / 4› (sq_nonneg _) (by norm_num)
    nlinarith
  have hab3 : |q| * |q'| ≤ 3 / 4 := by nlinarith [mul_nonneg ha hb]
  have hqq : -(|q| * |q'|) ≤ q * q' := by
    rw [← abs_mul]; exact neg_abs_le _
  nlinarith

/-! ### The three leg forms -/

/-- Leg `0`: positive on the open sector `|q| < √3 p` (azimuths in `(-π/3, π/3)`). -/
def f0 (p q : ℝ) : ℝ := min (s3 * p - q) (s3 * p + q)

/-- Leg `1`: positive on azimuths in `(π/3, π)`. -/
def f1 (p q : ℝ) : ℝ := min (2 * q) (q - s3 * p)

/-- Leg `2`: positive on azimuths in `(π, 5π/3)`. -/
def f2 (p q : ℝ) : ℝ := min (-s3 * p - q) (-2 * q)

theorem not_f0_f1 {p q : ℝ} (h0 : 0 < f0 p q) (h1 : 0 < f1 p q) : False := by
  simp only [f0, f1, lt_min_iff] at h0 h1
  linarith [h0.1, h1.2]

theorem not_f0_f2 {p q : ℝ} (h0 : 0 < f0 p q) (h2 : 0 < f2 p q) : False := by
  simp only [f0, f2, lt_min_iff] at h0 h2
  linarith [h0.2, h2.1]

theorem not_f1_f2 {p q : ℝ} (h1 : 0 < f1 p q) (h2 : 0 < f2 p q) : False := by
  simp only [f1, f2, lt_min_iff] at h1 h2
  linarith [h1.1, h2.2]

/-- Sector `0` inner bound. -/
theorem inner_ge_of_f0 {p q p' q' : ℝ} (h : 0 < f0 p q) (h' : 0 < f0 p' q')
    (hn : p ^ 2 + q ^ 2 ≤ 1) (hn' : p' ^ 2 + q' ^ 2 ≤ 1) : -1 / 2 ≤ p * p' + q * q' := by
  simp only [f0, lt_min_iff] at h h'
  exact sector_inner_ge (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) hn hn'

/-- Rotation by `-2π/3`. -/
def rotP (p q : ℝ) : ℝ := -p / 2 + s3 * q / 2

def rotQ (p q : ℝ) : ℝ := -s3 * p / 2 - q / 2

theorem rot_inner (p q p' q' : ℝ) :
    rotP p q * rotP p' q' + rotQ p q * rotQ p' q' = p * p' + q * q' := by
  simp only [rotP, rotQ]
  linear_combination (q * q' / 4 + p * p' / 4) * s3_mul_self

theorem rot_norm (p q : ℝ) : rotP p q ^ 2 + rotQ p q ^ 2 = p ^ 2 + q ^ 2 := by
  have := rot_inner p q p q
  nlinarith

theorem f0_rot_of_f1 {p q : ℝ} (h : 0 < f1 p q) : 0 < f0 (rotP p q) (rotQ p q) := by
  have e1 : s3 * rotP p q - rotQ p q = 2 * q := by
    simp only [rotP, rotQ]; linear_combination (q / 2) * s3_mul_self
  have e2 : s3 * rotP p q + rotQ p q = q - s3 * p := by
    simp only [rotP, rotQ]; linear_combination (q / 2) * s3_mul_self
  simp only [f0, f1, lt_min_iff] at h ⊢
  rw [e1, e2]
  exact h

theorem f0_rot_rot_of_f2 {p q : ℝ} (h : 0 < f2 p q) :
    0 < f0 (rotP (rotP p q) (rotQ p q)) (rotQ (rotP p q) (rotQ p q)) := by
  have e1 : s3 * rotP (rotP p q) (rotQ p q) - rotQ (rotP p q) (rotQ p q) = -s3 * p - q := by
    simp only [rotP, rotQ]; linear_combination (-s3 * p / 4 - q / 4) * s3_mul_self
  have e2 : s3 * rotP (rotP p q) (rotQ p q) + rotQ (rotP p q) (rotQ p q) = -2 * q := by
    simp only [rotP, rotQ]; linear_combination (-s3 * p / 4 - 3 * q / 4) * s3_mul_self
  simp only [f0, f2, lt_min_iff] at h ⊢
  rw [e1, e2]
  exact h

theorem inner_ge_of_f1 {p q p' q' : ℝ} (h : 0 < f1 p q) (h' : 0 < f1 p' q')
    (hn : p ^ 2 + q ^ 2 ≤ 1) (hn' : p' ^ 2 + q' ^ 2 ≤ 1) : -1 / 2 ≤ p * p' + q * q' := by
  rw [← rot_inner]
  exact inner_ge_of_f0 (f0_rot_of_f1 h) (f0_rot_of_f1 h') (by rw [rot_norm]; exact hn)
    (by rw [rot_norm]; exact hn')

theorem inner_ge_of_f2 {p q p' q' : ℝ} (h : 0 < f2 p q) (h' : 0 < f2 p' q')
    (hn : p ^ 2 + q ^ 2 ≤ 1) (hn' : p' ^ 2 + q' ^ 2 ≤ 1) : -1 / 2 ≤ p * p' + q * q' := by
  rw [← rot_inner, ← rot_inner (rotP p q)]
  exact inner_ge_of_f0 (f0_rot_rot_of_f2 h) (f0_rot_rot_of_f2 h')
    (by rw [rot_norm, rot_norm]; exact hn) (by rw [rot_norm, rot_norm]; exact hn')

/-- The centre fibre lies on the three boundary meridians. -/
theorem centre_cases {p q : ℝ} (h0 : f0 p q ≤ 0) (h1 : f1 p q ≤ 0) (h2 : f2 p q ≤ 0) :
    (q = s3 * p ∧ 0 ≤ p) ∨ (q = -(s3 * p) ∧ 0 ≤ p) ∨ (q = 0 ∧ p ≤ 0) := by
  have hs := s3_pos
  simp only [f0, f1, f2, min_le_iff] at h0 h1 h2
  rcases lt_trichotomy q 0 with hq | hq | hq
  · have hp : -q ≤ s3 * p := by rcases h2 with h | h <;> linarith
    have hp' : 0 ≤ p := by
      by_contra hc; push Not at hc; nlinarith
    rcases h0 with h | h
    · linarith
    · exact Or.inr (Or.inl ⟨by linarith, hp'⟩)
  · subst hq
    refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    have : s3 * p ≤ 0 := by rcases h0 with h | h <;> linarith
    by_contra hc; push Not at hc; nlinarith
  · have hp : q ≤ s3 * p := by rcases h1 with h | h <;> linarith
    have hp' : 0 ≤ p := by
      by_contra hc; push Not at hc; nlinarith
    rcases h0 with h | h
    · exact Or.inl ⟨by linarith, hp'⟩
    · nlinarith

/-- Two centre points are at most `120°` apart. -/
theorem centre_inner_ge {p q p' q' : ℝ} (h0 : f0 p q ≤ 0) (h1 : f1 p q ≤ 0) (h2 : f2 p q ≤ 0)
    (h0' : f0 p' q' ≤ 0) (h1' : f1 p' q' ≤ 0) (h2' : f2 p' q' ≤ 0)
    (hn : p ^ 2 + q ^ 2 ≤ 1) (hn' : p' ^ 2 + q' ^ 2 ≤ 1) : -1 / 2 ≤ p * p' + q * q' := by
  have h3 := s3_mul_self
  have m1 : s3 * p * (s3 * p') = 3 * (p * p') := by
    rw [show s3 * p * (s3 * p') = s3 * s3 * (p * p') by ring, h3]
  have q1 : (s3 * p) ^ 2 = 3 * p ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have q2 : (s3 * p') ^ 2 = 3 * p' ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rcases centre_cases h0 h1 h2 with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;>
    rcases centre_cases h0' h1' h2' with ⟨rfl, hp'⟩ | ⟨rfl, hp'⟩ | ⟨rfl, hp'⟩ <;>
    simp only [neg_mul, mul_neg, neg_neg, mul_zero, add_zero, neg_sq, q1, q2, m1,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hn hn' ⊢
  · nlinarith [mul_nonneg hp hp']
  · nlinarith [sq_nonneg (p - p')]
  · nlinarith [sq_nonneg (2 * p + p'), mul_nonneg hp (neg_nonneg.2 hp')]
  · nlinarith [sq_nonneg (p - p')]
  · nlinarith [mul_nonneg hp hp']
  · nlinarith [sq_nonneg (2 * p + p'), mul_nonneg hp (neg_nonneg.2 hp')]
  · nlinarith [sq_nonneg (p + 2 * p'), mul_nonneg (neg_nonneg.2 hp) hp']
  · nlinarith [sq_nonneg (p + 2 * p'), mul_nonneg (neg_nonneg.2 hp) hp']
  · nlinarith [mul_nonneg (neg_nonneg.2 hp) (neg_nonneg.2 hp')]

/-- **Every fibre configuration is within `120°`.** If the three positive parts agree at two
points of the closed unit disk, then `p p' + q q' ≥ -1/2`. -/
theorem inner_ge_of_tri_eq {p q p' q' : ℝ}
    (e0 : max 0 (f0 p q) = max 0 (f0 p' q')) (e1 : max 0 (f1 p q) = max 0 (f1 p' q'))
    (e2 : max 0 (f2 p q) = max 0 (f2 p' q'))
    (hn : p ^ 2 + q ^ 2 ≤ 1) (hn' : p' ^ 2 + q' ^ 2 ≤ 1) : -1 / 2 ≤ p * p' + q * q' := by
  have pos_of {a b : ℝ} (e : max 0 a = max 0 b) (ha : 0 < a) : 0 < b := by
    rw [max_eq_right ha.le] at e
    by_contra hb; push Not at hb
    rw [max_eq_left hb] at e; linarith
  have np_of {a b : ℝ} (e : max 0 a = max 0 b) (ha : a ≤ 0) : b ≤ 0 := by
    rw [max_eq_left ha] at e
    by_contra hb; push Not at hb
    rw [max_eq_right hb.le] at e; linarith
  rcases lt_or_ge 0 (f0 p q) with h0 | h0
  · exact inner_ge_of_f0 h0 (pos_of e0 h0) hn hn'
  rcases lt_or_ge 0 (f1 p q) with h1 | h1
  · exact inner_ge_of_f1 h1 (pos_of e1 h1) hn hn'
  rcases lt_or_ge 0 (f2 p q) with h2 | h2
  · exact inner_ge_of_f2 h2 (pos_of e2 h2) hn hn'
  exact centre_inner_ge h0 h1 h2 (np_of e0 h0) (np_of e1 h1) (np_of e2 h2) hn hn'

/-! ### The tripod map -/

/-- The leg vector of a hemisphere point. -/
def triVec (x : Hemi) : Fin 3 → ℝ :=
  ![max 0 (f0 (x.1 0) (x.1 1)), max 0 (f1 (x.1 0) (x.1 1)), max 0 (f2 (x.1 0) (x.1 1))]

theorem pos_of_max_ne_zero {a : ℝ} (h : max 0 a ≠ 0) : 0 < a := by
  by_contra ha; push Not at ha
  exact h (max_eq_left ha)

theorem triVec_mem (x : Hemi) : triVec x ∈ Pod 3 := by
  refine ⟨fun i => ?_, fun i j hi hj => ?_⟩
  · fin_cases i <;> simp [triVec]
  · fin_cases i <;> fin_cases j <;> simp only [triVec] at hi hj <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hi hj <;>
      first
      | rfl
      | exact (not_f0_f1 (pos_of_max_ne_zero hi) (pos_of_max_ne_zero hj)).elim
      | exact (not_f0_f1 (pos_of_max_ne_zero hj) (pos_of_max_ne_zero hi)).elim
      | exact (not_f0_f2 (pos_of_max_ne_zero hi) (pos_of_max_ne_zero hj)).elim
      | exact (not_f0_f2 (pos_of_max_ne_zero hj) (pos_of_max_ne_zero hi)).elim
      | exact (not_f1_f2 (pos_of_max_ne_zero hi) (pos_of_max_ne_zero hj)).elim
      | exact (not_f1_f2 (pos_of_max_ne_zero hj) (pos_of_max_ne_zero hi)).elim

/-- The tripod map `Hemi → Pod 3`. -/
def tri (x : Hemi) : Pod 3 := ⟨triVec x, triVec_mem x⟩

theorem continuous_tri : Continuous tri := by
  refine Continuous.subtype_mk ?_ _
  have h := Hemi.continuous_val
  have hp : Continuous fun x : Hemi => x.1 0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp h
  have hq : Continuous fun x : Hemi => x.1 1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.comp h
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [triVec, f0, f1, f2] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    fun_prop

/-- Planar coordinates of a hemisphere point lie in the unit disk. -/
theorem planar_norm_le (x : Hemi) : x.1 0 ^ 2 + x.1 1 ^ 2 ≤ 1 := by
  have h := norm_sq_E3 x.1
  rw [x.2.1] at h
  nlinarith [sq_nonneg (x.1 2)]

/-- Angle `≤ 2π/3` from inner product `≥ -1/2` for unit vectors. -/
theorem angle_le_of_inner_ge {x y : Hemi} (h : -1 / 2 ≤ inner ℝ x.1 y.1) :
    angle x.1 y.1 ≤ 2 * Real.pi / 3 := by
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  rw [angle, x.2.1, y.2.1, mul_one, div_one]
  calc Real.arccos (inner ℝ x.1 y.1) ≤ Real.arccos (-1 / 2) := Real.arccos_le_arccos h
    _ = 2 * Real.pi / 3 := by
      rw [← hc, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- **The tripod map has fibre width `≤ 2π/3`.** -/
theorem fibreWidth_tri_le : fibreWidth tri ≤ ENNReal.ofReal (2 * Real.pi / 3) := by
  refine fibreWidth_le fun x y hxy => ?_
  have hv : triVec x = triVec y := congrArg Subtype.val hxy
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  simp only [triVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
  have hin := inner_ge_of_tri_eq e0 e1 e2 (planar_norm_le x) (planar_norm_le y)
  have hinner : -1 / 2 ≤ inner ℝ x.1 y.1 := by
    rw [inner_E3]
    nlinarith [mul_nonneg x.2.2 y.2.2]
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (angle_le_of_inner_ge hinner)

/-- **`widthInto Hemi (Pod 3) = 2π/3`**: sharp tripod width of the hemisphere. -/
theorem widthInto_pod_three_hemi : widthInto Hemi (Pod 3) = ENNReal.ofReal (2 * Real.pi / 3) :=
  le_antisymm ((widthInto_le ⟨tri, continuous_tri⟩).trans fibreWidth_tri_le)
    (two_pi_div_three_le_widthInto_pod hemiIsometricFilling 3)

/-- A tree target strictly beats an interval target on the hemisphere. -/
theorem widthInto_pod_three_lt_real_hemi : widthInto Hemi (Pod 3) < widthInto Hemi ℝ := by
  rw [widthInto_pod_three_hemi, widthInto_real_hemi]
  exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 (by linarith [Real.pi_pos])

end UrysohnHemisphere

end

end
