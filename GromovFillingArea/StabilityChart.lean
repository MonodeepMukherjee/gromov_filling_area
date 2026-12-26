/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The hemisphere measured by two distances to its rim

A point of the hemisphere has height `z` and longitude `t`. Its distances to the rim points at
longitudes `0` and `π/2` are `arccos (√(1 - z²) cos t)` and `arccos (√(1 - z²) sin t)`. This pair
of functions is `rimChart (z, t)`. Since `dz dt` is the area of the sphere, the Jacobian of
`rimChart` says how much area the two distances see.

* `volume_rimChart_image_ge`: on the set where `a ≤ z ≤ b` and
  `-(ϑ - c₁/√(1-z²)) < t < ϑ - c₂/√(1-z²)`, the image has area at least
  `2ϑ (b - a) - (c₁ + c₂) (arcsin b - arcsin a) - ϑ³/3 (1/a - 1/b)`.
-/

open MeasureTheory Set Real
open scoped ENNReal

@[expose] public section

noncomputable section

namespace Stability

/-- The distances to the rim points at longitudes `0` and `π/2`, height `z`, longitude `t`. -/
def rimChart (q : ℝ × ℝ) : ℝ × ℝ :=
  (arccos (√(1 - q.1 ^ 2) * cos q.2), arccos (√(1 - q.1 ^ 2) * sin q.2))

/-- The tile `a ≤ z ≤ b`, `-(ϑ - c₁ / √(1 - z²)) < t < ϑ - c₂ / √(1 - z²)`. -/
def tileSet (a b ϑ c₁ c₂ : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun z => -(ϑ - c₁ / √(1 - z ^ 2))) (fun z => ϑ - c₂ / √(1 - z ^ 2)) (Icc a b)

theorem mem_tileSet {a b ϑ c₁ c₂ : ℝ} {q : ℝ × ℝ} :
    q ∈ tileSet a b ϑ c₁ c₂ ↔ q.1 ∈ Icc a b ∧
      -(ϑ - c₁ / √(1 - q.1 ^ 2)) < q.2 ∧ q.2 < ϑ - c₂ / √(1 - q.1 ^ 2) := Iff.rfl

theorem one_sub_sq_pos {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : 0 < 1 - z ^ 2 := by nlinarith

theorem one_sub_X {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (t : ℝ) :
    1 - (√(1 - z ^ 2) * cos t) ^ 2 = z ^ 2 + (√(1 - z ^ 2) * sin t) ^ 2 := by
  rw [mul_pow, mul_pow, sq_sqrt (one_sub_sq_pos h0 h1).le, cos_sq']
  ring

theorem one_sub_Y {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (t : ℝ) :
    1 - (√(1 - z ^ 2) * sin t) ^ 2 = z ^ 2 + (√(1 - z ^ 2) * cos t) ^ 2 := by
  rw [mul_pow, mul_pow, sq_sqrt (one_sub_sq_pos h0 h1).le, sin_sq]
  ring

theorem sq_add_sq {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (t : ℝ) :
    (√(1 - z ^ 2) * cos t) ^ 2 + (√(1 - z ^ 2) * sin t) ^ 2 = 1 - z ^ 2 := by
  have := one_sub_X h0 h1 t
  linarith

/-- The derivative of `rimChart`. -/
def rimDeriv (z t : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      !![z * cos t / (√(1 - z ^ 2) * √(1 - (√(1 - z ^ 2) * cos t) ^ 2)),
        √(1 - z ^ 2) * sin t / √(1 - (√(1 - z ^ 2) * cos t) ^ 2);
        z * sin t / (√(1 - z ^ 2) * √(1 - (√(1 - z ^ 2) * sin t) ^ 2)),
        -(√(1 - z ^ 2) * cos t) / √(1 - (√(1 - z ^ 2) * sin t) ^ 2)])

theorem hasFDerivAt_rimChart {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (t : ℝ) :
    HasFDerivAt rimChart (rimDeriv z t) (z, t) := by
  have hs := one_sub_sq_pos h0 h1
  have hs' := sqrt_pos.2 hs
  have hX : 0 < 1 - (√(1 - z ^ 2) * cos t) ^ 2 := by rw [one_sub_X h0 h1]; positivity
  have hY : 0 < 1 - (√(1 - z ^ 2) * sin t) ^ 2 := by rw [one_sub_Y h0 h1]; positivity
  have hsq : HasFDerivAt (fun q : ℝ × ℝ => √(1 - q.1 ^ 2))
      ((-z / √(1 - z ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (z, t) := by
    have h : HasDerivAt (fun x : ℝ => √(1 - x ^ 2)) (-z / √(1 - z ^ 2)) z := by
      have := ((hasDerivAt_pow 2 z).const_sub 1).sqrt hs.ne'
      convert this using 1
      field_simp
      norm_num
      ring
    exact HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (z, t) h hasFDerivAt_fst
  have hc : HasFDerivAt (fun q : ℝ × ℝ => cos q.2)
      ((-sin t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (z, t) :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.snd) (z, t) (hasDerivAt_cos t) hasFDerivAt_snd
  have hsn : HasFDerivAt (fun q : ℝ × ℝ => sin q.2)
      ((cos t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (z, t) :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.snd) (z, t) (hasDerivAt_sin t) hasFDerivAt_snd
  have hne : ∀ {x : ℝ}, 0 < 1 - x ^ 2 → x ≠ -1 ∧ x ≠ 1 := fun h =>
    ⟨fun h' => by rw [h'] at h; norm_num at h, fun h' => by rw [h'] at h; norm_num at h⟩
  have h2 := (hasDerivAt_arccos (hne hX).1 (hne hX).2).comp_hasFDerivAt (z, t) (hsq.mul hc)
  have h3 := (hasDerivAt_arccos (hne hY).1 (hne hY).2).comp_hasFDerivAt (z, t) (hsq.mul hsn)
  have hX' := sqrt_pos.2 hX
  have hY' := sqrt_pos.2 hY
  have h := h2.prodMk h3
  refine h.congr_fderiv ?_
  rw [rimDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp <;> field_simp

theorem det_rimDeriv {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (t : ℝ) :
    (rimDeriv z t).det = -(z / (√(1 - (√(1 - z ^ 2) * cos t) ^ 2) *
      √(1 - (√(1 - z ^ 2) * sin t) ^ 2))) := by
  have hs' := sqrt_pos.2 (one_sub_sq_pos h0 h1)
  have hX : 0 < √(1 - (√(1 - z ^ 2) * cos t) ^ 2) := by
    rw [one_sub_X h0 h1]; positivity
  have hY : 0 < √(1 - (√(1 - z ^ 2) * sin t) ^ 2) := by
    rw [one_sub_Y h0 h1]; positivity
  rw [rimDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  generalize √(1 - (√(1 - z ^ 2) * cos t) ^ 2) = A at *
  generalize √(1 - (√(1 - z ^ 2) * sin t) ^ 2) = B at *
  generalize √(1 - z ^ 2) = s at *
  have := sin_sq_add_cos_sq t
  field_simp
  linear_combination -this

theorem abs_Y_le {z : ℝ} (t : ℝ) : |√(1 - z ^ 2) * sin t| ≤ |t| := by
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have h1 : √(1 - z ^ 2) ≤ 1 := sqrt_le_one.2 (by nlinarith [sq_nonneg z])
  calc _ ≤ 1 * |t| := mul_le_mul h1 abs_sin_le_abs (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The two distances see at least the share `1 - ϑ² / (2 a²)` of the area. -/
theorem abs_det_ge {a z t ϑ : ℝ} (ha : 0 < a) (haz : a ≤ z) (h1 : z < 1) (ht : |t| ≤ ϑ) :
    1 - ϑ ^ 2 / (2 * a ^ 2) ≤ |(rimDeriv z t).det| := by
  have h0 : 0 < z := ha.trans_le haz
  rw [det_rimDeriv h0 h1, abs_neg, ← sqrt_mul (by rw [one_sub_X h0 h1]; positivity),
    one_sub_X h0 h1, one_sub_Y h0 h1]
  set X := √(1 - z ^ 2) * cos t
  set Y := √(1 - z ^ 2) * sin t with hY
  have hXY : X ^ 2 + Y ^ 2 = 1 - z ^ 2 := sq_add_sq h0 h1 t
  have hY2 : Y ^ 2 ≤ ϑ ^ 2 := sq_le_sq' (abs_le.1 ((abs_Y_le t).trans ht)).1
    (abs_le.1 ((abs_Y_le t).trans ht)).2
  have hprod : (z ^ 2 + Y ^ 2) * (z ^ 2 + X ^ 2) ≤ (z * (1 + ϑ ^ 2 / (2 * a ^ 2))) ^ 2 := by
    have e1 : (z ^ 2 + Y ^ 2) * (z ^ 2 + X ^ 2) = z ^ 2 + X ^ 2 * Y ^ 2 := by
      linear_combination z ^ 2 * hXY
    have e2 : X ^ 2 * Y ^ 2 ≤ ϑ ^ 2 := by nlinarith [sq_nonneg X, sq_nonneg Y, sq_nonneg z]
    have e3 : ϑ ^ 2 ≤ z ^ 2 * (ϑ ^ 2 / a ^ 2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul haz haz ha.le h0.le, sq_nonneg ϑ]
    have e4 : (z * (1 + ϑ ^ 2 / (2 * a ^ 2))) ^ 2 =
        z ^ 2 + z ^ 2 * (ϑ ^ 2 / a ^ 2) + z ^ 2 * (ϑ ^ 2 / (2 * a ^ 2)) ^ 2 := by
      field_simp
      ring
    rw [e1, e4]
    nlinarith [mul_nonneg (sq_nonneg z) (sq_nonneg (ϑ ^ 2 / (2 * a ^ 2)))]
  have hδ : 0 ≤ ϑ ^ 2 / (2 * a ^ 2) := by positivity
  have hle : √((z ^ 2 + Y ^ 2) * (z ^ 2 + X ^ 2)) ≤ z * (1 + ϑ ^ 2 / (2 * a ^ 2)) :=
    sqrt_le_iff.2 ⟨by positivity, hprod⟩
  have hpos : 0 < √((z ^ 2 + Y ^ 2) * (z ^ 2 + X ^ 2)) := by positivity
  rw [abs_of_nonneg (by positivity), le_div_iff₀ hpos]
  generalize ϑ ^ 2 / (2 * a ^ 2) = δ at *
  rcases le_or_gt δ 1 with h | h
  · calc (1 - δ) * _ ≤ (1 - δ) * (z * (1 + δ)) := by
          exact mul_le_mul_of_nonneg_left hle (by linarith)
      _ ≤ z := by nlinarith [mul_nonneg h0.le (sq_nonneg δ)]
  · nlinarith

theorem injOn_rimChart {a b ϑ c₁ c₂ : ℝ} (ha : 0 < a) (hb : b < 1) (hϑ : ϑ ≤ π / 2)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) : InjOn rimChart (tileSet a b ϑ c₁ c₂) := by
  rintro ⟨z, t⟩ hq ⟨z', t'⟩ hq' h
  rw [mem_tileSet] at hq hq'
  obtain ⟨⟨hz, hzb⟩, ht⟩ := hq
  obtain ⟨⟨hz', hzb'⟩, ht'⟩ := hq'
  simp only at hz hzb ht hz' hzb' ht'
  have h0 := ha.trans_le hz
  have h0' := ha.trans_le hz'
  have h1 := hzb.trans_lt hb
  have h1' := hzb'.trans_lt hb
  have hs := sqrt_pos.2 (one_sub_sq_pos h0 h1)
  have hs' := sqrt_pos.2 (one_sub_sq_pos h0' h1')
  have bd : ∀ {x : ℝ}, 0 < 1 - x ^ 2 → x ∈ Icc (-1 : ℝ) 1 := fun h =>
    abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  have hX := arccos_injOn (bd (by rw [one_sub_X h0 h1]; positivity))
    (bd (by rw [one_sub_X h0' h1']; positivity)) (congrArg Prod.fst h)
  have hY := arccos_injOn (bd (by rw [one_sub_Y h0 h1]; positivity))
    (bd (by rw [one_sub_Y h0' h1']; positivity)) (congrArg Prod.snd h)
  have e := sq_add_sq h0 h1 t
  have e' := sq_add_sq h0' h1' t'
  simp only at hX hY
  rw [hX, hY, e'] at e
  have hzz : z = z' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : z ^ 2 = z' ^ 2) with h | h
    · exact h
    · linarith
  subst hzz
  have hsin := mul_left_cancel₀ hs.ne' hY
  have hcc₁ : 0 ≤ c₁ / √(1 - z ^ 2) := by positivity
  have hcc₂ : 0 ≤ c₂ / √(1 - z ^ 2) := by positivity
  have r := ht
  have r' := ht'
  rw [injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hsin]

theorem measurableSet_tileSet (a b ϑ c₁ c₂ : ℝ) : MeasurableSet (tileSet a b ϑ c₁ c₂) :=
  measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Icc

/-- The area in the slice at height `z`, integrated over `z`. -/
theorem integral_width {a b ϑ c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    IntegrableOn (fun z => 2 * (ϑ - c / √(1 - z ^ 2)) - ϑ ^ 3 / (3 * z ^ 2)) (Icc a b) ∧
    ∫ z in Icc a b, (2 * (ϑ - c / √(1 - z ^ 2)) - ϑ ^ 3 / (3 * z ^ 2)) =
      2 * ϑ * (b - a) - 2 * c * (arcsin b - arcsin a) - ϑ ^ 3 / 3 * (1 / a - 1 / b) := by
  have hz : ∀ z ∈ Icc a b, 0 < z ∧ z < 1 := fun z hz => ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩
  have hcont : ContinuousOn
      (fun z => 2 * (ϑ - c / √(1 - z ^ 2)) - ϑ ^ 3 / (3 * z ^ 2)) (Icc a b) := by
    refine (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.div ?_ ?_))).sub
      (continuousOn_const.div (by fun_prop) ?_)
    · fun_prop
    · exact fun z h => (sqrt_pos.2 (one_sub_sq_pos (hz z h).1 (hz z h).2)).ne'
    · intro z h
      have := (hz z h).1
      positivity
  refine ⟨hcont.integrableOn_Icc, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => 2 * (ϑ * z - c * arcsin z) + ϑ ^ 3 / 3 * z⁻¹) (fun z h => ?_)
      (hcont.intervalIntegrable_of_Icc hab)]
  · have := ha.ne'
    have := (ha.trans_le hab).ne'
    ring
  · rw [uIcc_of_le hab] at h
    have h0 := (hz z h).1
    have h := ((((hasDerivAt_id z).const_mul ϑ).sub ((hasDerivAt_arcsin (x := z)
      (by linarith) (by linarith [(hz z h).2])).const_mul c)).const_mul 2).add
      ((hasDerivAt_inv h0.ne').const_mul (ϑ ^ 3 / 3))
    refine h.congr_deriv ?_
    ring

theorem ofReal_integral_le {s : Set ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f s) :
    ENNReal.ofReal (∫ z in s, f z) ≤ ∫⁻ z in s, ENNReal.ofReal (f z) := by
  have h1 : ∫ z in s, f z ≤ ∫ z in s, max (f z) 0 :=
    integral_mono hf hf.pos_part fun z => le_max_left _ _
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part
    (Filter.Eventually.of_forall fun z => le_max_right _ _)]
  refine lintegral_mono fun z => ?_
  rcases le_total (f z) 0 with h | h
  · simp [max_eq_right h]
  · simp [max_eq_left h]

/-- The area seen in the slice at height `z`. -/
theorem slice_ge {z V W ϑ : ℝ} (hz : 0 < z) (hV : V ≤ ϑ) (hW : W ≤ ϑ) (hϑ : 0 ≤ ϑ) :
    ENNReal.ofReal (V + W - ϑ ^ 3 / (3 * z ^ 2)) ≤
      ∫⁻ t in Ioo (-V) W, ENNReal.ofReal (1 - t ^ 2 / (2 * z ^ 2)) := by
  rcases le_or_gt (V + W) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · have : 0 ≤ ϑ ^ 3 / (3 * z ^ 2) := by positivity
      linarith
  have hc : Continuous fun t : ℝ => 1 - t ^ 2 / (2 * z ^ 2) := by fun_prop
  have hi : IntegrableOn (fun t : ℝ => 1 - t ^ 2 / (2 * z ^ 2)) (Ioo (-V) W) :=
    (hc.continuousOn.integrableOn_Icc (a := -V) (b := W)).mono_set Ioo_subset_Icc_self
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_integral_le hi)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => t - t ^ 3 / (6 * z ^ 2)) (fun t _ => ?_) (hc.intervalIntegrable _ _)]
  · have h3 : V ^ 3 + W ^ 3 ≤ 2 * ϑ ^ 3 := by
      have h1 := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).monotone hV
      have h2 := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).monotone hW
      linarith
    have h4 : (V ^ 3 + W ^ 3) / (6 * z ^ 2) ≤ 2 * ϑ ^ 3 / (6 * z ^ 2) := by gcongr
    have e : W - W ^ 3 / (6 * z ^ 2) - (-V - (-V) ^ 3 / (6 * z ^ 2)) =
        V + W - (V ^ 3 + W ^ 3) / (6 * z ^ 2) := by
      field_simp
      ring
    have e' : 2 * ϑ ^ 3 / (6 * z ^ 2) = ϑ ^ 3 / (3 * z ^ 2) := by
      field_simp
      ring
    rw [e, ← e']
    linarith
  · refine ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const (6 * z ^ 2))).congr_deriv ?_
    field_simp
    norm_num
    ring

/-- **Area seen by two rim distances on a tile.** The loss `ϑ³/3 (1/a - 1/b)` comes from the
Jacobian, averaged over the tile, and the loss `(c₁ + c₂) (arcsin b - arcsin a)` from its
sides. -/
theorem volume_rimChart_image_ge {a b ϑ c₁ c₂ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ π / 2) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ENNReal.ofReal (2 * ϑ * (b - a) - (c₁ + c₂) * (arcsin b - arcsin a) -
      ϑ ^ 3 / 3 * (1 / a - 1 / b)) ≤ volume (rimChart '' tileSet a b ϑ c₁ c₂) := by
  have hm := measurableSet_tileSet a b ϑ c₁ c₂
  have hz : ∀ q ∈ tileSet a b ϑ c₁ c₂, 0 < q.1 ∧ q.1 < 1 := fun q hq => by
    rw [mem_tileSet] at hq
    exact ⟨ha.trans_le hq.1.1, hq.1.2.trans_lt hb⟩
  obtain ⟨hi, he⟩ := integral_width (ϑ := ϑ) (c := (c₁ + c₂) / 2) ha hab hb
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hm (f' := fun q => rimDeriv q.1 q.2)
    (fun q hq => (hasFDerivAt_rimChart (hz q hq).1 (hz q hq).2 q.2).hasFDerivWithinAt)
    (injOn_rimChart ha hb hϑ hc₁ hc₂)]
  set g : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (1 - q.2 ^ 2 / (2 * q.1 ^ 2)) with hg
  have hgm : Measurable g := by
    refine ENNReal.measurable_ofReal.comp ?_
    fun_prop
  have e : 2 * ϑ * (b - a) - (c₁ + c₂) * (arcsin b - arcsin a) - ϑ ^ 3 / 3 * (1 / a - 1 / b) =
      ∫ z in Icc a b, (2 * (ϑ - (c₁ + c₂) / 2 / √(1 - z ^ 2)) - ϑ ^ 3 / (3 * z ^ 2)) := by
    rw [he]
    ring
  rw [e]
  calc _ ≤ ∫⁻ z in Icc a b, ENNReal.ofReal
          (2 * (ϑ - (c₁ + c₂) / 2 / √(1 - z ^ 2)) - ϑ ^ 3 / (3 * z ^ 2)) := ofReal_integral_le hi
    _ ≤ ∫⁻ z in Icc a b, ∫⁻ t, (tileSet a b ϑ c₁ c₂).indicator g (z, t) := by
        refine setLIntegral_mono' measurableSet_Icc fun z h => ?_
        have hcs₁ : 0 ≤ c₁ / √(1 - z ^ 2) := by positivity
        have hcs₂ : 0 ≤ c₂ / √(1 - z ^ 2) := by positivity
        have e : 2 * (ϑ - (c₁ + c₂) / 2 / √(1 - z ^ 2)) =
            (ϑ - c₁ / √(1 - z ^ 2)) + (ϑ - c₂ / √(1 - z ^ 2)) := by ring
        rw [e]
        refine (slice_ge (ha.trans_le h.1) (by linarith) (by linarith) hϑ0).trans ?_
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ Ioo (-(ϑ - c₁ / √(1 - z ^ 2))) (ϑ - c₂ / √(1 - z ^ 2))
        · have hq : (z, t) ∈ tileSet a b ϑ c₁ c₂ := ⟨h, ht⟩
          rw [indicator_of_mem ht, indicator_of_mem hq]
        · rw [indicator_of_notMem ht]
          exact zero_le
    _ ≤ ∫⁻ z, ∫⁻ t, (tileSet a b ϑ c₁ c₂).indicator g (z, t) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ q in tileSet a b ϑ c₁ c₂, g q := by
        rw [← lintegral_indicator hm, Measure.volume_eq_prod,
          lintegral_prod _ (hgm.indicator hm).aemeasurable]
    _ ≤ _ := setLIntegral_mono' hm fun q hq => ENNReal.ofReal_le_ofReal (by
        have := abs_det_ge (t := q.2) (hz q hq).1 le_rfl (hz q hq).2 le_rfl
        rwa [sq_abs] at this)

end Stability

end

end
