/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cube-Section Projection Inequality

For a plane `z = a x + b y + c` with `|a|, |b| ≤ 1`, the part of the plane inside the unit cube
projects onto the `xy`-plane as the strip-in-square set

`cubeStrip a b c = {(x, y) ∈ [0,1]² : 0 ≤ a x + b y + c ≤ 1}`.

The three coordinate projections of that cube section have total area
`(1 + |a| + |b|) · λ(cubeStrip a b c)`. This module proves the sharp bound

* `cubeStrip_projection_sum_le`: `(1 + |a| + |b|) · λ(cubeStrip a b c) ≤ 9 / 4`.

Equality holds at `a = b = 1`, `c = -1/2`, where the section is the regular hexagon.

**Proof.** Reflections `x ↦ 1 - x`, `y ↦ 1 - y` reduce to `a, b ≥ 0`
(`exists_volume_cubeStrip_abs`). If `a + b ≤ 1` the strip has area at most `1`. Otherwise
two right triangles at the corners `(0,0)` and `(1,1)` lie in the square and outside the strip
(`lowTri_subset`, `highTri_subset`). They have legs fitting in the square and total area at least
`(a + b - 1)² / (4ab)` (`volume_lowTri`). The bound then reduces to `(a + b - 2)² ≥ 0`
(`strip_area_algebra`).

This is step (a) of the rectifiable `16π²/27` route (`plans/sixteen_pi_sq_27.md`).
-/

open MeasureTheory Set

@[expose] public section

noncomputable section

namespace CubeSection

/-- The projection to the `xy`-plane of the plane `z = a x + b y + c` cut by the unit cube. -/
def cubeStrip (a b c : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
    0 ≤ a * p.1 + b * p.2 + c ∧ a * p.1 + b * p.2 + c ≤ 1}

/-- The unit square in `ℝ × ℝ`. -/
def unitSq : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

lemma volume_unitSq : volume unitSq = 1 := by
  rw [unitSq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

lemma cubeStrip_subset_unitSq (a b c : ℝ) : cubeStrip a b c ⊆ unitSq :=
  fun _ hp => ⟨hp.1, hp.2.1⟩

lemma isClosed_cubeStrip (a b c : ℝ) : IsClosed (cubeStrip a b c) := by
  have h1 : Continuous fun p : ℝ × ℝ => a * p.1 + b * p.2 + c := by fun_prop
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))

lemma measurableSet_cubeStrip (a b c : ℝ) : MeasurableSet (cubeStrip a b c) :=
  (isClosed_cubeStrip a b c).measurableSet

lemma volume_cubeStrip_le_one (a b c : ℝ) : volume (cubeStrip a b c) ≤ 1 :=
  volume_unitSq ▸ measure_mono (cubeStrip_subset_unitSq a b c)

lemma volume_cubeStrip_ne_top (a b c : ℝ) : volume (cubeStrip a b c) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (volume_cubeStrip_le_one a b c)

/-! ### Reflections -/

lemma measurePreserving_one_sub :
    MeasurePreserving (fun x : ℝ => 1 - x) volume volume :=
  volume.measurePreserving_sub_left 1

lemma measurePreserving_reflect_fst :
    MeasurePreserving (fun p : ℝ × ℝ => (1 - p.1, p.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact measurePreserving_one_sub.prod (MeasurePreserving.id volume)

lemma measurePreserving_reflect_snd :
    MeasurePreserving (fun p : ℝ × ℝ => (p.1, 1 - p.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod measurePreserving_one_sub

lemma cubeStrip_neg_fst (a b c : ℝ) :
    cubeStrip (-a) b (c + a) = (fun p : ℝ × ℝ => (1 - p.1, p.2)) ⁻¹' cubeStrip a b c := by
  ext ⟨x, y⟩
  simp only [cubeStrip, mem_ofPred_eq, mem_preimage, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨⟨by linarith, by linarith⟩, h3, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨⟨by linarith, by linarith⟩, h3, by linarith, by linarith⟩

lemma cubeStrip_neg_snd (a b c : ℝ) :
    cubeStrip a (-b) (c + b) = (fun p : ℝ × ℝ => (p.1, 1 - p.2)) ⁻¹' cubeStrip a b c := by
  ext ⟨x, y⟩
  simp only [cubeStrip, mem_ofPred_eq, mem_preimage, mem_Icc]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
    exact ⟨h1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
    exact ⟨h1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma volume_cubeStrip_neg_fst (a b c : ℝ) :
    volume (cubeStrip (-a) b (c + a)) = volume (cubeStrip a b c) := by
  rw [cubeStrip_neg_fst]
  exact measurePreserving_reflect_fst.measure_preimage
    (measurableSet_cubeStrip a b c).nullMeasurableSet

lemma volume_cubeStrip_neg_snd (a b c : ℝ) :
    volume (cubeStrip a (-b) (c + b)) = volume (cubeStrip a b c) := by
  rw [cubeStrip_neg_snd]
  exact measurePreserving_reflect_snd.measure_preimage
    (measurableSet_cubeStrip a b c).nullMeasurableSet

lemma exists_volume_cubeStrip_abs_fst (a b c : ℝ) :
    ∃ c', volume (cubeStrip a b c) = volume (cubeStrip |a| b c') := by
  rcases le_or_gt 0 a with ha | ha
  · exact ⟨c, by rw [abs_of_nonneg ha]⟩
  · refine ⟨c + a, ?_⟩
    rw [abs_of_neg ha, ← volume_cubeStrip_neg_fst (-a) b (c + a)]
    congr 2 <;> ring

lemma exists_volume_cubeStrip_abs_snd (a b c : ℝ) :
    ∃ c', volume (cubeStrip a b c) = volume (cubeStrip a |b| c') := by
  rcases le_or_gt 0 b with hb | hb
  · exact ⟨c, by rw [abs_of_nonneg hb]⟩
  · refine ⟨c + b, ?_⟩
    rw [abs_of_neg hb, ← volume_cubeStrip_neg_snd a (-b) (c + b)]
    congr 2 <;> ring

/-- Reflections reduce the strip area to nonnegative slopes. -/
lemma exists_volume_cubeStrip_abs (a b c : ℝ) :
    ∃ c', volume (cubeStrip a b c) = volume (cubeStrip |a| |b| c') := by
  obtain ⟨c₁, h₁⟩ := exists_volume_cubeStrip_abs_fst a b c
  obtain ⟨c₂, h₂⟩ := exists_volume_cubeStrip_abs_snd |a| b c₁
  exact ⟨c₂, h₁.trans h₂⟩

/-! ### Corner triangles -/

/-- The open right triangle `{x, y > 0, α x + β y < τ}`, as a region between two graphs. -/
def lowTri (α β τ : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun _ => (0 : ℝ)) (fun x => (τ - α * x) / β) (Ioo 0 (τ / α))

lemma measurableSet_lowTri (α β τ : ℝ) : MeasurableSet (lowTri α β τ) :=
  measurableSet_regionBetween measurable_const (by fun_prop) measurableSet_Ioo

lemma integral_lowTri (α β τ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) :
    ∫ x in Ioo 0 (τ / α), ((fun x : ℝ => (τ - α * x) / β) - fun _ : ℝ => (0 : ℝ)) x =
      τ ^ 2 / (2 * α * β) := by
  have hT : 0 ≤ τ / α := div_nonneg hτ hα.le
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT]
  simp only [Pi.sub_apply, sub_zero]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  · have h : α * τ ^ 2 * α⁻¹ = τ ^ 2 := by
      rw [mul_comm α, mul_assoc, mul_inv_cancel₀ hα.ne', mul_one]
    field_simp
    linear_combination 2 * h
  · exact intervalIntegrable_const
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _

/-- The corner triangle has area `τ² / (2αβ)`. -/
lemma volume_lowTri (α β τ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) :
    volume (lowTri α β τ) = ENNReal.ofReal (τ ^ 2 / (2 * α * β)) := by
  rw [lowTri, Measure.volume_eq_prod, volume_regionBetween_eq_integral]
  · rw [integral_lowTri α β τ hα hβ hτ]
  · exact integrableOn_const (by simp) (by simp)
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  · exact measurableSet_Ioo
  · intro x hx
    exact div_nonneg (by nlinarith [hx.2, mul_div_cancel₀ τ hα.ne']) hβ.le

/-- The reflected triangle at the corner `(1, 1)`. -/
def highTri (α β τ : ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (1 - p.1, 1 - p.2)) ⁻¹' lowTri α β τ

lemma measurePreserving_reflect :
    MeasurePreserving (fun p : ℝ × ℝ => (1 - p.1, 1 - p.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact measurePreserving_one_sub.prod measurePreserving_one_sub

lemma measurableSet_highTri (α β τ : ℝ) : MeasurableSet (highTri α β τ) :=
  measurePreserving_reflect.measurable (measurableSet_lowTri α β τ)

lemma volume_highTri (α β τ : ℝ) :
    volume (highTri α β τ) = volume (lowTri α β τ) :=
  measurePreserving_reflect.measure_preimage (measurableSet_lowTri α β τ).nullMeasurableSet

lemma mem_lowTri {α β τ x y : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : (x, y) ∈ lowTri α β τ) :
    0 < x ∧ 0 < y ∧ α * x < τ ∧ α * x + β * y < τ := by
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := h
  have hy1' : β * y < τ - α * x := by
    have := (lt_div_iff₀ hβ).1 hy1
    linarith
  have hx1' : α * x < τ := by
    have := (lt_div_iff₀ hα).1 hx1
    linarith
  exact ⟨hx0, hy0, hx1', by linarith⟩

/-- The low corner triangle lies in the square and strictly below the strip. -/
lemma lowTri_subset {a b c τ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτa : τ ≤ a) (hτb : τ ≤ b) (hτc : τ ≤ max (-c) 0) :
    lowTri a b τ ⊆ unitSq ∩ {p | a * p.1 + b * p.2 + c < 0} := by
  rintro ⟨x, y⟩ hp
  obtain ⟨hx, hy, hax, hs⟩ := mem_lowTri ha hb hp
  have hpos : 0 < τ := by nlinarith
  have hc : τ ≤ -c := by
    rcases le_max_iff.1 hτc with h | h
    · exact h
    · linarith
  refine ⟨⟨⟨hx.le, ?_⟩, ⟨hy.le, ?_⟩⟩, ?_⟩
  · nlinarith
  · nlinarith
  · change a * x + b * y + c < 0
    linarith

/-- The high corner triangle lies in the square and strictly above the strip. -/
lemma highTri_subset {a b c τ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτa : τ ≤ a) (hτb : τ ≤ b) (hτc : τ ≤ max (c + a + b - 1) 0) :
    highTri a b τ ⊆ unitSq ∩ {p | 1 < a * p.1 + b * p.2 + c} := by
  rintro ⟨x, y⟩ hp
  obtain ⟨hx, hy, hax, hs⟩ := mem_lowTri ha hb hp
  have hpos : 0 < τ := by nlinarith
  have hc : τ ≤ c + a + b - 1 := by
    rcases le_max_iff.1 hτc with h | h
    · exact h
    · linarith
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · nlinarith
  · linarith
  · nlinarith
  · linarith
  · change 1 < a * x + b * y + c
    nlinarith

/-! ### Area bound -/

/-- Strip plus the two disjoint corner triangles fit in the unit square. -/
lemma volume_cubeStrip_add_tri_le {a b c τ₁ τ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁a : τ₁ ≤ a) (h₁b : τ₁ ≤ b) (h₁c : τ₁ ≤ max (-c) 0)
    (h₂a : τ₂ ≤ a) (h₂b : τ₂ ≤ b) (h₂c : τ₂ ≤ max (c + a + b - 1) 0) :
    volume (cubeStrip a b c) + volume (lowTri a b τ₁) + volume (highTri a b τ₂) ≤ 1 := by
  have hL := lowTri_subset (c := c) ha hb h₁a h₁b h₁c
  have hH := highTri_subset (c := c) ha hb h₂a h₂b h₂c
  have d1 : Disjoint (cubeStrip a b c) (lowTri a b τ₁) := by
    refine Set.disjoint_left.2 fun p hp hq => ?_
    have := (hL hq).2
    simp only [mem_ofPred_eq] at this
    linarith [hp.2.2.1]
  have d2 : Disjoint (cubeStrip a b c ∪ lowTri a b τ₁) (highTri a b τ₂) := by
    refine Set.disjoint_left.2 fun p hp hq => ?_
    have h2 := (hH hq).2
    simp only [mem_ofPred_eq] at h2
    rcases hp with hp | hp
    · linarith [hp.2.2.2]
    · have := (hL hp).2
      simp only [mem_ofPred_eq] at this
      linarith
  rw [← measure_union d1 (measurableSet_lowTri a b τ₁),
    ← measure_union d2 (measurableSet_highTri a b τ₂), ← volume_unitSq]
  refine measure_mono (union_subset (union_subset (cubeStrip_subset_unitSq a b c) ?_) ?_)
  · exact fun p hp => (hL hp).1
  · exact fun p hp => (hH hp).1

/-- The real inequality behind the bound: `(1+s)(4ab - (s-1)²) ≤ 9ab` for `s = a + b`. -/
lemma strip_area_algebra {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : 1 < a + b) :
    (1 + a + b) * (4 * (a * b) - (a + b - 1) ^ 2) ≤ 9 * (a * b) := by
  have hab : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  rcases le_or_gt (4 * (a + b) - 5) 0 with hs | hs
  · nlinarith [sq_nonneg (a + b - 1), mul_pos ha hb]
  · nlinarith [sq_nonneg (a + b - 2), mul_le_mul_of_nonneg_left hab hs.le]

/-- The two clipped triangle sizes together cover the overlap `a + b - 1`. -/
lemma tri_sizes_sum_ge {a b c : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (h1 : 1 < a + b) :
    a + b - 1 ≤ min (max (-c) 0) (min a b) + min (max (c + a + b - 1) 0) (min a b) := by
  have hm : a + b - 1 ≤ min a b := le_min (by linarith) (by linarith)
  rcases le_total (max (-c) 0) (min a b) with h₁ | h₁ <;>
  rcases le_total (max (c + a + b - 1) 0) (min a b) with h₂ | h₂ <;>
  simp only [min_eq_left, min_eq_right, h₁, h₂] <;>
  first
  | (have := le_max_left (-c) 0; have := le_max_left (c + a + b - 1) 0; linarith)
  | (have := le_max_right (-c) 0; have := le_max_right (c + a + b - 1) 0; linarith)

/-- The bound for nonnegative slopes with `a + b > 1`. -/
lemma cubeStrip_bound_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (h1 : 1 < a + b) :
    (1 + a + b) * (volume (cubeStrip a b c)).toReal ≤ 9 / 4 := by
  set m := min a b
  set τ₁ := min (max (-c) 0) m
  set τ₂ := min (max (c + a + b - 1) 0) m
  have hτ₁ : 0 ≤ τ₁ := le_min (le_max_right _ _) (le_min ha.le hb.le)
  have hτ₂ : 0 ≤ τ₂ := le_min (le_max_right _ _) (le_min ha.le hb.le)
  have key := volume_cubeStrip_add_tri_le (c := c) (τ₁ := τ₁) (τ₂ := τ₂) ha hb
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    (min_le_left _ _)
  rw [volume_highTri, volume_lowTri a b τ₁ ha hb hτ₁, volume_lowTri a b τ₂ ha hb hτ₂] at key
  have hS := volume_cubeStrip_ne_top a b c
  have hreal : (volume (cubeStrip a b c)).toReal + τ₁ ^ 2 / (2 * a * b) +
      τ₂ ^ 2 / (2 * a * b) ≤ 1 := by
    have h := (ENNReal.toReal_le_toReal (by
      exact ne_top_of_le_ne_top ENNReal.one_ne_top key) ENNReal.one_ne_top).2 key
    rwa [ENNReal.toReal_add (by simp [hS]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hS ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at h
  have hsum := tri_sizes_sum_ge (c := c) ha1 hb1 h1
  have hsq : (a + b - 1) ^ 2 ≤ 2 * (τ₁ ^ 2 + τ₂ ^ 2) := by
    nlinarith [sq_nonneg (τ₁ - τ₂)]
  have hab : 0 < a * b := mul_pos ha hb
  have hV : (volume (cubeStrip a b c)).toReal ≤ 1 - (a + b - 1) ^ 2 / (4 * (a * b)) := by
    have e : τ₁ ^ 2 / (2 * a * b) + τ₂ ^ 2 / (2 * a * b) =
        (τ₁ ^ 2 + τ₂ ^ 2) / (2 * (a * b)) := by
      field_simp
    have h4 : (a + b - 1) ^ 2 / (4 * (a * b)) ≤ (τ₁ ^ 2 + τ₂ ^ 2) / (2 * (a * b)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have halg := strip_area_algebra ha hb h1
  have h1ab : 0 ≤ 1 + a + b := by linarith
  calc (1 + a + b) * (volume (cubeStrip a b c)).toReal
      ≤ (1 + a + b) * (1 - (a + b - 1) ^ 2 / (4 * (a * b))) :=
        mul_le_mul_of_nonneg_left hV h1ab
    _ = (1 + a + b) * (4 * (a * b) - (a + b - 1) ^ 2) / (4 * (a * b)) := by
        field_simp
    _ ≤ 9 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith

/-- The bound for nonnegative slopes. -/
lemma cubeStrip_bound_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1)
    (hb1 : b ≤ 1) : (1 + a + b) * (volume (cubeStrip a b c)).toReal ≤ 9 / 4 := by
  rcases le_or_gt (a + b) 1 with h1 | h1
  · have hV : (volume (cubeStrip a b c)).toReal ≤ 1 := by
      have := (ENNReal.toReal_le_toReal (volume_cubeStrip_ne_top a b c)
        ENNReal.one_ne_top).2 (volume_cubeStrip_le_one a b c)
      simpa using this
    have h0 : 0 ≤ (volume (cubeStrip a b c)).toReal := ENNReal.toReal_nonneg
    nlinarith
  · have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    exact cubeStrip_bound_pos ha' hb' ha1 hb1 h1

/-- **Cube-section projection inequality.** For `|a|, |b| ≤ 1` and any `c`,
`(1 + |a| + |b|) · λ{(x, y) ∈ [0,1]² : 0 ≤ a x + b y + c ≤ 1} ≤ 9 / 4`. -/
theorem cubeStrip_projection_sum_le {a b : ℝ} (c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (1 + |a| + |b|) * (volume (cubeStrip a b c)).toReal ≤ 9 / 4 := by
  obtain ⟨c', hc'⟩ := exists_volume_cubeStrip_abs a b c
  rw [hc']
  exact cubeStrip_bound_nonneg (abs_nonneg a) (abs_nonneg b) ha hb

end CubeSection
