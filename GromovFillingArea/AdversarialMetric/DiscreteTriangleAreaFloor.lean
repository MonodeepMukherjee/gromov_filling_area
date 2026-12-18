/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Discrete triangle metrics, Heron area, and the hemisphere comparison value

Support for the adversarial piecewise-flat search (`run_7hr_intense_attack.py`). There a filling
is a triangulated surface whose metric is given by edge lengths, and each triangle's area is
computed by Heron's formula.

* `ValidTriangle a b c`: positive edge lengths satisfying the strict triangle inequalities.
* `heronSq_pos`, `heronArea_pos`: a valid triangle has positive area.
* `ValidTriangle.scale`, `heronSq_scale`, `heronArea_scale`: a uniform conformal factor `t > 0`
  keeps a triangle valid and multiplies its area by `t²`.
* `heronArea_equilateral`: `area(a, a, a) = (√3 / 4) a²`.
* `sum_heronArea_nonneg`, `sum_heronArea_pos`: the total area of a triangulation is
  nonnegative, and positive if one triangle is valid.
* `hemisphere_area_profile`: `∫₀^{π/2} 2π sin r dr = 2π`, the comparison value.
-/

@[expose] public section

open Real

namespace GromovFillingArea.AdversarialMetric

/-- Edge lengths of a nondegenerate Euclidean triangle. -/
structure ValidTriangle (a b c : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hab : c < a + b
  hbc : a < b + c
  hca : b < c + a

/-- Heron's formula, squared: `16 A² = (a+b+c)(-a+b+c)(a-b+c)(a+b-c)`. -/
noncomputable def heronSq (a b c : ℝ) : ℝ :=
  (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) / 16

/-- Heron area. -/
noncomputable def heronArea (a b c : ℝ) : ℝ := √(heronSq a b c)

theorem heronSq_pos {a b c : ℝ} (h : ValidTriangle a b c) : 0 < heronSq a b c := by
  have := h.ha; have := h.hb; have := h.hc; have := h.hab; have := h.hbc; have := h.hca
  unfold heronSq
  apply div_pos _ (by norm_num)
  apply mul_pos (mul_pos (mul_pos _ _) _) _ <;> linarith

theorem heronArea_pos {a b c : ℝ} (h : ValidTriangle a b c) : 0 < heronArea a b c :=
  Real.sqrt_pos.2 (heronSq_pos h)

theorem heronArea_nonneg (a b c : ℝ) : 0 ≤ heronArea a b c := Real.sqrt_nonneg _

theorem ValidTriangle.scale {a b c t : ℝ} (h : ValidTriangle a b c) (ht : 0 < t) :
    ValidTriangle (t * a) (t * b) (t * c) where
  ha := mul_pos ht h.ha
  hb := mul_pos ht h.hb
  hc := mul_pos ht h.hc
  hab := by nlinarith [h.hab]
  hbc := by nlinarith [h.hbc]
  hca := by nlinarith [h.hca]

theorem heronSq_scale (a b c t : ℝ) :
    heronSq (t * a) (t * b) (t * c) = t ^ 4 * heronSq a b c := by
  unfold heronSq
  ring

theorem heronArea_scale (a b c : ℝ) {t : ℝ} (_ht : 0 ≤ t) :
    heronArea (t * a) (t * b) (t * c) = t ^ 2 * heronArea a b c := by
  unfold heronArea
  rw [heronSq_scale, show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

theorem heronArea_equilateral {a : ℝ} (_ha : 0 ≤ a) :
    heronArea a a a = √3 / 4 * a ^ 2 := by
  have e : heronSq a a a = (√3 / 4 * a ^ 2) ^ 2 := by
    unfold heronSq
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  unfold heronArea
  rw [e, Real.sqrt_sq (by positivity)]

theorem sum_heronArea_nonneg {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, heronArea (a i) (b i) (c i) :=
  Finset.sum_nonneg fun _ _ => heronArea_nonneg _ _ _

theorem sum_heronArea_pos {ι : Type*} {s : Finset ι} {a b c : ι → ℝ} {j : ι} (hj : j ∈ s)
    (h : ValidTriangle (a j) (b j) (c j)) :
    0 < ∑ i ∈ s, heronArea (a i) (b i) (c i) :=
  lt_of_lt_of_le (heronArea_pos h)
    (Finset.single_le_sum (fun i _ => heronArea_nonneg (a i) (b i) (c i)) hj)

/-- The hemisphere's circle-length profile integrates to `2π`. -/
theorem hemisphere_area_profile : ∫ r in (0 : ℝ)..π / 2, 2 * π * sin r = 2 * π := by
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi_div_two]
  ring

end GromovFillingArea.AdversarialMetric
