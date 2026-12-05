/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CubeSectionProjection

/-!
# A non-uniform (non-planar) calibration inequality in `ℓ^∞_3`

The `16π²/27` bound rests on the **uniform** cube-section inequality
`(1 + |a| + |b|) · λ(cubeStrip a b c) ≤ 9/4` (`CubeSection.cubeStrip_projection_sum_le`): for a
plane section of the unit cube, the three coordinate projections have total area `≤ 9/4`.
In `ℓ^∞_3` units this is the comass of `ω₀ = dx₁∧dx₂ + dx₂∧dx₃ + dx₃∧dx₁` measured by unsigned
projections.

`scripts/discover_nonplanar_calibration.py` searches **position-dependent** pair calibrations
`ω = Σ_{u<v} w_uv(y_u, y_v) dy_u ∧ dy_v`. Every such form is closed, and for `w ≥ 0` the
unoriented covering argument of `NAnchorBound` applies to it. At each point the weight vector
must lie in the body `K = {w ≥ 0 : Σ_k w_k λ(π_k S) ≤ μH[2](S) for flat pieces S}`. Weights that
only use the two inequalities already in the library, the single projection
`λ(π_k S) ≤ μH[2](S)` and the uniform `9/4` bound, form the convex hull
`H = conv{0, e₁, e₂, e₃, (4/9)(1,1,1)}`. On `H` the LP gains nothing over `16π²/27`. The numerical
gain (`n = 3`: `5.950` at grid `8`; `n = 7`: `6.606 > 2π²/3`, both numerical) comes from weight
vectors of `K` outside `H`.

This module proves the first such inequality exactly. For the weights `(2, 2, 1)`:

* `weighted_strip_le`: a reusable reduction. A weighted strip bound follows from one
  polynomial inequality on the triangle-corrected area `1 - (a + b - 1)²/(4ab)`.
* `strip_two_two_one`, `strip_two_one_two`, `strip_one_two_two`: in each of the three
  orientations (which coordinate the plane is a graph over), the weighted projection sum is
  `≤ 4`. The polynomial steps have explicit Handelman certificates (found by LP), for example
  `16ab - (2 + 2a + b)(4ab - s²) = 2a(1-a)² + b²s + b(1-a)s + 2(1-a)²(1-b)` with
  `s = a + b - 1`.
* `strip_two_two_one_eq`: the bound `4` is attained by the diagonal plane `z = x`, so it is
  sharp.
* `not_mem_hull`: `(1/2, 1/2, 1/4) = (2,2,1)/4` is **not** dominated by any point of `H`. So
  the inequality is genuinely new information: no combination of the single-projection and
  uniform `9/4` bounds implies it.

**What is not formalized.** Turning these pointwise bounds into a filling bound needs a weighted
version of the nearly-linear piece argument (`LinearImageProjection` … `LipschitzSixteenPiSq`)
and a partition of the filling by the position of its anchor image. The `6.606` value for
`n = 7` is numerical evidence only (comass checked on finitely many planes and points).
-/

open MeasureTheory Set

@[expose] public section

noncomputable section

namespace NonPlanarCalibration

open CubeSection

/-! ### Triangle-corrected strip area -/

/-- For `a, b ∈ (0, 1]` with `a + b > 1`, two corner triangles of total area
`≥ (a + b - 1)² / (4ab)` lie outside the strip. -/
theorem volume_cubeStrip_le_tri {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1)
    (hb1 : b ≤ 1) (h1 : 1 < a + b) :
    (volume (cubeStrip a b c)).toReal ≤ 1 - (a + b - 1) ^ 2 / (4 * (a * b)) := by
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
  have e : τ₁ ^ 2 / (2 * a * b) + τ₂ ^ 2 / (2 * a * b) =
      (τ₁ ^ 2 + τ₂ ^ 2) / (2 * (a * b)) := by
    field_simp
  have h4 : (a + b - 1) ^ 2 / (4 * (a * b)) ≤ (τ₁ ^ 2 + τ₂ ^ 2) / (2 * (a * b)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

theorem toReal_volume_cubeStrip_le_one (a b c : ℝ) : (volume (cubeStrip a b c)).toReal ≤ 1 := by
  have := (ENNReal.toReal_le_toReal (volume_cubeStrip_ne_top a b c)
    ENNReal.one_ne_top).2 (volume_cubeStrip_le_one a b c)
  simpa using this

/-! ### A reusable weighted reduction -/

/-- **Weighted strip bound from one polynomial inequality.** For nonnegative weights
`r, p, q`, if `r + p x + q y ≤ C` on the small-slope region `x + y ≤ 1` and
`(r + p x + q y)(4xy - (x + y - 1)²) ≤ 4 C x y` on the large-slope region, then
`(r + p|a| + q|b|) · λ(cubeStrip a b c) ≤ C`. -/
theorem weighted_strip_le {r p q C : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hlin : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ 1 → y ≤ 1 → x + y ≤ 1 → r + p * x + q * y ≤ C)
    (halg : ∀ x y : ℝ, 0 < x → 0 < y → x ≤ 1 → y ≤ 1 → 1 < x + y →
      (r + p * x + q * y) * (4 * (x * y) - (x + y - 1) ^ 2) ≤ 4 * C * (x * y))
    (hr : 0 ≤ r) {a b : ℝ} (c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (r + p * |a| + q * |b|) * (volume (cubeStrip a b c)).toReal ≤ C := by
  obtain ⟨c', hc'⟩ := exists_volume_cubeStrip_abs a b c
  rw [hc']
  set x := |a|
  set y := |b|
  have hx : 0 ≤ x := abs_nonneg a
  have hy : 0 ≤ y := abs_nonneg b
  have hV0 : 0 ≤ (volume (cubeStrip x y c')).toReal := ENNReal.toReal_nonneg
  have hw : 0 ≤ r + p * x + q * y := by positivity
  rcases le_or_gt (x + y) 1 with h1 | h1
  · have hV := toReal_volume_cubeStrip_le_one x y c'
    have hC := hlin x y hx hy ha hb h1
    calc (r + p * x + q * y) * (volume (cubeStrip x y c')).toReal
        ≤ (r + p * x + q * y) * 1 := mul_le_mul_of_nonneg_left hV hw
      _ ≤ C := by linarith
  · have hx' : 0 < x := by
      by_contra h
      push Not at h
      linarith [le_antisymm h hx]
    have hy' : 0 < y := by
      by_contra h
      push Not at h
      linarith [le_antisymm h hy]
    have hxy : 0 < x * y := mul_pos hx' hy'
    have hV := volume_cubeStrip_le_tri (c := c') hx' hy' ha hb h1
    have hA := halg x y hx' hy' ha hb h1
    calc (r + p * x + q * y) * (volume (cubeStrip x y c')).toReal
        ≤ (r + p * x + q * y) * (1 - (x + y - 1) ^ 2 / (4 * (x * y))) :=
          mul_le_mul_of_nonneg_left hV hw
      _ = (r + p * x + q * y) * (4 * (x * y) - (x + y - 1) ^ 2) / (4 * (x * y)) := by
          field_simp
      _ ≤ C := by
          rw [div_le_iff₀ (by positivity)]
          linarith

/-! ### The weights `(2, 2, 1)` in all three orientations -/

/-- Handelman certificate: `16xy - (2 + 2x + y)(4xy - s²) = 2x(1-x)² + y²s + y(1-x)s +
2(1-x)²(1-y)`, `s = x + y - 1`. -/
theorem alg_two_two_one (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hx1 : x ≤ 1) (hy1 : y ≤ 1)
    (h1 : 1 < x + y) :
    (2 + 2 * x + 1 * y) * (4 * (x * y) - (x + y - 1) ^ 2) ≤ 4 * 4 * (x * y) := by
  have t1 : 0 ≤ x * (1 - x) * (1 - x) :=
    mul_nonneg (mul_nonneg hx.le (by linarith)) (by linarith)
  have t2 : 0 ≤ y * y * (x + y - 1) := mul_nonneg (mul_nonneg hy.le hy.le) (by linarith)
  have t3 : 0 ≤ y * (1 - x) * (x + y - 1) :=
    mul_nonneg (mul_nonneg hy.le (by linarith)) (by linarith)
  have t4 : 0 ≤ (1 - x) * (1 - x) * (1 - y) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  nlinarith

/-- Handelman certificate: `16xy - (1 + 2x + 2y)(4xy - s²) = xy + xy(1-y) + 2x(1-x)² +
y(1-x)s + 2y(1-y)² + (1-x)²(1-y)`. -/
theorem alg_one_two_two (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hx1 : x ≤ 1) (hy1 : y ≤ 1)
    (h1 : 1 < x + y) :
    (1 + 2 * x + 2 * y) * (4 * (x * y) - (x + y - 1) ^ 2) ≤ 4 * 4 * (x * y) := by
  have t0 : 0 ≤ x * y := mul_nonneg hx.le hy.le
  have t1 : 0 ≤ x * y * (1 - y) := mul_nonneg t0 (by linarith)
  have t2 : 0 ≤ x * (1 - x) * (1 - x) :=
    mul_nonneg (mul_nonneg hx.le (by linarith)) (by linarith)
  have t3 : 0 ≤ y * (1 - x) * (x + y - 1) :=
    mul_nonneg (mul_nonneg hy.le (by linarith)) (by linarith)
  have t4 : 0 ≤ y * (1 - y) * (1 - y) :=
    mul_nonneg (mul_nonneg hy.le (by linarith)) (by linarith)
  have t5 : 0 ≤ (1 - x) * (1 - x) * (1 - y) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  nlinarith

/-- Weight `2` on the graph coordinate, `2` on the first slope, `1` on the second. -/
theorem strip_two_two_one {a b : ℝ} (c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (2 + 2 * |a| + 1 * |b|) * (volume (cubeStrip a b c)).toReal ≤ 4 :=
  weighted_strip_le (by norm_num) (by norm_num)
    (fun x y _ _ hx1 _ hxy => by linarith) alg_two_two_one (by norm_num) c ha hb

/-- Weight `2` on the graph coordinate, `1` on the first slope, `2` on the second. -/
theorem strip_two_one_two {a b : ℝ} (c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (2 + 1 * |a| + 2 * |b|) * (volume (cubeStrip a b c)).toReal ≤ 4 := by
  refine weighted_strip_le (by norm_num) (by norm_num)
    (fun x y _ _ _ hy1 hxy => by linarith) (fun x y hx hy hx1 hy1 h1 => ?_) (by norm_num) c ha hb
  have h := alg_two_two_one y x hy hx hy1 hx1 (by linarith)
  have e1 : (2 + 1 * x + 2 * y) = (2 + 2 * y + 1 * x) := by ring
  have e2 : 4 * (x * y) - (x + y - 1) ^ 2 = 4 * (y * x) - (y + x - 1) ^ 2 := by ring
  rw [e1, e2, mul_comm x y]
  exact h

/-- Weight `1` on the graph coordinate, `2` on both slopes. -/
theorem strip_one_two_two {a b : ℝ} (c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (1 + 2 * |a| + 2 * |b|) * (volume (cubeStrip a b c)).toReal ≤ 4 :=
  weighted_strip_le (by norm_num) (by norm_num)
    (fun x y _ _ _ _ hxy => by linarith) alg_one_two_two (by norm_num) c ha hb

/-- **Sharpness.** The diagonal plane `z = x` (`a = 1, b = 0, c = 0`) attains `4`. -/
theorem strip_two_two_one_eq :
    (2 + 2 * |(1 : ℝ)| + 1 * |(0 : ℝ)|) * (volume (cubeStrip 1 0 0)).toReal = 4 := by
  have hset : cubeStrip 1 0 0 = unitSq := by
    ext p
    simp only [cubeStrip, unitSq, mem_ofPred_eq, mem_prod, mem_Icc]
    constructor
    · rintro ⟨h1, h2, -, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, by linarith [h1.1], by linarith [h1.2]⟩
  rw [hset, volume_unitSq]
  norm_num

/-! ### The inequality is not a consequence of the uniform bound -/

/-- **`(2, 2, 1)/4` lies outside the hull `H`.** No convex combination of the single-projection
weights `e₁, e₂, e₃` and the uniform weight `(4/9)(1, 1, 1)` dominates `(1/2, 1/2, 1/4)`. So
`strip_two_two_one` and its companions are not implied by `λ(π_k S) ≤ μH[2](S)` and the
`9/4` inequality. -/
theorem not_mem_hull :
    ¬ ∃ α₁ α₂ α₃ β : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ 0 ≤ β ∧ α₁ + α₂ + α₃ + β ≤ 1 ∧
      1 / 2 ≤ α₁ + 4 / 9 * β ∧ 1 / 2 ≤ α₂ + 4 / 9 * β ∧ 1 / 4 ≤ α₃ + 4 / 9 * β := by
  rintro ⟨α₁, α₂, α₃, β, h1, h2, h3, h4, hs, e1, e2, e3⟩
  linarith

end NonPlanarCalibration
