/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PlanarProjectionBound

/-!
# Linear images and coordinate-pair projections

This is step (b) of the rectifiable `16π²/27` route (`plans/sixteen_pi_sq_27.md`), stated for
linear images. `PlanarProjectionBound` proves the same inequality in terms of a plane's normal.

Let `A : ℝ³ˣ²` define the linear map `L = toLin' A : ℝ² → ℝ³`. Let `π_ij : ℝ³ → ℝ²` be the
coordinate-pair projections and `m_ij = det (π_ij ∘ L)` the `2 × 2` minors of `A`. Then:

* `volume_pairProj_image`: `λ(π_ij (L B)) = |m_ij| · λ(B)`.
* `sum_abs_minor_mul_volume_le`: if every coordinate of `L u - L v` is at most `d` for
  `u, v ∈ B`, then `(|m₀₁| + |m₀₂| + |m₁₂|) · λ(B) ≤ (9/4) d²`.
* `sum_volume_pairProj_image_le_diam`: `Σ_ij λ(π_ij (L B)) ≤ (9/4) · diam(L B)²` for the sup
  metric, which is the form used in step (d).

**Proof.** Let `m_ij` be the minor of largest absolute value, and `k` the remaining index. Cramer's
rule gives `x_k = a x_i + b x_j` on the image, with `|a|, |b| ≤ 1`. The set `E = π_ij (L B)` has
oscillation at most `d` in `x_i`, `x_j` and `a x_i + b x_j`. So it lies in a translate of
`d • cubeStrip a b c`, and `cubeStrip_projection_sum_le` gives `(1 + |a| + |b|) λ(E) ≤ (9/4) d²`.
Finally `(1 + |a| + |b|) |m_ij| = |m₀₁| + |m₀₂| + |m₁₂|`.
-/

open MeasureTheory Set CubeSection
open scoped Pointwise Matrix

@[expose] public section

noncomputable section

namespace LinearImageProjection

/-- The coordinate-pair projection `x ↦ (x i, x j)` from `ℝ³` to `ℝ²`. -/
def pairProj (i j : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi fun k => LinearMap.proj (![i, j] k)

/-- The `2 × 2` minor of `A` on rows `i, j`, i.e. `det (π_ij ∘ toLin' A)`. -/
def minor (A : Matrix (Fin 3) (Fin 2) ℝ) (i j : Fin 3) : ℝ :=
  (A.submatrix ![i, j] id).det

theorem minor_eq (A : Matrix (Fin 3) (Fin 2) ℝ) (i j : Fin 3) :
    minor A i j = A i 0 * A j 1 - A i 1 * A j 0 := by
  rw [minor, Matrix.det_fin_two]
  rfl

theorem pairProj_toLin' (A : Matrix (Fin 3) (Fin 2) ℝ) (i j : Fin 3) (u : Fin 2 → ℝ) :
    pairProj i j (Matrix.toLin' A u) = Matrix.toLin' (A.submatrix ![i, j] id) u := by
  ext k
  fin_cases k <;> rfl

/-- **Area formula for linear images.** `λ(π_ij (L B)) = |det (π_ij ∘ L)| · λ(B)`. -/
theorem volume_pairProj_image (A : Matrix (Fin 3) (Fin 2) ℝ) (i j : Fin 3)
    (B : Set (Fin 2 → ℝ)) :
    volume (pairProj i j '' (Matrix.toLin' A '' B)) =
      ENNReal.ofReal |minor A i j| * volume B := by
  have hf : (fun u => pairProj i j (Matrix.toLin' A u)) =
      Matrix.toLin' (A.submatrix ![i, j] id) := funext (pairProj_toLin' A i j)
  rw [image_image, hf, Measure.addHaar_image_linearMap, LinearMap.det_toLin', minor]

/-- Cramer's rule: the image of `A` lies in the plane with normal `(m₁₂, -m₀₂, m₀₁)`. -/
theorem minor_cramer (A : Matrix (Fin 3) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    minor A 0 1 * (A *ᵥ u) 2 - minor A 0 2 * (A *ᵥ u) 1 + minor A 1 2 * (A *ᵥ u) 0 = 0 := by
  simp only [minor_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- A number in `[0, d]` rescales into `[0, 1]`. -/
theorem inv_mul_mem_Icc {t d : ℝ} (hd : 0 < d) (h0 : 0 ≤ t) (h1 : t ≤ d) :
    d⁻¹ * t ∈ Icc (0 : ℝ) 1 := by
  exact ⟨mul_nonneg (inv_nonneg.2 hd.le) h0, by rw [inv_mul_le_iff₀ hd]; linarith⟩

/-- If `f` oscillates by at most `d` on a nonempty set, its values lie in some `[m, m + d]`
(take `m` to be the infimum). -/
theorem exists_forall_mem_Icc_of_osc {ι : Type*} {s : Set ι} {f : ι → ℝ} {d : ℝ}
    (hs : s.Nonempty) (h : ∀ p ∈ s, ∀ q ∈ s, f p - f q ≤ d) :
    ∃ m, ∀ p ∈ s, m ≤ f p ∧ f p - m ≤ d := by
  obtain ⟨p0, hp0⟩ := hs
  have hbdd : BddBelow (f '' s) := ⟨f p0 - d, by
    rintro _ ⟨q, hq, rfl⟩
    linarith [h p0 hp0 q hq]⟩
  refine ⟨sInf (f '' s), fun p hp => ⟨csInf_le hbdd ⟨p, hp, rfl⟩, ?_⟩⟩
  have : f p - d ≤ sInf (f '' s) := le_csInf ⟨f p0, p0, hp0, rfl⟩ (by
    rintro _ ⟨q, hq, rfl⟩
    linarith [h p hp q hq])
  linarith

/-- The strip of `CubeSectionProjection`, transported to `Fin 2 → ℝ`. -/
def cubeStrip2 (a b c : ℝ) : Set (Fin 2 → ℝ) :=
  MeasurableEquiv.finTwoArrow ⁻¹' cubeStrip a b c

theorem mem_cubeStrip2 {a b c : ℝ} {z : Fin 2 → ℝ} :
    z ∈ cubeStrip2 a b c ↔ z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1 ∧
      0 ≤ a * z 0 + b * z 1 + c ∧ a * z 0 + b * z 1 + c ≤ 1 := by
  simp [cubeStrip2, cubeStrip]

theorem volume_cubeStrip2 (a b c : ℝ) :
    volume (cubeStrip2 a b c) = volume (cubeStrip a b c) := by
  exact (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv _

theorem cubeStrip2_bound {a b : ℝ} (c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ENNReal.ofReal (1 + |a| + |b|) * volume (cubeStrip2 a b c) ≤ ENNReal.ofReal (9 / 4) := by
  rw [volume_cubeStrip2, ← ENNReal.ofReal_toReal (volume_cubeStrip_ne_top a b c),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (cubeStrip_projection_sum_le c ha hb)

/-- A set with oscillation at most `d > 0` in `z₀`, `z₁` and `a z₀ + b z₁` lies in a translate
of `d • cubeStrip2 a b c`. -/
theorem subset_preimage_smul_cubeStrip2 {a b d : ℝ} (hd : 0 < d) {E : Set (Fin 2 → ℝ)}
    (hE : E.Nonempty) (h0 : ∀ p ∈ E, ∀ q ∈ E, p 0 - q 0 ≤ d)
    (h1 : ∀ p ∈ E, ∀ q ∈ E, p 1 - q 1 ≤ d)
    (h2 : ∀ p ∈ E, ∀ q ∈ E, (a * p 0 + b * p 1) - (a * q 0 + b * q 1) ≤ d) :
    ∃ v : Fin 2 → ℝ, ∃ c : ℝ, E ⊆ (fun z => v + z) ⁻¹' (d • cubeStrip2 a b c) := by
  obtain ⟨x0, hx⟩ := exists_forall_mem_Icc_of_osc (f := fun p : Fin 2 → ℝ => p 0) hE h0
  obtain ⟨y0, hy⟩ := exists_forall_mem_Icc_of_osc (f := fun p : Fin 2 → ℝ => p 1) hE h1
  obtain ⟨w0, hw⟩ := exists_forall_mem_Icc_of_osc
    (f := fun p : Fin 2 → ℝ => a * p 0 + b * p 1) hE h2
  refine ⟨![-x0, -y0], (a * x0 + b * y0 - w0) / d, fun p hp => ?_⟩
  obtain ⟨hx1, hx2⟩ := hx p hp
  obtain ⟨hy1, hy2⟩ := hy p hp
  obtain ⟨hw1, hw2⟩ := hw p hp
  rw [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ hd.ne', mem_cubeStrip2]
  have e0 : (d⁻¹ • (![-x0, -y0] + p)) 0 = d⁻¹ * (p 0 - x0) := by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero]
    ring
  have e1 : (d⁻¹ • (![-x0, -y0] + p)) 1 = d⁻¹ * (p 1 - y0) := by
    change d⁻¹ * (-y0 + p 1) = d⁻¹ * (p 1 - y0)
    ring
  rw [e0, e1]
  have e : a * (d⁻¹ * (p 0 - x0)) + b * (d⁻¹ * (p 1 - y0)) + (a * x0 + b * y0 - w0) / d =
      d⁻¹ * (a * p 0 + b * p 1 - w0) := by
    ring
  rw [e]
  have hi := inv_mul_mem_Icc hd (by linarith : 0 ≤ a * p 0 + b * p 1 - w0) (by linarith)
  exact ⟨inv_mul_mem_Icc hd (by linarith) (by linarith),
    inv_mul_mem_Icc hd (by linarith) (by linarith), hi.1, hi.2⟩

/-- **Oscillation form of the cube-section bound.** -/
theorem volume_mul_le_of_osc {a b d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hd : 0 ≤ d)
    {E : Set (Fin 2 → ℝ)} (h0 : ∀ p ∈ E, ∀ q ∈ E, p 0 - q 0 ≤ d)
    (h1 : ∀ p ∈ E, ∀ q ∈ E, p 1 - q 1 ≤ d)
    (h2 : ∀ p ∈ E, ∀ q ∈ E, (a * p 0 + b * p 1) - (a * q 0 + b * q 1) ≤ d) :
    ENNReal.ofReal (1 + |a| + |b|) * volume E ≤ ENNReal.ofReal (9 / 4 * d ^ 2) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  rcases hd.eq_or_lt with rfl | hd
  · obtain ⟨p0, hp0⟩ := hE
    have hsub : E ⊆ {p0} := fun p hp => mem_singleton_iff.2 (funext fun k => by
      fin_cases k
      · change p 0 = p0 0
        exact le_antisymm (by linarith [h0 p hp p0 hp0]) (by linarith [h0 p0 hp0 p hp])
      · change p 1 = p0 1
        exact le_antisymm (by linarith [h1 p hp p0 hp0]) (by linarith [h1 p0 hp0 p hp]))
    rw [measure_mono_null hsub (measure_singleton p0)]
    simp
  obtain ⟨v, c, hsub⟩ := subset_preimage_smul_cubeStrip2 hd hE h0 h1 h2
  calc ENNReal.ofReal (1 + |a| + |b|) * volume E
      ≤ ENNReal.ofReal (1 + |a| + |b|) * volume (d • cubeStrip2 a b c) := by
        have hE' : volume E ≤ volume (d • cubeStrip2 a b c) :=
          (measure_mono hsub).trans_eq (measure_preimage_add volume v _)
        gcongr
    _ = ENNReal.ofReal (d ^ 2) *
          (ENNReal.ofReal (1 + |a| + |b|) * volume (cubeStrip2 a b c)) := by
        rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_nonneg (sq_nonneg d)]
        ring
    _ ≤ ENNReal.ofReal (d ^ 2) * ENNReal.ofReal (9 / 4) := by
        gcongr
        exact cubeStrip2_bound c ha hb
    _ = ENNReal.ofReal (9 / 4 * d ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- The bound through one pair projection, given the linear relation `x_k = a x_i + b x_j`. -/
theorem bound_of_relation (A : Matrix (Fin 3) (Fin 2) ℝ) (B : Set (Fin 2 → ℝ)) {d : ℝ}
    (hd : 0 ≤ d) (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d)
    {i j k : Fin 3} {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hrel : ∀ u, (A *ᵥ u) k = a * (A *ᵥ u) i + b * (A *ᵥ u) j) :
    ENNReal.ofReal (1 + |a| + |b|) * (ENNReal.ofReal |minor A i j| * volume B) ≤
      ENNReal.ofReal (9 / 4 * d ^ 2) := by
  rw [← volume_pairProj_image]
  apply volume_mul_le_of_osc ha hb hd
  all_goals rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  · exact hB u hu v hv i
  · exact hB u hu v hv j
  · change a * (A *ᵥ u) i + b * (A *ᵥ u) j - (a * (A *ᵥ v) i + b * (A *ᵥ v) j) ≤ d
    rw [← hrel, ← hrel]
    exact hB u hu v hv k

theorem ofReal_sum_mul_eq {r p q : ℝ} (hr : r ≠ 0) (V : ENNReal) :
    ENNReal.ofReal (|r| + |p| + |q|) * V =
      ENNReal.ofReal (1 + |p / r| + |q / r|) * (ENNReal.ofReal |r| * V) := by
  have hr' : |r| ≠ 0 := abs_ne_zero.2 hr
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [abs_div, abs_div, add_mul, add_mul, one_mul, div_mul_cancel₀ _ hr',
    div_mul_cancel₀ _ hr']

theorem abs_div_le_one {p r : ℝ} (hr : r ≠ 0) (h : |p| ≤ |r|) : |p / r| ≤ 1 := by
  rw [abs_div]
  exact (div_le_one (abs_pos.2 hr)).2 h

/-- The case where `m₀₁` is the largest minor. -/
theorem bound_case01 (A : Matrix (Fin 3) (Fin 2) ℝ) (B : Set (Fin 2 → ℝ)) {d : ℝ}
    (hd : 0 ≤ d) (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d)
    (h02 : |minor A 0 2| ≤ |minor A 0 1|) (h12 : |minor A 1 2| ≤ |minor A 0 1|) :
    ENNReal.ofReal (|minor A 0 1| + |minor A 0 2| + |minor A 1 2|) * volume B ≤
      ENNReal.ofReal (9 / 4 * d ^ 2) := by
  rcases eq_or_ne (minor A 0 1) 0 with h | h
  · have h1 : minor A 0 2 = 0 := by simpa [h] using h02
    have h2 : minor A 1 2 = 0 := by simpa [h] using h12
    simp [h, h1, h2]
  have e : |minor A 0 1| + |minor A 0 2| + |minor A 1 2| =
      |minor A 0 1| + |-minor A 1 2| + |minor A 0 2| := by rw [abs_neg]; ring
  rw [e, ofReal_sum_mul_eq h]
  refine bound_of_relation A B hd hB (i := 0) (j := 1) (k := 2)
    (abs_div_le_one h (by rwa [abs_neg])) (abs_div_le_one h h02) fun u => ?_
  have hc := minor_cramer A u
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  linear_combination hc

/-- The case where `m₀₂` is the largest minor. -/
theorem bound_case02 (A : Matrix (Fin 3) (Fin 2) ℝ) (B : Set (Fin 2 → ℝ)) {d : ℝ}
    (hd : 0 ≤ d) (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d)
    (h01 : |minor A 0 1| ≤ |minor A 0 2|) (h12 : |minor A 1 2| ≤ |minor A 0 2|) :
    ENNReal.ofReal (|minor A 0 1| + |minor A 0 2| + |minor A 1 2|) * volume B ≤
      ENNReal.ofReal (9 / 4 * d ^ 2) := by
  rcases eq_or_ne (minor A 0 2) 0 with h | h
  · have h1 : minor A 0 1 = 0 := by simpa [h] using h01
    have h2 : minor A 1 2 = 0 := by simpa [h] using h12
    simp [h, h1, h2]
  have e : |minor A 0 1| + |minor A 0 2| + |minor A 1 2| =
      |minor A 0 2| + |minor A 1 2| + |minor A 0 1| := by ring
  rw [e, ofReal_sum_mul_eq h]
  refine bound_of_relation A B hd hB (i := 0) (j := 2) (k := 1)
    (abs_div_le_one h h12) (abs_div_le_one h h01) fun u => ?_
  have hc := minor_cramer A u
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  linear_combination -1 * hc

/-- The case where `m₁₂` is the largest minor. -/
theorem bound_case12 (A : Matrix (Fin 3) (Fin 2) ℝ) (B : Set (Fin 2 → ℝ)) {d : ℝ}
    (hd : 0 ≤ d) (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d)
    (h01 : |minor A 0 1| ≤ |minor A 1 2|) (h02 : |minor A 0 2| ≤ |minor A 1 2|) :
    ENNReal.ofReal (|minor A 0 1| + |minor A 0 2| + |minor A 1 2|) * volume B ≤
      ENNReal.ofReal (9 / 4 * d ^ 2) := by
  rcases eq_or_ne (minor A 1 2) 0 with h | h
  · have h1 : minor A 0 1 = 0 := by simpa [h] using h01
    have h2 : minor A 0 2 = 0 := by simpa [h] using h02
    simp [h, h1, h2]
  have e : |minor A 0 1| + |minor A 0 2| + |minor A 1 2| =
      |minor A 1 2| + |minor A 0 2| + |-minor A 0 1| := by rw [abs_neg]; ring
  rw [e, ofReal_sum_mul_eq h]
  refine bound_of_relation A B hd hB (i := 1) (j := 2) (k := 0)
    (abs_div_le_one h h02) (abs_div_le_one h (by rwa [abs_neg])) fun u => ?_
  have hc := minor_cramer A u
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  linear_combination hc

/-- **Step (b), minor form.** `(|m₀₁| + |m₀₂| + |m₁₂|) · λ(B) ≤ (9/4) d²`. -/
theorem sum_abs_minor_mul_volume_le (A : Matrix (Fin 3) (Fin 2) ℝ) (B : Set (Fin 2 → ℝ))
    {d : ℝ} (hd : 0 ≤ d) (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d) :
    ENNReal.ofReal (|minor A 0 1| + |minor A 0 2| + |minor A 1 2|) * volume B ≤
      ENNReal.ofReal (9 / 4 * d ^ 2) := by
  rcases le_total |minor A 0 2| |minor A 0 1| with h02 | h02
  · rcases le_total |minor A 1 2| |minor A 0 1| with h12 | h12
    · exact bound_case01 A B hd hB h02 h12
    · exact bound_case12 A B hd hB h12 (h02.trans h12)
  · rcases le_total |minor A 1 2| |minor A 0 2| with h12 | h12
    · exact bound_case02 A B hd hB h02 h12
    · exact bound_case12 A B hd hB (h02.trans h12) h12

/-- **Step (b), projection form.** `Σ_ij λ(π_ij (L B)) ≤ (9/4) d²`. -/
theorem sum_volume_pairProj_image_le (A : Matrix (Fin 3) (Fin 2) ℝ) (B : Set (Fin 2 → ℝ))
    {d : ℝ} (hd : 0 ≤ d) (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d) :
    volume (pairProj 0 1 '' (Matrix.toLin' A '' B)) +
        volume (pairProj 0 2 '' (Matrix.toLin' A '' B)) +
        volume (pairProj 1 2 '' (Matrix.toLin' A '' B)) ≤
      ENNReal.ofReal (9 / 4 * d ^ 2) := by
  simp only [volume_pairProj_image]
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact sum_abs_minor_mul_volume_le A B hd hB

/-- **Step (b), diameter form.** For the sup metric on `ℝ³`,
`Σ_ij λ(π_ij (L B)) ≤ (9/4) · diam(L B)²`. -/
theorem sum_volume_pairProj_image_le_diam (A : Matrix (Fin 3) (Fin 2) ℝ)
    (B : Set (Fin 2 → ℝ)) (hbdd : Bornology.IsBounded (Matrix.toLin' A '' B)) :
    volume (pairProj 0 1 '' (Matrix.toLin' A '' B)) +
        volume (pairProj 0 2 '' (Matrix.toLin' A '' B)) +
        volume (pairProj 1 2 '' (Matrix.toLin' A '' B)) ≤
      ENNReal.ofReal (9 / 4 * Metric.diam (Matrix.toLin' A '' B) ^ 2) := by
  refine sum_volume_pairProj_image_le A B Metric.diam_nonneg fun u hu v hv k => ?_
  have h := Metric.dist_le_diam_of_mem hbdd (mem_image_of_mem (Matrix.toLin' A) hu)
    (mem_image_of_mem (Matrix.toLin' A) hv)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at h
  calc (A *ᵥ u) k - (A *ᵥ v) k ≤ dist ((A *ᵥ u) k) ((A *ᵥ v) k) := by
        rw [Real.dist_eq]; exact le_abs_self _
    _ ≤ dist (A *ᵥ u) (A *ᵥ v) := dist_le_pi_dist _ _ k
    _ ≤ _ := h

end LinearImageProjection
