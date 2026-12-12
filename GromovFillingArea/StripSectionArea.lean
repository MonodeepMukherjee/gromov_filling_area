/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.LinearImageProjection
public import GromovFillingArea.StripAreaInequality

/-!
# The sharp section-area bound behind the two-orbit projection dual

`StripAreaInequality` proves the algebraic per-plane inequality
`hN N · stripArea(s₁, s₂, s₃) ≤ 1` for the sorted absolute minors `s₁ ≥ s₂ ≥ s₃`.
This module supplies the geometric half: `stripArea` really bounds an area.

Let `A : ℝ³ˣ²` and let `B ⊆ ℝ²` have oscillation at most `d` in every coordinate of `A u`.
Then (`volume_le_stripArea`)

`λ(B) ≤ d² · stripArea(smax m, smid m, smin m)`,  `m = (m₁₂, m₀₂, m₀₁)`,

whenever `A` has rank two. Combined with the algebraic inequality
(`hN_mul_volume_le`): `hN(m₁₂, -m₀₂, m₀₁) · λ(B) ≤ d²`.

**Proof.** Project by the pair of rows with the largest minor `r`. Cramer's rule gives the third
row as `a x_i + b x_j` with `|a|, |b| ≤ 1`, so the image lies in `d • cubeStrip a b c` up to
translation. The corner-triangle argument of `CubeSectionProjection` gives the sharp area
`csArea a b = 1 - (|a| + |b| - 1)₊² / (4|a||b|)` of that strip, and
`|r|⁻¹ · csArea (p/r) (q/r) = stripArea |r| |p| |q|`.
-/

open MeasureTheory Set CubeSection LinearImageProjection StripArea
open scoped Matrix Pointwise

@[expose] public section

noncomputable section

namespace StripSectionArea

/-! ## The sharp strip-in-square area -/

/-- The sharp area bound for the strip `{0 ≤ a x + b y + c ≤ 1}` in the unit square. -/
def csArea (a b : ℝ) : ℝ := 1 - (max (|a| + |b| - 1) 0) ^ 2 / (4 * (|a| * |b|))

/-- The corner-triangle bound for positive slopes with `a + b > 1`. -/
lemma cubeStrip_toReal_le_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1)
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

/-- **Sharp strip area.** `λ{(x,y) ∈ [0,1]² : 0 ≤ a x + b y + c ≤ 1} ≤ csArea a b`. -/
lemma cubeStrip_toReal_le {a b : ℝ} (c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (volume (cubeStrip a b c)).toReal ≤ csArea a b := by
  obtain ⟨c', hc'⟩ := exists_volume_cubeStrip_abs a b c
  rw [hc', csArea]
  rcases le_or_gt (|a| + |b|) 1 with h1 | h1
  · rw [max_eq_right (by linarith)]
    have := (ENNReal.toReal_le_toReal (volume_cubeStrip_ne_top |a| |b| c')
      ENNReal.one_ne_top).2 (volume_cubeStrip_le_one |a| |b| c')
    simpa using this
  · rw [max_eq_left (by linarith)]
    have ha' : 0 < |a| := by linarith [abs_nonneg b]
    have hb' : 0 < |b| := by linarith [abs_nonneg a]
    exact cubeStrip_toReal_le_pos ha' hb' ha hb h1

/-! ## Oscillation form and the relation through one pair projection -/

/-- A set with oscillation `≤ d` in `z₀`, `z₁`, `a z₀ + b z₁` has area `≤ d² · csArea a b`. -/
theorem volume_le_of_osc {a b d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hd : 0 ≤ d)
    {E : Set (Fin 2 → ℝ)} (h0 : ∀ p ∈ E, ∀ q ∈ E, p 0 - q 0 ≤ d)
    (h1 : ∀ p ∈ E, ∀ q ∈ E, p 1 - q 1 ≤ d)
    (h2 : ∀ p ∈ E, ∀ q ∈ E, (a * p 0 + b * p 1) - (a * q 0 + b * q 1) ≤ d) :
    volume E ≤ ENNReal.ofReal (d ^ 2 * csArea a b) := by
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
  calc volume E ≤ volume (d • cubeStrip2 a b c) :=
        (measure_mono hsub).trans_eq (measure_preimage_add volume v _)
    _ = ENNReal.ofReal (d ^ 2) * ENNReal.ofReal (volume (cubeStrip a b c)).toReal := by
        rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_nonneg (sq_nonneg d),
          volume_cubeStrip2, ENNReal.ofReal_toReal (volume_cubeStrip_ne_top a b c)]
    _ ≤ ENNReal.ofReal (d ^ 2) * ENNReal.ofReal (csArea a b) := by
        gcongr
        exact cubeStrip_toReal_le c ha hb
    _ = ENNReal.ofReal (d ^ 2 * csArea a b) := by
        rw [← ENNReal.ofReal_mul (by positivity)]

/-- The sharp bound through one pair projection, given `x_k = a x_i + b x_j`. -/
theorem sharp_of_relation (A : Matrix (Fin 3) (Fin 2) ℝ) (B : Set (Fin 2 → ℝ)) {d : ℝ}
    (hd : 0 ≤ d) (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d)
    {i j k : Fin 3} {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hrel : ∀ u, (A *ᵥ u) k = a * (A *ᵥ u) i + b * (A *ᵥ u) j) :
    ENNReal.ofReal |minor A i j| * volume B ≤ ENNReal.ofReal (d ^ 2 * csArea a b) := by
  rw [← volume_pairProj_image]
  apply volume_le_of_osc ha hb hd
  all_goals rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  · exact hB u hu v hv i
  · exact hB u hu v hv j
  · change a * (A *ᵥ u) i + b * (A *ᵥ u) j - (a * (A *ᵥ v) i + b * (A *ᵥ v) j) ≤ d
    rw [← hrel, ← hrel]
    exact hB u hu v hv k

/-! ## Algebra: rescaling `csArea` into `stripArea` -/

/-- Dividing out the largest minor. -/
lemma ofReal_mul_le_imp {r X : ℝ} (hr : r ≠ 0) {V : ENNReal}
    (h : ENNReal.ofReal |r| * V ≤ ENNReal.ofReal X) : V ≤ ENNReal.ofReal (|r|⁻¹ * X) := by
  have hr' : 0 < |r| := abs_pos.2 hr
  calc V = (ENNReal.ofReal |r|)⁻¹ * (ENNReal.ofReal |r| * V) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hr') ENNReal.ofReal_ne_top,
          one_mul]
    _ ≤ (ENNReal.ofReal |r|)⁻¹ * ENNReal.ofReal X := by gcongr
    _ = ENNReal.ofReal (|r|⁻¹ * X) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg r)), ENNReal.ofReal_inv_of_pos hr']

lemma inv_mul_csArea {r : ℝ} (hr : r ≠ 0) (p q : ℝ) :
    |r|⁻¹ * csArea (p / r) (q / r) = stripArea |r| |p| |q| := by
  have hR : 0 < |r| := abs_pos.2 hr
  set R := |r|
  unfold csArea stripArea
  rw [abs_div, abs_div]
  have hm : max (|p| / R + |q| / R - 1) 0 = max (|p| + |q| - R) 0 / R := by
    rw [show |p| / R + |q| / R - 1 = (|p| + |q| - R) / R by field_simp,
      ← max_div_div_right hR.le, zero_div]
  rw [hm]
  rcases eq_or_ne |p| 0 with hp | hp
  · simp [hp, one_div]
  rcases eq_or_ne |q| 0 with hq | hq
  · simp [hq, one_div]
  field_simp
  ring

lemma stripArea_comm23 (a b c : ℝ) : stripArea a b c = stripArea a c b := by
  unfold stripArea
  rw [add_comm b c]
  ring

/-- `stripArea` of the sorted absolute values, as a function of the unsorted triple. -/
def sArea (x y z : ℝ) : ℝ := stripArea (smax x y z) (smid x y z) (smin x y z)

lemma sArea_p12 (x y z : ℝ) : sArea y x z = sArea x y z := by
  have h1 : smax y x z = smax x y z := max_left_comm _ _ _
  have h2 : smin y x z = smin x y z := min_left_comm _ _ _
  unfold sArea smid
  rw [h1, h2]
  congr 1
  ring

lemma sArea_p23 (x y z : ℝ) : sArea x z y = sArea x y z := by
  have h1 : smax x z y = smax x y z := by unfold smax; rw [max_comm |z|]
  have h2 : smin x z y = smin x y z := by unfold smin; rw [min_comm |z|]
  unfold sArea smid
  rw [h1, h2]
  congr 1
  ring

lemma sArea_neg2 (x y z : ℝ) : sArea x (-y) z = sArea x y z := by
  simp [sArea, smax, smid, smin, abs_neg]

lemma sArea_of_le {r p q : ℝ} (hp : |p| ≤ |r|) (hq : |q| ≤ |r|) :
    sArea r p q = stripArea |r| |p| |q| := by
  have hmax : smax r p q = |r| := by unfold smax; rw [max_eq_left (max_le hp hq)]
  rcases le_total |p| |q| with hpq | hpq
  · have hmin : smin r p q = |p| := by
      unfold smin; rw [min_eq_left hpq, min_eq_right hp]
    unfold sArea smid
    rw [hmax, hmin, stripArea_comm23]
    congr 1
    ring
  · have hmin : smin r p q = |q| := by
      unfold smin; rw [min_eq_right hpq, min_eq_right hq]
    unfold sArea smid
    rw [hmax, hmin]
    congr 1
    ring

/-! ## The three cases of the largest minor -/

variable (A : Matrix (Fin 3) (Fin 2) ℝ) (B : Set (Fin 2 → ℝ)) {d : ℝ}

/-- The bound when `m₀₁` is the largest minor. -/
theorem sharp_case01 (hd : 0 ≤ d) (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d)
    (h : minor A 0 1 ≠ 0) (h02 : |minor A 0 2| ≤ |minor A 0 1|)
    (h12 : |minor A 1 2| ≤ |minor A 0 1|) :
    volume B ≤
      ENNReal.ofReal (d ^ 2 * sArea (minor A 1 2) (minor A 0 2) (minor A 0 1)) := by
  have hb := sharp_of_relation A B hd hB (i := 0) (j := 1) (k := 2)
    (abs_div_le_one h (by rwa [abs_neg] : |-minor A 1 2| ≤ |minor A 0 1|))
    (abs_div_le_one h h02) fun u => by
      have hc := minor_cramer A u
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
      linear_combination hc
  have e : sArea (minor A 1 2) (minor A 0 2) (minor A 0 1) =
      sArea (minor A 0 1) (minor A 1 2) (minor A 0 2) := by
    rw [← sArea_p23, ← sArea_p12]
  refine (ofReal_mul_le_imp h hb).trans_eq ?_
  rw [e, sArea_of_le h12 h02, ← abs_neg (minor A 1 2), ← inv_mul_csArea h]
  ring_nf

/-- The bound when `m₀₂` is the largest minor. -/
theorem sharp_case02 (hd : 0 ≤ d) (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d)
    (h : minor A 0 2 ≠ 0) (h01 : |minor A 0 1| ≤ |minor A 0 2|)
    (h12 : |minor A 1 2| ≤ |minor A 0 2|) :
    volume B ≤
      ENNReal.ofReal (d ^ 2 * sArea (minor A 1 2) (minor A 0 2) (minor A 0 1)) := by
  have hb := sharp_of_relation A B hd hB (i := 0) (j := 2) (k := 1)
    (abs_div_le_one h h12) (abs_div_le_one h h01) fun u => by
      have hc := minor_cramer A u
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
      linear_combination -1 * hc
  refine (ofReal_mul_le_imp h hb).trans_eq ?_
  rw [← sArea_p12, sArea_of_le h12 h01, ← inv_mul_csArea h]
  ring_nf

/-- The bound when `m₁₂` is the largest minor. -/
theorem sharp_case12 (hd : 0 ≤ d) (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d)
    (h : minor A 1 2 ≠ 0) (h01 : |minor A 0 1| ≤ |minor A 1 2|)
    (h02 : |minor A 0 2| ≤ |minor A 1 2|) :
    volume B ≤
      ENNReal.ofReal (d ^ 2 * sArea (minor A 1 2) (minor A 0 2) (minor A 0 1)) := by
  have hb := sharp_of_relation A B hd hB (i := 1) (j := 2) (k := 0)
    (abs_div_le_one h h02) (abs_div_le_one h (by rwa [abs_neg] : |-minor A 0 1| ≤ _))
    fun u => by
      have hc := minor_cramer A u
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
      linear_combination hc
  refine (ofReal_mul_le_imp h hb).trans_eq ?_
  rw [sArea_of_le h02 h01, ← abs_neg (minor A 0 1), ← inv_mul_csArea h]
  ring_nf

/-- **Sharp section-area bound.** If `A` has rank two and `B` has oscillation at most `d` in
every coordinate of `A u`, then `λ(B) ≤ d² · stripArea` of the sorted absolute minors. -/
theorem volume_le_stripArea (hd : 0 ≤ d)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d)
    (hne : minor A 0 1 ≠ 0 ∨ minor A 0 2 ≠ 0 ∨ minor A 1 2 ≠ 0) :
    volume B ≤
      ENNReal.ofReal (d ^ 2 * sArea (minor A 1 2) (minor A 0 2) (minor A 0 1)) := by
  have nz : ∀ {r s t : ℝ}, |s| ≤ |r| → |t| ≤ |r| → (r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) → r ≠ 0 :=
    fun {r s t} hs ht h hr => by
      rw [hr, abs_zero] at hs ht
      rcases h with h | h | h
      · exact h hr
      · exact h (abs_nonpos_iff.1 hs)
      · exact h (abs_nonpos_iff.1 ht)
  rcases le_total |minor A 0 2| |minor A 0 1| with h02 | h02
  · rcases le_total |minor A 1 2| |minor A 0 1| with h12 | h12
    · exact sharp_case01 A B hd hB (nz h02 h12 (by tauto)) h02 h12
    · exact sharp_case12 A B hd hB (nz h12 (h02.trans h12) (by tauto)) h12
        (h02.trans h12)
  · rcases le_total |minor A 1 2| |minor A 0 2| with h12 | h12
    · exact sharp_case02 A B hd hB (nz h02 h12 (by tauto)) h02 h12
    · exact sharp_case12 A B hd hB (nz (h02.trans h12) h12 (by tauto))
        (h02.trans h12) h12

/-- **Per-plane projection-dual bound.** For the Cramer normal `N = (m₁₂, -m₀₂, m₀₁)`,
`hN N · λ(B) ≤ d²`. -/
theorem hN_mul_volume_le (hd : 0 ≤ d)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ∀ k, (A *ᵥ u) k - (A *ᵥ v) k ≤ d)
    (hne : minor A 0 1 ≠ 0 ∨ minor A 0 2 ≠ 0 ∨ minor A 1 2 ≠ 0) :
    hN (minor A 1 2) (-minor A 0 2) (minor A 0 1) * (volume B).toReal ≤ d ^ 2 := by
  set x := minor A 1 2
  set y := minor A 0 2
  set z := minor A 0 1
  have hV := volume_le_stripArea A B hd hB hne
  have hH : 0 ≤ hN x (-y) z := by unfold hN; positivity
  have halg := hN_mul_stripArea_le x (-y) z
  change hN x (-y) z * sArea x (-y) z ≤ 1 at halg
  rw [sArea_neg2] at halg
  rcases le_total 0 (d ^ 2 * sArea x y z) with hS | hS
  · have hR := ENNReal.toReal_le_of_le_ofReal hS hV
    calc hN x (-y) z * (volume B).toReal ≤ hN x (-y) z * (d ^ 2 * sArea x y z) :=
          mul_le_mul_of_nonneg_left hR hH
      _ = d ^ 2 * (hN x (-y) z * sArea x y z) := by ring
      _ ≤ d ^ 2 * 1 := mul_le_mul_of_nonneg_left halg (sq_nonneg d)
      _ = d ^ 2 := mul_one _
  · rw [ENNReal.ofReal_of_nonpos hS, nonpos_iff_eq_zero] at hV
    rw [hV, ENNReal.toReal_zero, mul_zero]
    exact sq_nonneg d

end StripSectionArea
