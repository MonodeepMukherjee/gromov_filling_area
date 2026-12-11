/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.BrunnMinkowskiPlane

/-!
# The Brunn–Minkowski inequality in three dimensions

For nonempty compact `A, B ⊆ ℝ³`,

`λ(A)^{1/3} + λ(B)^{1/3} ≤ λ(A + B)^{1/3}`.

The proof runs the slicing argument of `BrunnMinkowskiPlane` one dimension up, on
`ℝ × (Fin 2 → ℝ)`:

* **Slices.** `f_A(x) = λ₂(A_x)` is the area of the slice at height `x`. The planar
  Brunn–Minkowski inequality gives `√f_A(x) + √f_B(x') ≤ √f_{A+B}(x + x')`.
* **Layer cake.** With `M_A, M_B` the maximal slice areas and `N = (√M_A + √M_B)²`,
  `{f_A > t M_A} + {f_B > t M_B} ⊆ {f_{A+B} > t N}` for `0 < t < 1`, so the one-dimensional
  inequality and the layer-cake formula give `λ(A)/M_A + λ(B)/M_B ≤ λ(A + B)/N`.
* **Hölder.** `(a^{1/3} + b^{1/3})³ ≤ (p + q)² (a/p² + b/q²)` (`cube_add_le`), which is the
  convexity of `s ↦ s³`.

`brunnMinkowski3D` transports the result to `Fin 3 → ℝ` through
`MeasurableEquiv.piFinSuccAbove`.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal NNReal

@[expose] public section

noncomputable section

namespace BrunnMinkowski3D

open BrunnMinkowski (layercake measurable_meas_lt volume_add_le_volume_add)

/-- The ambient space of the slicing argument. -/
abbrev P3 := ℝ × (Fin 2 → ℝ)

/-! ### Horizontal slices -/

/-- The slice `{y | (x, y) ∈ S}` of a subset of `ℝ × ℝ²`. -/
def slice (S : Set P3) (x : ℝ) : Set (Fin 2 → ℝ) := Prod.mk x ⁻¹' S

theorem slice_add_subset (A B : Set P3) (x x' : ℝ) :
    slice A x + slice B x' ⊆ slice (A + B) (x + x') := by
  rintro _ ⟨y, hy, y', hy', rfl⟩
  exact ⟨(x, y), hy, (x', y'), hy', rfl⟩

theorem slice_subset_image_snd (S : Set P3) (x : ℝ) : slice S x ⊆ Prod.snd '' S :=
  fun y hy => ⟨(x, y), hy, rfl⟩

theorem isCompact_slice {S : Set P3} (hS : IsCompact S) (x : ℝ) : IsCompact (slice S x) :=
  (hS.image continuous_snd).of_isClosed_subset
    (hS.isClosed.preimage (continuous_const.prodMk continuous_id))
    (slice_subset_image_snd S x)

theorem volume_slice_ne_top {S : Set P3} (hS : IsCompact S) (x : ℝ) :
    volume (slice S x) ≠ ⊤ :=
  (isCompact_slice hS x).measure_lt_top.ne

theorem volume_eq_lintegral_slice {S : Set P3} (hS : MeasurableSet S) :
    volume S = ∫⁻ x, volume (slice S x) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  rfl

/-- The slice area `f_S(x) = λ₂(S_x)` as a real number. -/
def sliceArea (S : Set P3) (x : ℝ) : ℝ := (volume (slice S x)).toReal

theorem sliceArea_nonneg (S : Set P3) (x : ℝ) : 0 ≤ sliceArea S x :=
  ENNReal.toReal_nonneg

theorem measurable_sliceArea {S : Set P3} (hS : MeasurableSet S) :
    Measurable (sliceArea S) :=
  (measurable_measure_prodMk_left hS).ennreal_toReal

theorem volume_eq_lintegral_sliceArea {S : Set P3} (hS : IsCompact S) :
    volume S = ∫⁻ x, ENNReal.ofReal (sliceArea S x) := by
  rw [volume_eq_lintegral_slice hS.measurableSet]
  simp_rw [sliceArea, ENNReal.ofReal_toReal (volume_slice_ne_top hS _)]

theorem sliceArea_le {S : Set P3} (hS : IsCompact S) (x : ℝ) :
    sliceArea S x ≤ (volume (Prod.snd '' S)).toReal :=
  ENNReal.toReal_mono (hS.image continuous_snd).measure_lt_top.ne
    (measure_mono (slice_subset_image_snd S x))

theorem slice_nonempty_of_pos {S : Set P3} {x : ℝ} (h : 0 < sliceArea S x) :
    (slice S x).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro he
  rw [sliceArea, he, measure_empty, ENNReal.toReal_zero] at h
  exact lt_irrefl _ h

/-- Square roots of slice areas are superadditive along the Minkowski sum (planar
Brunn–Minkowski on the slices). -/
theorem sqrt_sliceArea_add_le {A B : Set P3} (hA : IsCompact A) (hB : IsCompact B)
    {x x' : ℝ} (hx : (slice A x).Nonempty) (hx' : (slice B x').Nonempty) :
    Real.sqrt (sliceArea A x) + Real.sqrt (sliceArea B x') ≤
      Real.sqrt (sliceArea (A + B) (x + x')) := by
  have h := BrunnMinkowski.brunnMinkowski (isCompact_slice hA x) (isCompact_slice hB x') hx hx'
  have h2 : (volume (slice A x + slice B x')).toReal ≤ sliceArea (A + B) (x + x') :=
    ENNReal.toReal_mono (volume_slice_ne_top (hA.add hB) _)
      (measure_mono (slice_add_subset A B x x'))
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (sliceArea A x) +
    Real.sqrt (sliceArea B x'))]
  exact Real.sqrt_le_sqrt (h.trans h2)

/-! ### The normalized layer-cake comparison -/

theorem ofReal_inv_mul_volume {S : Set P3} (hS : IsCompact S) {M : ℝ} (hM : 0 < M) :
    ENNReal.ofReal M⁻¹ * volume S = ∫⁻ x, ENNReal.ofReal (M⁻¹ * sliceArea S x) := by
  rw [volume_eq_lintegral_sliceArea hS, ← lintegral_const_mul _
    (measurable_sliceArea hS.measurableSet).ennreal_ofReal]
  congr 1
  funext x
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hM.le)]

/-- `t M_A < f_A`, `t M_B < f_B` and the slice inequality force
`t (√M_A + √M_B)² < f_{A+B}`. -/
theorem lt_of_sqrt_add {t MA MB a b c : ℝ} (ht : 0 < t) (hMA : 0 < MA) (hMB : 0 < MB)
    (ha : t * MA < a) (hb : t * MB < b) (hc : Real.sqrt a + Real.sqrt b ≤ Real.sqrt c) :
    t * (Real.sqrt MA + Real.sqrt MB) ^ 2 < c := by
  have h1 : Real.sqrt (t * MA) < Real.sqrt a := Real.sqrt_lt_sqrt (by positivity) ha
  have h2 : Real.sqrt (t * MB) < Real.sqrt b := Real.sqrt_lt_sqrt (by positivity) hb
  have e : t * (Real.sqrt MA + Real.sqrt MB) ^ 2 =
      (Real.sqrt (t * MA) + Real.sqrt (t * MB)) ^ 2 := by
    rw [Real.sqrt_mul ht.le, Real.sqrt_mul ht.le, ← mul_add, mul_pow,
      Real.sq_sqrt ht.le]
  rw [e]
  have h3 : Real.sqrt (t * MA) + Real.sqrt (t * MB) < Real.sqrt c := by linarith
  have h4 : 0 ≤ Real.sqrt (t * MA) + Real.sqrt (t * MB) := by positivity
  calc (Real.sqrt (t * MA) + Real.sqrt (t * MB)) ^ 2 < Real.sqrt c ^ 2 := by
        exact pow_lt_pow_left₀ h3 h4 two_ne_zero
    _ ≤ c := by
        rcases le_or_gt 0 c with hc0 | hc0
        · rw [Real.sq_sqrt hc0]
        · rw [Real.sqrt_eq_zero_of_nonpos hc0.le] at h3
          linarith

theorem superlevel_empty {f : ℝ → ℝ} {M t : ℝ} (hM : 0 < M) (hf : ∀ x, f x ≤ M)
    (ht : 1 ≤ t) : {x | t < M⁻¹ * f x} = ∅ := by
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
  calc M⁻¹ * f x ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hf x) (inv_nonneg.2 hM.le)
    _ = 1 := inv_mul_cancel₀ hM.ne'
    _ ≤ t := ht

/-- **Normalized slice comparison.** With `N = (√M_A + √M_B)²`,
`λ(A)/M_A + λ(B)/M_B ≤ λ(A + B)/N`. -/
theorem inv_mul_volume_add_le {A B : Set P3} (hA : IsCompact A) (hB : IsCompact B)
    {MA MB : ℝ} (hMA : 0 < MA) (hMB : 0 < MB) (hfA : ∀ x, sliceArea A x ≤ MA)
    (hfB : ∀ x, sliceArea B x ≤ MB) (hsA : ∀ r < 1, ∃ x, r * MA < sliceArea A x)
    (hsB : ∀ r < 1, ∃ x, r * MB < sliceArea B x) :
    ENNReal.ofReal MA⁻¹ * volume A + ENNReal.ofReal MB⁻¹ * volume B ≤
      ENNReal.ofReal ((Real.sqrt MA + Real.sqrt MB) ^ 2)⁻¹ * volume (A + B) := by
  have hAB := hA.add hB
  set N := (Real.sqrt MA + Real.sqrt MB) ^ 2 with hN_def
  have hN : 0 < N := by
    have : 0 < Real.sqrt MA := Real.sqrt_pos.2 hMA
    positivity
  set gA : ℝ → ℝ := fun x => MA⁻¹ * sliceArea A x
  set gB : ℝ → ℝ := fun x => MB⁻¹ * sliceArea B x
  set gS : ℝ → ℝ := fun x => N⁻¹ * sliceArea (A + B) x
  have mA : Measurable gA := (measurable_sliceArea hA.measurableSet).const_mul _
  have mB : Measurable gB := (measurable_sliceArea hB.measurableSet).const_mul _
  have mS : Measurable gS := (measurable_sliceArea hAB.measurableSet).const_mul _
  have nA : ∀ x, 0 ≤ gA x := fun x => mul_nonneg (inv_nonneg.2 hMA.le) (sliceArea_nonneg _ _)
  have nB : ∀ x, 0 ≤ gB x := fun x => mul_nonneg (inv_nonneg.2 hMB.le) (sliceArea_nonneg _ _)
  have nS : ∀ x, 0 ≤ gS x := fun x => mul_nonneg (inv_nonneg.2 hN.le) (sliceArea_nonneg _ _)
  rw [ofReal_inv_mul_volume hA hMA, ofReal_inv_mul_volume hB hMB,
    ofReal_inv_mul_volume hAB hN, layercake mA nA, layercake mB nB, layercake mS nS,
    ← lintegral_add_left (measurable_meas_lt gA)]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (Filter.Eventually.of_forall fun t ht => ?_))
  rw [mem_Ioi] at ht
  have hlt : ∀ {M f : ℝ}, 0 < M → (t < M⁻¹ * f ↔ t * M < f) := fun hM' => by
    rw [lt_inv_mul_iff₀ hM', mul_comm]
  rcases lt_or_ge t 1 with ht1 | ht1
  · obtain ⟨x0, hx0⟩ := hsA t ht1
    obtain ⟨y0, hy0⟩ := hsB t ht1
    refine (volume_add_le_volume_add (measurableSet_lt measurable_const mA)
      (measurableSet_lt measurable_const mB) ⟨x0, (hlt hMA).2 hx0⟩
      ⟨y0, (hlt hMB).2 hy0⟩).trans (measure_mono ?_)
    rintro _ ⟨x, hx, x', hx', rfl⟩
    have hx1 : t * MA < sliceArea A x := (hlt hMA).1 hx
    have hx2 : t * MB < sliceArea B x' := (hlt hMB).1 hx'
    have hpos1 : 0 < sliceArea A x := lt_of_le_of_lt (by positivity) hx1
    have hpos2 : 0 < sliceArea B x' := lt_of_le_of_lt (by positivity) hx2
    have hadd := sqrt_sliceArea_add_le hA hB (slice_nonempty_of_pos hpos1)
      (slice_nonempty_of_pos hpos2)
    change t < N⁻¹ * sliceArea (A + B) (x + x')
    rw [hlt hN]
    exact lt_of_sqrt_add ht hMA hMB hx1 hx2 hadd
  · rw [superlevel_empty hMA hfA ht1, superlevel_empty hMB hfB ht1, measure_empty, add_zero]
    exact zero_le

/-! ### Brunn–Minkowski on `ℝ × ℝ²` -/

theorem toReal_volume_le_of_translate {A B : Set P3} (hAB : IsCompact (A + B))
    {p : P3} (hp : p ∈ A) : (volume B).toReal ≤ (volume (A + B)).toReal := by
  refine ENNReal.toReal_mono hAB.measure_lt_top.ne ?_
  calc volume B = volume ((fun q => p + q) '' B) := by
        rw [image_add_left, Measure.volume_eq_prod, measure_preimage_add]
    _ ≤ volume (A + B) := measure_mono (by
        rintro _ ⟨q, hq, rfl⟩
        exact Set.add_mem_add hp hq)

theorem toReal_volume_le_of_translate' {A B : Set P3} (hAB : IsCompact (A + B))
    {p : P3} (hp : p ∈ B) : (volume A).toReal ≤ (volume (A + B)).toReal := by
  refine ENNReal.toReal_mono hAB.measure_lt_top.ne ?_
  calc volume A = volume ((fun q => q + p) '' A) := by
        rw [image_add_right, Measure.volume_eq_prod, measure_preimage_add_right]
    _ ≤ volume (A + B) := measure_mono (by
        rintro _ ⟨q, hq, rfl⟩
        exact Set.add_mem_add hq hp)

/-- The maximal slice area exists and is positive for a compact set of positive volume. -/
theorem exists_max_sliceArea {A : Set P3} (hA : IsCompact A) (hpos : 0 < (volume A).toReal) :
    ∃ M : ℝ, 0 < M ∧ (∀ x, sliceArea A x ≤ M) ∧ ∀ r < 1, ∃ x, r * M < sliceArea A x := by
  have hbdd : BddAbove (range (sliceArea A)) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact sliceArea_le hA x⟩
  set M := sSup (range (sliceArea A))
  have hle : ∀ x, sliceArea A x ≤ M := fun x => le_csSup hbdd ⟨x, rfl⟩
  have hM : 0 < M := by
    by_contra! h
    have h0 : ∀ x, sliceArea A x = 0 := fun x =>
      le_antisymm ((hle x).trans h) (sliceArea_nonneg A x)
    have : volume A = 0 := by
      rw [volume_eq_lintegral_sliceArea hA]
      simp [h0]
    rw [this, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  refine ⟨M, hM, hle, fun r hr => ?_⟩
  have : r * M < M := by nlinarith
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty _) this
  exact ⟨x, hx⟩

/-- Convexity of `s ↦ s³` in homogeneous form. -/
theorem cube_weighted_le {α β p q : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp : 0 < p) (hq : 0 < q) :
    (α * p + β * q) ^ 3 ≤ (p + q) ^ 2 * (α ^ 3 * p + β ^ 3 * q) := by
  have e : (p + q) ^ 2 * (α ^ 3 * p + β ^ 3 * q) - (α * p + β * q) ^ 3 =
      p * q * (α - β) ^ 2 * ((2 * α + β) * p + (α + 2 * β) * q) := by ring
  have : 0 ≤ p * q * (α - β) ^ 2 * ((2 * α + β) * p + (α + 2 * β) * q) := by positivity
  linarith

/-- **Hölder step.** `(u + v)³ ≤ (p + q)² (u³/p² + v³/q²)`. -/
theorem cube_add_le {u v p q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < p) (hq : 0 < q) :
    (u + v) ^ 3 ≤ (p + q) ^ 2 * ((p ^ 2)⁻¹ * u ^ 3 + (q ^ 2)⁻¹ * v ^ 3) := by
  have h := cube_weighted_le (div_nonneg hu hp.le) (div_nonneg hv hq.le) hp hq
  have e1 : u / p * p + v / q * q = u + v := by field_simp
  have e2 : (u / p) ^ 3 * p + (v / q) ^ 3 * q = (p ^ 2)⁻¹ * u ^ 3 + (q ^ 2)⁻¹ * v ^ 3 := by
    field_simp
  rwa [e1, e2] at h

theorem rpow_third_cube {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

theorem cube_rpow_third {a : ℝ} (ha : 0 ≤ a) : (a ^ 3) ^ (1 / 3 : ℝ) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

/-- `(u + v)³ ≤ c` with `u, v, c ≥ 0` gives `u + v ≤ c^{1/3}`. -/
theorem le_rpow_third_of_cube_le {s c : ℝ} (hs : 0 ≤ s) (h : s ^ 3 ≤ c) :
    s ≤ c ^ (1 / 3 : ℝ) := by
  calc s = (s ^ 3) ^ (1 / 3 : ℝ) := (cube_rpow_third hs).symm
    _ ≤ c ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

/-- **Brunn–Minkowski on `ℝ × ℝ²`**, cube form. -/
theorem brunnMinkowski_prod {A B : Set P3} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ((volume A).toReal ^ (1 / 3 : ℝ) + (volume B).toReal ^ (1 / 3 : ℝ)) ^ 3 ≤
      (volume (A + B)).toReal := by
  have hAB := hA.add hB
  obtain ⟨p, hp⟩ := hAne
  obtain ⟨p', hp'⟩ := hBne
  have h0 : (0 : ℝ) ^ (1 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  rcases (ENNReal.toReal_nonneg (a := volume A)).eq_or_lt with ha | ha
  · rw [← ha, h0, zero_add, rpow_third_cube ENNReal.toReal_nonneg]
    exact toReal_volume_le_of_translate hAB hp
  rcases (ENNReal.toReal_nonneg (a := volume B)).eq_or_lt with hb | hb
  · rw [← hb, h0, add_zero, rpow_third_cube ENNReal.toReal_nonneg]
    exact toReal_volume_le_of_translate' hAB hp'
  obtain ⟨MA, hMA, hfA, hsA⟩ := exists_max_sliceArea hA ha
  obtain ⟨MB, hMB, hfB, hsB⟩ := exists_max_sliceArea hB hb
  have key := inv_mul_volume_add_le hA hB hMA hMB hfA hfB hsA hsB
  set N := (Real.sqrt MA + Real.sqrt MB) ^ 2 with hN_def
  have hpA : 0 < Real.sqrt MA := Real.sqrt_pos.2 hMA
  have hpB : 0 < Real.sqrt MB := Real.sqrt_pos.2 hMB
  have hN : 0 < N := by positivity
  have hAt := (hA.measure_lt_top (μ := volume)).ne
  have hBt := (hB.measure_lt_top (μ := volume)).ne
  have hSt := (hAB.measure_lt_top (μ := volume)).ne
  have key' : MA⁻¹ * (volume A).toReal + MB⁻¹ * (volume B).toReal ≤
      N⁻¹ * (volume (A + B)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt) key
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hMA.le),
      ENNReal.toReal_ofReal (inv_nonneg.2 hMB.le),
      ENNReal.toReal_ofReal (inv_nonneg.2 hN.le)] at this
  have hold := cube_add_le (u := (volume A).toReal ^ (1 / 3 : ℝ))
    (v := (volume B).toReal ^ (1 / 3 : ℝ)) (by positivity) (by positivity) hpA hpB
  rw [rpow_third_cube ENNReal.toReal_nonneg, rpow_third_cube ENNReal.toReal_nonneg,
    Real.sq_sqrt hMA.le, Real.sq_sqrt hMB.le] at hold
  calc _ ≤ N * (MA⁻¹ * (volume A).toReal + MB⁻¹ * (volume B).toReal) := hold
    _ ≤ N * (N⁻¹ * (volume (A + B)).toReal) := by gcongr
    _ = (volume (A + B)).toReal := by rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]

/-! ### Transport to `Fin 3 → ℝ` -/

/-- The coordinate equivalence `(Fin 3 → ℝ) ≃ ℝ × ℝ²` splitting off coordinate `0`. -/
abbrev e3 : (Fin 3 → ℝ) ≃ᵐ P3 := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0

theorem continuous_e3 : Continuous e3 :=
  (continuous_apply 0).prodMk (continuous_pi fun _ => continuous_apply _)

theorem e3_add (u v : Fin 3 → ℝ) : e3 (u + v) = e3 u + e3 v := rfl

theorem volume_image_e3 (S : Set (Fin 3 → ℝ)) : volume (e3 '' S) = volume S := by
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.measure_preimage_equiv S

theorem image_e3_add (A B : Set (Fin 3 → ℝ)) : e3 '' (A + B) = e3 '' A + e3 '' B := by
  ext q
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨e3 u, ⟨u, hu, rfl⟩, e3 v, ⟨v, hv, rfl⟩, (e3_add u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, e3_add u v⟩

/-- **The Brunn–Minkowski inequality in `ℝ³`**, cube form:
`(λ(A)^{1/3} + λ(B)^{1/3})³ ≤ λ(A + B)`. -/
theorem brunnMinkowski3D_cube {A B : Set (Fin 3 → ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ((volume A).toReal ^ (1 / 3 : ℝ) + (volume B).toReal ^ (1 / 3 : ℝ)) ^ 3 ≤
      (volume (A + B)).toReal := by
  have h := brunnMinkowski_prod (hA.image continuous_e3) (hB.image continuous_e3)
    (hAne.image _) (hBne.image _)
  rwa [← image_e3_add, volume_image_e3, volume_image_e3, volume_image_e3] at h

/-- **The Brunn–Minkowski inequality in `ℝ³`.** For nonempty compact `A, B ⊆ ℝ³`,
`λ(A)^{1/3} + λ(B)^{1/3} ≤ λ(A + B)^{1/3}`. -/
theorem brunnMinkowski3D {A B : Set (Fin 3 → ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    (volume A).toReal ^ (1 / 3 : ℝ) + (volume B).toReal ^ (1 / 3 : ℝ) ≤
      (volume (A + B)).toReal ^ (1 / 3 : ℝ) :=
  le_rpow_third_of_cube_le (by positivity) (brunnMinkowski3D_cube hA hB hAne hBne)

end BrunnMinkowski3D
