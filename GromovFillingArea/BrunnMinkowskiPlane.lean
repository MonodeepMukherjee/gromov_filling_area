/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Brunn–Minkowski inequality in the plane

For nonempty compact `A, B ⊆ ℝ²`,

`(√λ(A) + √λ(B))² ≤ λ(A + B)`.

Mathlib has no Brunn–Minkowski inequality. This module proves the planar case by the classical
slicing argument:

* **One dimension** (`volume_add_le_volume_add_of_isCompact`, `volume_add_le_volume_add`).
  For nonempty compact `X, Y ⊆ ℝ`, translate `X` so that it ends where the translate of `Y`
  starts: `λ(X) + λ(Y) ≤ λ(X + Y)`. Inner regularity extends this to measurable sets.
* **Slices.** Let `f_A(x) = λ(A_x)` be the length of the vertical slice at `x`. Slices add:
  `A_x + B_{x'} ⊆ (A + B)_{x + x'}`, so `f_{A+B}(x + x') ≥ f_A(x) + f_B(x')`.
* **Layer cake.** Normalize by the maximal slice lengths `M_A, M_B`. For `0 < t < 1` the
  superlevel sets satisfy `{f_A > t M_A} + {f_B > t M_B} ⊆ {f_{A+B} > t (M_A + M_B)}`, and the
  one-dimensional inequality plus the layer-cake formula give
  `λ(A)/M_A + λ(B)/M_B ≤ λ(A + B)/(M_A + M_B)` (`inv_mul_volume_add_le`).
* **AM–GM.** `(M_A + M_B)(a/M_A + b/M_B) ≥ (√a + √b)²`.

`brunnMinkowski` is the statement on the sup-norm plane `Fin 2 → ℝ`, transported through
`MeasurableEquiv.finTwoArrow`.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal NNReal

@[expose] public section

noncomputable section

namespace BrunnMinkowski

/-! ### One dimension -/

/-- **One-dimensional Brunn–Minkowski for compact sets.** -/
theorem volume_add_le_volume_add_of_isCompact {X Y : Set ℝ} (hX : IsCompact X)
    (hY : IsCompact Y) (hXne : X.Nonempty) (hYne : Y.Nonempty) :
    volume X + volume Y ≤ volume (X + Y) := by
  set a := sSup X
  set b := sInf Y
  have ha : a ∈ X := hX.sSup_mem hXne
  have hb : b ∈ Y := hY.sInf_mem hYne
  have hXa : ∀ x ∈ X, x ≤ a := fun x hx => le_csSup hX.bddAbove hx
  have hYb : ∀ y ∈ Y, b ≤ y := fun y hy => csInf_le hY.bddBelow hy
  set P := (fun x => x + b) '' X ∩ Iio (a + b) with hP_def
  set Q := (fun y => a + y) '' Y with hQ_def
  have hP : volume P = volume X := by
    apply le_antisymm
    · calc volume P ≤ volume ((fun x => x + b) '' X) := measure_mono inter_subset_left
        _ = volume X := by simp
    · have hsub : (fun x => x + b) '' X ⊆ P ∪ {a + b} := by
        rintro _ ⟨x, hx, rfl⟩
        rcases (hXa x hx).lt_or_eq with h | h
        · left
          exact ⟨⟨x, hx, rfl⟩, by simp only [mem_Iio]; linarith⟩
        · right
          simp [h]
      calc volume X = volume ((fun x => x + b) '' X) := by simp
        _ ≤ volume (P ∪ {a + b}) := measure_mono hsub
        _ ≤ volume P + volume ({a + b} : Set ℝ) := measure_union_le _ _
        _ = volume P := by simp
  have hQ : volume Q = volume Y := by simp [hQ_def]
  have hdisj : Disjoint P Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, hlt⟩ ⟨y, hy, hyeq⟩
    rw [← hyeq, mem_Iio] at hlt
    linarith [hYb y hy]
  have hQm : MeasurableSet Q := (hY.image (continuous_const_add a)).measurableSet
  have hsub : P ∪ Q ⊆ X + Y := by
    rintro _ (⟨⟨x, hx, rfl⟩, -⟩ | ⟨y, hy, rfl⟩)
    · exact Set.add_mem_add hx hb
    · exact Set.add_mem_add ha hy
  calc volume X + volume Y = volume P + volume Q := by rw [hP, hQ]
    _ = volume (P ∪ Q) := (measure_union hdisj hQm).symm
    _ ≤ volume (X + Y) := measure_mono hsub

/-- **One-dimensional Brunn–Minkowski for measurable sets.** -/
theorem volume_add_le_volume_add {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hUne : U.Nonempty) (hVne : V.Nonempty) : volume U + volume V ≤ volume (U + V) := by
  obtain ⟨u0, hu0⟩ := hUne
  obtain ⟨v0, hv0⟩ := hVne
  have H : ∀ K ⊆ U, ∀ K' ⊆ V, IsCompact K → IsCompact K' →
      volume K + volume K' ≤ volume (U + V) := by
    intro K hKU K' hK'V hK hK'
    calc volume K + volume K' ≤ volume (insert u0 K) + volume (insert v0 K') := by
          gcongr <;> exact subset_insert _ _
      _ ≤ volume (insert u0 K + insert v0 K') :=
          volume_add_le_volume_add_of_isCompact (hK.insert u0) (hK'.insert v0)
            (insert_nonempty _ _) (insert_nonempty _ _)
      _ ≤ volume (U + V) :=
          measure_mono (add_subset_add (insert_subset hu0 hKU) (insert_subset hv0 hK'V))
  have hU' : volume U ≤ volume (U + V) :=
    calc volume U = volume ((fun x => x + v0) '' U) := by simp
      _ ≤ volume (U + V) := measure_mono (by
          rintro _ ⟨x, hx, rfl⟩
          exact Set.add_mem_add hx hv0)
  have hV' : volume V ≤ volume (U + V) :=
    calc volume V = volume ((fun x => u0 + x) '' V) := by simp
      _ ≤ volume (U + V) := measure_mono (by
          rintro _ ⟨x, hx, rfl⟩
          exact Set.add_mem_add hu0 hx)
  rcases eq_or_ne (volume U) ⊤ with hUt | hUt
  · rw [hUt, top_le_iff] at hU'
    rw [hU']
    exact le_top
  rcases eq_or_ne (volume V) ⊤ with hVt | hVt
  · rw [hVt, top_le_iff] at hV'
    rw [hV']
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 :=
    (ENNReal.half_pos (by exact_mod_cast hε.ne')).ne'
  obtain ⟨K, hKU, hK, hKε⟩ := hU.exists_isCompact_lt_add hUt hε2
  obtain ⟨K', hK'V, hK', hK'ε⟩ := hV.exists_isCompact_lt_add hVt hε2
  calc volume U + volume V ≤ (volume K + ε / 2) + (volume K' + ε / 2) :=
        add_le_add hKε.le hK'ε.le
    _ = volume K + volume K' + ε := by rw [add_add_add_comm, ENNReal.add_halves]
    _ ≤ volume (U + V) + ε := by gcongr; exact H K hKU K' hK'V hK hK'

/-! ### Vertical slices -/

/-- The vertical slice `{y | (x, y) ∈ S}`. -/
def slice (S : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := Prod.mk x ⁻¹' S

theorem slice_add_subset (A B : Set (ℝ × ℝ)) (x x' : ℝ) :
    slice A x + slice B x' ⊆ slice (A + B) (x + x') := by
  rintro _ ⟨y, hy, y', hy', rfl⟩
  exact ⟨(x, y), hy, (x', y'), hy', rfl⟩

theorem slice_subset_image_snd (S : Set (ℝ × ℝ)) (x : ℝ) : slice S x ⊆ Prod.snd '' S :=
  fun y hy => ⟨(x, y), hy, rfl⟩

theorem isCompact_slice {S : Set (ℝ × ℝ)} (hS : IsCompact S) (x : ℝ) :
    IsCompact (slice S x) :=
  (hS.image continuous_snd).of_isClosed_subset
    (hS.isClosed.preimage (continuous_const.prodMk continuous_id))
    (slice_subset_image_snd S x)

theorem volume_slice_le (S : Set (ℝ × ℝ)) (x : ℝ) :
    volume (slice S x) ≤ volume (Prod.snd '' S) :=
  measure_mono (slice_subset_image_snd S x)

theorem volume_slice_ne_top {S : Set (ℝ × ℝ)} (hS : IsCompact S) (x : ℝ) :
    volume (slice S x) ≠ ⊤ :=
  (isCompact_slice hS x).measure_lt_top.ne

theorem volume_eq_lintegral_slice {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume S = ∫⁻ x, volume (slice S x) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  rfl

/-- The slice length `f_S(x) = λ(S_x)` as a real number. -/
def sliceLen (S : Set (ℝ × ℝ)) (x : ℝ) : ℝ := (volume (slice S x)).toReal

theorem sliceLen_nonneg (S : Set (ℝ × ℝ)) (x : ℝ) : 0 ≤ sliceLen S x :=
  ENNReal.toReal_nonneg

theorem measurable_sliceLen {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    Measurable (sliceLen S) :=
  (measurable_measure_prodMk_left hS).ennreal_toReal

theorem ofReal_sliceLen {S : Set (ℝ × ℝ)} (hS : IsCompact S) (x : ℝ) :
    ENNReal.ofReal (sliceLen S x) = volume (slice S x) :=
  ENNReal.ofReal_toReal (volume_slice_ne_top hS x)

theorem volume_eq_lintegral_sliceLen {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    volume S = ∫⁻ x, ENNReal.ofReal (sliceLen S x) := by
  rw [volume_eq_lintegral_slice hS.measurableSet]
  simp_rw [ofReal_sliceLen hS]

theorem sliceLen_le {S : Set (ℝ × ℝ)} (hS : IsCompact S) (x : ℝ) :
    sliceLen S x ≤ (volume (Prod.snd '' S)).toReal :=
  ENNReal.toReal_mono (hS.image continuous_snd).measure_lt_top.ne (volume_slice_le S x)

/-- Slice lengths are superadditive along the Minkowski sum. -/
theorem sliceLen_add_le {A B : Set (ℝ × ℝ)} (hA : IsCompact A) (hB : IsCompact B) {x x' : ℝ}
    (hx : (slice A x).Nonempty) (hx' : (slice B x').Nonempty) :
    sliceLen A x + sliceLen B x' ≤ sliceLen (A + B) (x + x') := by
  have h := volume_add_le_volume_add_of_isCompact (isCompact_slice hA x)
    (isCompact_slice hB x') hx hx'
  have h2 := h.trans (measure_mono (slice_add_subset A B x x'))
  unfold sliceLen
  rw [← ENNReal.toReal_add (volume_slice_ne_top hA x) (volume_slice_ne_top hB x')]
  exact ENNReal.toReal_mono (volume_slice_ne_top (hA.add hB) _) h2

theorem slice_nonempty_of_pos {S : Set (ℝ × ℝ)} {x : ℝ} (h : 0 < sliceLen S x) :
    (slice S x).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro he
  rw [sliceLen, he, measure_empty, ENNReal.toReal_zero] at h
  exact lt_irrefl _ h

/-! ### The normalized layer-cake comparison -/

/-- `t ↦ μ {x | t < f x}` is antitone, hence measurable. -/
theorem measurable_meas_lt (f : ℝ → ℝ) : Measurable fun t : ℝ => volume {x | t < f x} := by
  refine Antitone.measurable fun s t hst => measure_mono fun x hx => ?_
  exact lt_of_le_of_lt hst hx

theorem layercake {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) = ∫⁻ t in Ioi 0, volume {x | t < f x} :=
  lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall h0) hf.aemeasurable

theorem ofReal_inv_mul_volume {S : Set (ℝ × ℝ)} (hS : IsCompact S) {M : ℝ} (hM : 0 < M) :
    ENNReal.ofReal M⁻¹ * volume S = ∫⁻ x, ENNReal.ofReal (M⁻¹ * sliceLen S x) := by
  rw [volume_eq_lintegral_sliceLen hS, ← lintegral_const_mul _
    (measurable_sliceLen hS.measurableSet).ennreal_ofReal]
  congr 1
  funext x
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hM.le)]

/-- **Normalized slice comparison.** If `M_A, M_B` bound the slice lengths of `A, B` and are
approached by them, then `λ(A)/M_A + λ(B)/M_B ≤ λ(A + B)/(M_A + M_B)`. -/
theorem inv_mul_volume_add_le {A B : Set (ℝ × ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    {MA MB : ℝ} (hMA : 0 < MA) (hMB : 0 < MB) (hfA : ∀ x, sliceLen A x ≤ MA)
    (hfB : ∀ x, sliceLen B x ≤ MB) (hsA : ∀ r < 1, ∃ x, r * MA < sliceLen A x)
    (hsB : ∀ r < 1, ∃ x, r * MB < sliceLen B x) :
    ENNReal.ofReal MA⁻¹ * volume A + ENNReal.ofReal MB⁻¹ * volume B ≤
      ENNReal.ofReal (MA + MB)⁻¹ * volume (A + B) := by
  have hAB := hA.add hB
  have hM : 0 < MA + MB := add_pos hMA hMB
  set gA : ℝ → ℝ := fun x => MA⁻¹ * sliceLen A x
  set gB : ℝ → ℝ := fun x => MB⁻¹ * sliceLen B x
  set gS : ℝ → ℝ := fun x => (MA + MB)⁻¹ * sliceLen (A + B) x
  have mA : Measurable gA := (measurable_sliceLen hA.measurableSet).const_mul _
  have mB : Measurable gB := (measurable_sliceLen hB.measurableSet).const_mul _
  have mS : Measurable gS := (measurable_sliceLen hAB.measurableSet).const_mul _
  have nA : ∀ x, 0 ≤ gA x := fun x => mul_nonneg (inv_nonneg.2 hMA.le) (sliceLen_nonneg _ _)
  have nB : ∀ x, 0 ≤ gB x := fun x => mul_nonneg (inv_nonneg.2 hMB.le) (sliceLen_nonneg _ _)
  have nS : ∀ x, 0 ≤ gS x := fun x => mul_nonneg (inv_nonneg.2 hM.le) (sliceLen_nonneg _ _)
  rw [ofReal_inv_mul_volume hA hMA, ofReal_inv_mul_volume hB hMB,
    ofReal_inv_mul_volume hAB hM, layercake mA nA, layercake mB nB, layercake mS nS,
    ← lintegral_add_left (measurable_meas_lt gA)]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (Filter.Eventually.of_forall fun t ht => ?_))
  rw [mem_Ioi] at ht
  rcases lt_or_ge t 1 with ht1 | ht1
  · -- both superlevel sets are nonempty and their sum lies in the superlevel set of `gS`
    obtain ⟨x0, hx0⟩ := hsA t ht1
    obtain ⟨y0, hy0⟩ := hsB t ht1
    have hlt : ∀ {M f : ℝ}, 0 < M → (t < M⁻¹ * f ↔ t * M < f) := fun hM' => by
      rw [lt_inv_mul_iff₀ hM', mul_comm]
    refine (volume_add_le_volume_add (measurableSet_lt measurable_const mA)
      (measurableSet_lt measurable_const mB) ⟨x0, (hlt hMA).2 hx0⟩
      ⟨y0, (hlt hMB).2 hy0⟩).trans (measure_mono ?_)
    rintro _ ⟨x, hx, x', hx', rfl⟩
    have hx1 : t * MA < sliceLen A x := (hlt hMA).1 hx
    have hx2 : t * MB < sliceLen B x' := (hlt hMB).1 hx'
    have hpos1 : 0 < sliceLen A x := lt_of_le_of_lt (by positivity) hx1
    have hpos2 : 0 < sliceLen B x' := lt_of_le_of_lt (by positivity) hx2
    have hadd := sliceLen_add_le hA hB (slice_nonempty_of_pos hpos1)
      (slice_nonempty_of_pos hpos2)
    change t < (MA + MB)⁻¹ * sliceLen (A + B) (x + x')
    rw [hlt hM]
    linarith
  · -- above level `1` the superlevel sets of `gA` and `gB` are empty
    have eA : {x | t < gA x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      calc gA x ≤ MA⁻¹ * MA := mul_le_mul_of_nonneg_left (hfA x) (inv_nonneg.2 hMA.le)
        _ = 1 := inv_mul_cancel₀ hMA.ne'
        _ ≤ t := ht1
    have eB : {x | t < gB x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      calc gB x ≤ MB⁻¹ * MB := mul_le_mul_of_nonneg_left (hfB x) (inv_nonneg.2 hMB.le)
        _ = 1 := inv_mul_cancel₀ hMB.ne'
        _ ≤ t := ht1
    rw [eA, eB, measure_empty, add_zero]
    exact zero_le

/-! ### Brunn–Minkowski on `ℝ × ℝ` -/

theorem toReal_volume_le_of_translate {A B : Set (ℝ × ℝ)} (hAB : IsCompact (A + B))
    {p : ℝ × ℝ} (hp : p ∈ A) : (volume B).toReal ≤ (volume (A + B)).toReal := by
  refine ENNReal.toReal_mono hAB.measure_lt_top.ne ?_
  calc volume B = volume ((fun q => p + q) '' B) := by
        rw [image_add_left, Measure.volume_eq_prod, measure_preimage_add]
    _ ≤ volume (A + B) := measure_mono (by
        rintro _ ⟨q, hq, rfl⟩
        exact Set.add_mem_add hp hq)

theorem toReal_volume_le_of_translate' {A B : Set (ℝ × ℝ)} (hAB : IsCompact (A + B))
    {p : ℝ × ℝ} (hp : p ∈ B) : (volume A).toReal ≤ (volume (A + B)).toReal := by
  refine ENNReal.toReal_mono hAB.measure_lt_top.ne ?_
  calc volume A = volume ((fun q => q + p) '' A) := by
        rw [image_add_right, Measure.volume_eq_prod, measure_preimage_add_right]
    _ ≤ volume (A + B) := measure_mono (by
        rintro _ ⟨q, hq, rfl⟩
        exact Set.add_mem_add hq hp)

/-- The maximal slice length exists and is positive for a compact set of positive area. -/
theorem exists_max_sliceLen {A : Set (ℝ × ℝ)} (hA : IsCompact A)
    (hpos : 0 < (volume A).toReal) :
    ∃ M : ℝ, 0 < M ∧ (∀ x, sliceLen A x ≤ M) ∧ ∀ r < 1, ∃ x, r * M < sliceLen A x := by
  have hbdd : BddAbove (range (sliceLen A)) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact sliceLen_le hA x⟩
  set M := sSup (range (sliceLen A))
  have hle : ∀ x, sliceLen A x ≤ M := fun x => le_csSup hbdd ⟨x, rfl⟩
  have hM : 0 < M := by
    by_contra! h
    have h0 : ∀ x, sliceLen A x = 0 := fun x =>
      le_antisymm ((hle x).trans h) (sliceLen_nonneg A x)
    have : volume A = 0 := by
      rw [volume_eq_lintegral_sliceLen hA]
      simp [h0]
    rw [this, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  refine ⟨M, hM, hle, fun r hr => ?_⟩
  have : r * M < M := by nlinarith
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty _) this
  exact ⟨x, hx⟩

/-- `(√a + √b)² ≤ (M + N)(a/M + b/N)` for `M, N > 0`. -/
theorem sq_sqrt_add_le {a b M N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 < M) (hN : 0 < N) :
    (Real.sqrt a + Real.sqrt b) ^ 2 ≤ (M + N) * (M⁻¹ * a + N⁻¹ * b) := by
  set p := Real.sqrt a
  set q := Real.sqrt b
  have hp : p ^ 2 = a := Real.sq_sqrt ha
  have hq : q ^ 2 = b := Real.sq_sqrt hb
  rw [← hp, ← hq]
  have e : (M + N) * (M⁻¹ * p ^ 2 + N⁻¹ * q ^ 2) - (p + q) ^ 2 =
      (p * N - q * M) ^ 2 * (M⁻¹ * N⁻¹) := by
    field_simp
    ring
  have : 0 ≤ (p * N - q * M) ^ 2 * (M⁻¹ * N⁻¹) := by positivity
  linarith

/-- **Brunn–Minkowski on `ℝ × ℝ`.** -/
theorem brunnMinkowski_prod {A B : Set (ℝ × ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    (Real.sqrt (volume A).toReal + Real.sqrt (volume B).toReal) ^ 2 ≤
      (volume (A + B)).toReal := by
  have hAB := hA.add hB
  obtain ⟨p, hp⟩ := hAne
  obtain ⟨p', hp'⟩ := hBne
  rcases (ENNReal.toReal_nonneg (a := volume A)).eq_or_lt with ha | ha
  · rw [← ha, Real.sqrt_zero, zero_add, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact toReal_volume_le_of_translate hAB hp
  rcases (ENNReal.toReal_nonneg (a := volume B)).eq_or_lt with hb | hb
  · rw [← hb, Real.sqrt_zero, add_zero, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact toReal_volume_le_of_translate' hAB hp'
  obtain ⟨MA, hMA, hfA, hsA⟩ := exists_max_sliceLen hA ha
  obtain ⟨MB, hMB, hfB, hsB⟩ := exists_max_sliceLen hB hb
  have key := inv_mul_volume_add_le hA hB hMA hMB hfA hfB hsA hsB
  have hAt := (hA.measure_lt_top (μ := volume)).ne
  have hBt := (hB.measure_lt_top (μ := volume)).ne
  have hSt := (hAB.measure_lt_top (μ := volume)).ne
  have key' : MA⁻¹ * (volume A).toReal + MB⁻¹ * (volume B).toReal ≤
      (MA + MB)⁻¹ * (volume (A + B)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt) key
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hMA.le),
      ENNReal.toReal_ofReal (inv_nonneg.2 hMB.le),
      ENNReal.toReal_ofReal (inv_nonneg.2 (add_pos hMA hMB).le)] at this
  have hM : 0 < MA + MB := add_pos hMA hMB
  calc (Real.sqrt (volume A).toReal + Real.sqrt (volume B).toReal) ^ 2
      ≤ (MA + MB) * (MA⁻¹ * (volume A).toReal + MB⁻¹ * (volume B).toReal) :=
        sq_sqrt_add_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hMA hMB
    _ ≤ (MA + MB) * ((MA + MB)⁻¹ * (volume (A + B)).toReal) := by gcongr
    _ = (volume (A + B)).toReal := by rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]

/-! ### Transport to the sup-norm plane `Fin 2 → ℝ` -/

/-- The coordinate equivalence `(Fin 2 → ℝ) ≃ ℝ × ℝ`. -/
abbrev e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow

theorem continuous_e2 : Continuous e2 :=
  (continuous_apply 0).prodMk (continuous_apply 1)

theorem volume_image_e2 (S : Set (Fin 2 → ℝ)) : volume (e2 '' S) = volume S := by
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact (volume_preserving_finTwoArrow ℝ).symm.measure_preimage_equiv S

theorem image_e2_add (A B : Set (Fin 2 → ℝ)) : e2 '' (A + B) = e2 '' A + e2 '' B := by
  ext q
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨e2 u, ⟨u, hu, rfl⟩, e2 v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, rfl⟩

/-- **The Brunn–Minkowski inequality in the plane.** For nonempty compact `A, B ⊆ ℝ²`,
`(√λ(A) + √λ(B))² ≤ λ(A + B)`. -/
theorem brunnMinkowski {A B : Set (Fin 2 → ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    (Real.sqrt (volume A).toReal + Real.sqrt (volume B).toReal) ^ 2 ≤
      (volume (A + B)).toReal := by
  have h := brunnMinkowski_prod (hA.image continuous_e2) (hB.image continuous_e2)
    (hAne.image _) (hBne.image _)
  rwa [← image_e2_add, volume_image_e2, volume_image_e2, volume_image_e2] at h

end BrunnMinkowski
