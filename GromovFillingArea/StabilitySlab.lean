/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.StabilityCell
public import GromovFillingArea.HemisphereStability
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Stability of the hemisphere with exponent `4/5`

`HemisphereStability` proves `Area(M) ≥ 2π - 45 ε^(2/3)` for fillings whose distances to the rim
are `ε`-close to those of the hemisphere. This file improves the exponent:
`Area(M) ≥ 2π - 31 ε^(4/5)`.

The hemisphere is cut into `8 J` sectors, and each level arc of the distance `u` to `φ + π/2`
inside a sector into `J` pieces. On a thin slab `u ∈ [c, c + σ)` the second coordinate `v` is the
distance to the rim point on the great circle through the two ends of the piece.

* All slabs of a sector use the *same* function `u`, so slabs have no border losses, and `σ → 0`
  is free. The area is then an integral over `u` of lengths seen by `v`.
* A length is only lost because a piece of an arc is longer than its chord. The arcs are almost
  great circles, so this loss is of order `J⁻⁴`.
* The borders of sectors and pieces lose strips of width `O(ε)`, in total `O(J ε)`.

With `J ~ ε^(-1/5)` the total loss is of order `ε^(4/5)`.
-/

open MeasureTheory Metric Set Real
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace Stability

/-! ### Pieces of the arcs -/

/-- The length of a piece of the arcs, as an angle. -/
def pieceLen (J : ℕ) : ℝ := π / 2 / J

/-- Cosine of the lower end of piece `j`; there is no lower end for `j = 0`. -/
def loCos (J j : ℕ) : ℝ := if j = 0 then 2 else cos (j * pieceLen J)

/-- Cosine of the upper end of piece `j`. -/
def hiCos (J j : ℕ) : ℝ := if j + 1 = J then 0 else cos ((j + 1) * pieceLen J)

/-- `1` if piece `j` has a cut at its lower end. -/
def cutL (j : ℕ) : ℝ := if j = 0 then 0 else 1

/-- `1` if piece `j` has a cut at its upper end. -/
def cutR (J j : ℕ) : ℝ := if j + 1 = J then 0 else 1

theorem cutL_nonneg (j : ℕ) : 0 ≤ cutL j := by unfold cutL; split_ifs <;> norm_num

theorem cutR_nonneg (J j : ℕ) : 0 ≤ cutR J j := by unfold cutR; split_ifs <;> norm_num

theorem sum_cuts {J : ℕ} (hJ : 1 ≤ J) :
    ∑ j ∈ Finset.range J, (cutL j + cutR J j) = 2 * ((J : ℝ) - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := ⟨J - 1, by omega⟩
  have h1 : ∑ i ∈ Finset.range (n + 1), cutL i = n := by
    rw [Finset.sum_range_succ']
    simp [cutL]
  have h2 : ∑ i ∈ Finset.range (n + 1), cutR (n + 1) i = n := by
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun i hi =>
      show cutR (n + 1) i = 1 from ite_eq_right (by have := Finset.mem_range.1 hi; omega)]
    simp [cutR]
  rw [Finset.sum_add_distrib, h1, h2]
  push_cast
  ring

/-- The length of piece `j` of an arc that ends at `Θ`, without strips of width `α` at cuts. -/
def pieceIn (J : ℕ) (α Θ : ℝ) (j : ℕ) : ℝ :=
  min ((j + 1) * pieceLen J) Θ - min (j * pieceLen J) Θ - (cutL j + cutR J j) * α

theorem sum_pieceIn {J : ℕ} (hJ : 1 ≤ J) {α Θ : ℝ} (h0 : 0 ≤ Θ) (h1 : Θ ≤ π / 2) :
    ∑ j ∈ Finset.range J, pieceIn J α Θ j = Θ - 2 * ((J : ℝ) - 1) * α := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  unfold pieceIn
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_cuts hJ]
  have h2 := Finset.sum_range_sub (fun j : ℕ => min ((j : ℝ) * pieceLen J) Θ) J
  push_cast at h2
  rw [h2, zero_mul, min_eq_left h0, show (J : ℝ) * pieceLen J = π / 2 by
    unfold pieceLen; field_simp, min_eq_right h1, sub_zero]

/-- The parameters of the tiling: `J` pieces, sectors of half-width `η`, strips of width `s` at the
sides of the sectors. -/
structure Params (J : ℕ) (ε η s : ℝ) : Prop where
  one_le : 1 ≤ J
  eps_pos : 0 < ε
  half_width : η = π / (8 * J)
  s_nonneg : 0 ≤ s
  s_lt : s < η
  s_large : ε * (1 + sin η) < s * cos η ^ 3
  eps_small : J ≠ 1 → ε ≤ 0.12 * η

namespace Params

variable {J : ℕ} {ε η s : ℝ}

theorem J_pos (h : Params J ε η s) : (1 : ℝ) ≤ J := by exact_mod_cast h.one_le

theorem η_pos (h : Params J ε η s) : 0 < η := by
  have := h.J_pos
  rw [h.half_width]
  positivity

theorem mul_η (h : Params J ε η s) : 8 * J * η = π := by
  have := h.J_pos
  rw [h.half_width]
  field_simp

theorem η_le (h : Params J ε η s) : η ≤ 0.3927 := by
  have h1 := h.mul_η
  nlinarith [h.J_pos, h.η_pos, pi_lt_d4]

theorem len_eq (h : Params J ε η s) : pieceLen J = 4 * η := by
  have := h.J_pos
  rw [h.half_width, pieceLen]
  field_simp
  norm_num

/-- The end of the arc in the shrunken sector. -/
theorem arcEnd_mem (h : Params J ε η s) {w : ℝ} (hw : |w| ≤ η - s) :
    arcEnd η (|w| + s) ∈ Icc 0 (π / 2) := by
  have hπ := pi_gt_three
  have h1 := h.η_le
  have h2 := h.s_nonneg
  have h3 := h.η_pos
  have h4 := abs_nonneg w
  refine ⟨arccos_nonneg _, arccos_le_pi_div_two.2 (div_nonneg ?_ ?_)⟩
  · exact tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  · exact tan_nonneg_of_nonneg_of_le_pi_div_two h3.le (by linarith)

/-- Interior cuts are well above the rim. -/
theorem sin_cut (h : Params J ε η s) {i : ℕ} (hi : 1 ≤ i) (hiJ : i + 1 ≤ J) :
    η ≤ 0.2 ∧ 0 ≤ i * pieceLen J ∧ i * pieceLen J ≤ π / 2 ∧ 3.58 * η ≤ sin (i * pieceLen J) := by
  have hπ := pi_gt_three
  have hJ2 : (2 : ℝ) ≤ J := by exact_mod_cast (by omega : 2 ≤ J)
  have h1 := h.mul_η
  have h0 := h.η_pos
  have hη : η ≤ 0.19635 := by nlinarith [pi_lt_d4]
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hi2 : (i : ℝ) + 1 ≤ J := by exact_mod_cast hiJ
  rw [h.len_eq]
  have h2 : (i : ℝ) * (4 * η) ≤ π / 2 := by nlinarith
  refine ⟨by linarith, by positivity, h2, ?_⟩
  have h3 := sin_gt_sub_cube (x := 4 * η) (by positivity)
  have h4 : sin (4 * η) ≤ sin (i * (4 * η)) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 (by nlinarith)
  have h5 : η * η ^ 2 ≤ η * 0.19635 ^ 2 := by gcongr
  norm_num at h5
  linarith

end Params

/-! ### One piece of one slab -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The angle of the rim point for piece `j` and slab `k` of width `σ`. -/
def slabTilt (J : ℕ) (η σ : ℝ) (j : ℕ) (k : ℤ) : ℝ :=
  tilt (max (-η) (k * σ)) ((j + 1 / 2) * pieceLen J) (pieceLen J / 2)

/-- The points of the filling in sector `φ`, piece `j`, slab `k`. -/
def slabPiece (F : IsometricFilling M) (J : ℕ) (ε η σ φ : ℝ) (j : ℕ) (k : ℤ) : Set M :=
  seen F ε (cell φ η (loCos J j) (hiCos J j)) ∩
    {p | ⌊(π / 2 - anc F (φ + π / 2) p) / σ⌋ = k}

theorem measurableSet_slabPiece (F : IsometricFilling M) (J : ℕ) (ε η σ φ : ℝ) (j : ℕ) (k : ℤ) :
    MeasurableSet (slabPiece F J ε η σ φ j k) := by
  refine (measurableSet_seen F ε (isOpen_cell _ _ _ _)).inter ?_
  have h : Measurable fun p => ⌊(π / 2 - anc F (φ + π / 2) p) / σ⌋ :=
    Int.measurable_floor.comp
      (((lipschitz_anc F _).continuous.measurable.const_sub _).div_const _)
  exact h (measurableSet_singleton k)

/-- The length seen at level `w` by piece `j`. -/
def pieceSee (J : ℕ) (ε η s σ : ℝ) (j : ℕ) (w : ℝ) : ℝ :=
  cos w * pieceIn J (2.5 * ε) (arcEnd η (|w| + s)) j -
    2 * (1 - cos w) * (tan (pieceLen J / 2) - pieceLen J / 2) - 4 * σ

theorem exists_slab_point (F : IsometricFilling M) {J : ℕ} {ε η s : ℝ} (h : Params J ε η s)
    (φ : ℝ) {j : ℕ} (hj : j < J) {β w θ : ℝ} (hβ : |β| ≤ η) (hw : |w| ≤ η - s)
    (h1 : j * pieceLen J + cutL j * (2.5 * ε) ≤ θ)
    (h2 : θ ≤ (j + 1) * pieceLen J - cutR J j * (2.5 * ε))
    (h3 : θ ≤ arcEnd η (|w| + s)) :
    ∃ p ∈ seen F ε (cell φ η (loCos J j) (hiCos J j)),
      anc F (φ + π / 2) p = π / 2 - w ∧ anc F (φ + β) p = arcDist β w θ := by
  have hπ := pi_gt_three
  have hε := h.eps_pos
  have hη := h.η_pos
  have hη' := h.η_le
  have hs := h.s_nonneg
  have hθ2 := (h.arcEnd_mem hw).2
  have hw' : |w| ≤ η := by linarith
  have hθ0 : 0 ≤ θ := by
    refine le_trans ?_ h1
    rw [h.len_eq]
    have := cutL_nonneg j
    positivity
  refine exists_mem_cell F φ hη (by linarith) hβ hs h.s_large (by linarith) hθ0 h3 ?_ ?_
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact Or.inl (ite_eq_left h0)
    · refine Or.inr fun yh xh hc => ?_
      obtain ⟨c1, c2, c3, c4⟩ := h.sin_cut h0 (by omega)
      rw [loCos, ite_eq_right (by omega)]
      rw [cutL, ite_eq_right (by omega), one_mul] at h1
      exact (hc.cut hε c1 hβ hw' (h.eps_small (by omega)) c2 c3 c4 hθ0 (by linarith)).1 h1
  · by_cases h0 : j + 1 = J
    · exact Or.inl (ite_eq_left h0)
    · refine Or.inr fun yh xh hc => ?_
      obtain ⟨c1, c2, c3, c4⟩ := h.sin_cut (i := j + 1) (by omega) (by omega)
      push_cast at c2 c3 c4
      rw [hiCos, ite_eq_right h0]
      rw [cutR, ite_eq_right h0, one_mul] at h2
      exact (hc.cut hε c1 hβ hw' (h.eps_small (by omega)) c2 c3 c4 hθ0 (by linarith)).2 h2

/-- Lengths seen from the rim point of the slab. -/
theorem slab_length {J : ℕ} {η σ : ℝ} (hη : 0 < η) (hη' : η ≤ 0.3927) (hσ : 0 < σ) {j : ℕ}
    (hj : j < J) {w : ℝ} (hw1 : |w| ≤ η) {A B : ℝ} (hA : j * pieceLen J ≤ A) (hAB : A ≤ B)
    (hB : B ≤ (j + 1) * pieceLen J) :
    |slabTilt J η σ j ⌊w / σ⌋| ≤ η ∧
    cos w * (B - A) - 2 * (1 - cos w) * (tan (pieceLen J / 2) - pieceLen J / 2) - 4 * σ ≤
      arcDist (slabTilt J η σ j ⌊w / σ⌋) w B - arcDist (slabTilt J η σ j ⌊w / σ⌋) w A := by
  have hπ := pi_gt_three
  have hJ : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hw' := abs_le.1 hw1
  have hl : 0 < pieceLen J := by unfold pieceLen; positivity
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjJ : ((j : ℝ) + 1) * pieceLen J ≤ π / 2 := by
    have h1 : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
    calc _ ≤ (J : ℝ) * pieceLen J := by gcongr
      _ = π / 2 := by
        unfold pieceLen
        field_simp
  have hl' : pieceLen J ≤ π / 2 := by nlinarith
  have hjl : 0 ≤ (j : ℝ) * pieceLen J := by positivity
  set m := ((j : ℝ) + 1 / 2) * pieceLen J with hm
  set a := pieceLen J / 2 with ha
  have e1 : m - a = j * pieceLen J := by rw [hm, ha]; ring
  have e2 : m + a = (j + 1) * pieceLen J := by rw [hm, ha]; ring
  have hsl : cos m / cos a ∈ Icc (0 : ℝ) 1 :=
    slope_mem (by positivity) (by linarith) (by linarith) (by linarith)
  -- the level of the slab
  set w' := max (-η) (⌊w / σ⌋ * σ) with hw'd
  have f1 : (⌊w / σ⌋ : ℝ) * σ ≤ w := by
    have := Int.floor_le (w / σ)
    rwa [le_div_iff₀ hσ] at this
  have f2 : w < (⌊w / σ⌋ : ℝ) * σ + σ := by
    have := Int.lt_floor_add_one (w / σ)
    rw [div_lt_iff₀ hσ] at this
    linarith
  have f3 : w' ≤ w := max_le hw'.1 f1
  have f4 : w - σ ≤ w' := by
    have := le_max_right (-η) (⌊w / σ⌋ * σ)
    linarith
  have f5 : |w'| ≤ η := abs_le.2 ⟨le_max_left _ _, by linarith⟩
  have f6 : |w - w'| ≤ σ := abs_le.2 ⟨by linarith, by linarith⟩
  have hcw : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht : |tilt w m a - tilt w' m a| ≤ 2 * σ :=
    (abs_tilt_sub_le hsl (by linarith) (by linarith)).trans (by linarith)
  have hv : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ π / 2 →
      |arcDist (tilt w m a) w θ - arcDist (tilt w' m a) w θ| ≤ 2 * σ := fun {θ} h0 h1 =>
    (abs_arcDist_sub_le hcw.le (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))).trans ht
  have hmain := arcDist_sub_ge (a := a) (m := m) (w := w) (by positivity) (by linarith)
    (by linarith) hcw (by linarith) (by linarith : m - a ≤ A) hAB (by linarith)
  have b1 := abs_le.1 (hv (by linarith : 0 ≤ A) (by linarith))
  have b2 := abs_le.1 (hv (by linarith : 0 ≤ B) (by linarith))
  refine ⟨(abs_tilt_le hsl (by linarith)).trans f5, ?_⟩
  change _ ≤ arcDist (tilt w' m a) w B - arcDist (tilt w' m a) w A
  linarith

/-- The map to the plane used on a slab piece, seen at level `w`. -/
def slabSlice (F : IsometricFilling M) (J : ℕ) (ε η σ φ : ℝ) (j : ℕ) (w : ℝ) : Set ℝ :=
  {v | (π / 2 - w, v) ∈ (fun p => (anc F (φ + π / 2) p,
    anc F (φ + slabTilt J η σ j ⌊w / σ⌋) p)) '' slabPiece F J ε η σ φ j ⌊w / σ⌋}

/-- **A slab piece at one level.** -/
theorem slab_slice (F : IsometricFilling M) {J : ℕ} {ε η s σ : ℝ} (h : Params J ε η s)
    (hσ : 0 < σ) (φ : ℝ) {j : ℕ} (hj : j < J) {w : ℝ} (hw : |w| ≤ η - s) :
    ENNReal.ofReal (pieceSee J ε η s σ j w) ≤
      volume (slabSlice F J ε η σ φ j w) := by
  have hε := h.eps_pos
  have hη := h.η_pos
  have hη' := h.η_le
  have hs := h.s_nonneg
  have hπ := pi_gt_three
  have hw' := abs_le.1 (show |w| ≤ η by linarith)
  have hcw : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hl : 0 < pieceLen J := by rw [h.len_eq]; positivity
  have hL := mul_nonneg (cutL_nonneg j) (by positivity : 0 ≤ 2.5 * ε)
  have hR := mul_nonneg (cutR_nonneg J j) (by positivity : 0 ≤ 2.5 * ε)
  set Θ := arcEnd η (|w| + s) with hΘ
  set A := j * pieceLen J + cutL j * (2.5 * ε) with hA
  set B := min ((j + 1) * pieceLen J - cutR J j * (2.5 * ε)) Θ with hB
  have hin : A ≤ B ∧ pieceIn J (2.5 * ε) Θ j ≤ B - A ∨ pieceIn J (2.5 * ε) Θ j ≤ 0 := by
    unfold pieceIn
    rcases le_or_gt (j * pieceLen J) Θ with h1 | h1
    · have h2 : min ((j + 1) * pieceLen J) Θ ≤ B + cutR J j * (2.5 * ε) := by
        rw [hB, ← min_add_add_right, sub_add_cancel]
        exact min_le_min le_rfl (by linarith)
      rw [min_eq_left h1]
      rcases le_or_gt A B with h3 | h3
      · exact Or.inl ⟨h3, by linarith⟩
      · exact Or.inr (by linarith)
    · right
      rw [min_eq_right h1.le, min_eq_right (by linarith)]
      linarith
  have htan : 0 ≤ tan (pieceLen J / 2) - pieceLen J / 2 := by
    have := le_tan (x := pieceLen J / 2) (by positivity) (by rw [h.len_eq]; linarith)
    linarith
  have hD : 0 ≤ 2 * (1 - cos w) * (tan (pieceLen J / 2) - pieceLen J / 2) :=
    mul_nonneg (by linarith [cos_le_one w]) htan
  rcases hin with ⟨hAB, hle⟩ | hle
  swap
  · rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · have := mul_nonpos_of_nonneg_of_nonpos hcw.le hle
      unfold pieceSee
      linarith
  obtain ⟨hβ, hlen⟩ := slab_length hη hη' hσ hj (by linarith : |w| ≤ η)
    (by linarith : j * pieceLen J ≤ A) hAB ((min_le_left _ _).trans (by linarith))
  set β := slabTilt J η σ j ⌊w / σ⌋
  have hsub : Icc (arcDist β w A) (arcDist β w B) ⊆
      {v | (π / 2 - w, v) ∈ (fun p => (anc F (φ + π / 2) p, anc F (φ + β) p)) ''
        slabPiece F J ε η σ φ j ⌊w / σ⌋} := by
    have hcont : ContinuousOn (arcDist β w) (Icc A B) :=
      (continuous_arccos.comp (by fun_prop)).continuousOn
    refine (intermediate_value_Icc hAB hcont).trans ?_
    rintro _ ⟨θ, ⟨t1, t2⟩, rfl⟩
    obtain ⟨p, hp, hp1, hp2⟩ := exists_slab_point F h φ hj hβ hw t1
      (t2.trans (min_le_left _ _)) (t2.trans (min_le_right _ _))
    refine ⟨p, ⟨hp, ?_⟩, Prod.ext hp1 hp2⟩
    change ⌊(π / 2 - anc F (φ + π / 2) p) / σ⌋ = _
    rw [hp1, sub_sub_cancel]
  refine le_trans ?_ (measure_mono hsub)
  rw [Real.volume_Icc]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hlen)
  have := mul_le_mul_of_nonneg_left hle hcw.le
  unfold pieceSee
  linarith

/-- The levels of the shrunken sector in slab `k`. -/
def slabLevels (η s σ : ℝ) (k : ℤ) : Set ℝ := Icc (-(η - s)) (η - s) ∩ {w | ⌊w / σ⌋ = k}

theorem measurableSet_slabLevels (η s σ : ℝ) (k : ℤ) : MeasurableSet (slabLevels η s σ k) := by
  have h : Measurable fun w : ℝ => ⌊w / σ⌋ :=
    Int.measurable_floor.comp (measurable_id.div_const σ)
  exact measurableSet_Icc.inter (h (measurableSet_singleton k))

/-- **A slab piece** has at least the area of its slices. -/
theorem slab_area (F : IsometricFilling M) {J : ℕ} {ε η s σ : ℝ} {c : ℝ≥0∞}
    (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) (φ : ℝ) (j : ℕ) {f : ℝ → ℝ}
    (hf : ∀ w, |w| ≤ η - s → ENNReal.ofReal (f w) ≤ volume (slabSlice F J ε η σ φ j w)) (k : ℤ) :
    ∫⁻ w in slabLevels η s σ k, ENNReal.ofReal (f w) ≤
      c * μH[2] (slabPiece F J ε η σ φ j k) := by
  refine le_trans ?_ (hc (φ + π / 2) (φ + slabTilt J η σ j k) _
    (measurableSet_slabPiece F J ε η σ φ j k))
  set I := (fun p => (anc F (φ + π / 2) p, anc F (φ + slabTilt J η σ j k) p)) ''
    slabPiece F J ε η σ φ j k with hI
  rw [← measure_toMeasurable I, Measure.volume_eq_prod,
    Measure.prod_apply (measurableSet_toMeasurable _ _),
    ← lintegral_sub_left_eq_self
      (fun u => volume (Prod.mk u ⁻¹' toMeasurable (volume.prod volume) I)) (π / 2)]
  refine (setLIntegral_mono' (measurableSet_slabLevels η s σ k) fun w hw => ?_).trans
    (setLIntegral_le_lintegral _ _)
  obtain ⟨hw1, rfl⟩ := hw
  refine (hf w (abs_le.2 hw1)).trans (measure_mono fun v hv => ?_)
  exact subset_toMeasurable _ _ hv

/-! ### All slabs and pieces of a sector -/

theorem measurable_pieceSee (J : ℕ) (ε η s σ : ℝ) (j : ℕ) : Measurable (pieceSee J ε η s σ j) := by
  have ht : Measurable tan := by
    have : tan = fun x => sin x / cos x := funext tan_eq_sin_div_cos
    rw [this]
    exact measurable_sin.div measurable_cos
  have h1 : Measurable fun w : ℝ => arcEnd η (|w| + s) :=
    continuous_arccos.measurable.comp
      ((ht.comp ((continuous_abs.measurable).add_const s)).div_const _)
  unfold pieceSee pieceIn
  exact ((measurable_cos.mul (((measurable_const.min h1).sub (measurable_const.min h1)).sub_const
    _)).sub (((measurable_const.sub measurable_cos).const_mul 2).mul_const _)).sub_const _

/-- The total length seen at level `w` in a sector. -/
def levelSee (J : ℕ) (ε η s σ w : ℝ) : ℝ :=
  cos w * arcEnd η (|w| + s) - (5 * ((J : ℝ) - 1) * ε +
    J * (w ^ 2 * (tan (pieceLen J / 2) - pieceLen J / 2)) + 4 * J * σ)

theorem levelSee_le {J : ℕ} {ε η s σ : ℝ} (h : Params J ε η s) {w : ℝ} (hw : |w| ≤ η - s) :
    levelSee J ε η s σ w ≤ ∑ j ∈ Finset.range J, pieceSee J ε η s σ j w := by
  have hΘ := h.arcEnd_mem hw
  have hJ := h.J_pos
  have hε := h.eps_pos
  have hη := h.η_pos
  have hη' := h.η_le
  have htan : 0 ≤ tan (pieceLen J / 2) - pieceLen J / 2 := by
    have := le_tan (x := pieceLen J / 2) (by rw [h.len_eq]; positivity)
      (by rw [h.len_eq]; linarith [pi_gt_three])
    linarith
  unfold pieceSee levelSee
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_pieceIn h.one_le hΘ.1 hΘ.2, Finset.sum_const, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul]
  have h1 : 2 * (1 - cos w) ≤ w ^ 2 := by linarith [one_sub_sq_div_two_le_cos (x := w)]
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 htan) (by linarith :
    (0 : ℝ) ≤ J)
  have h3 : cos w * (5 * ((J : ℝ) - 1) * ε) ≤ 5 * ((J : ℝ) - 1) * ε :=
    mul_le_of_le_one_left (mul_nonneg (by linarith) hε.le) (cos_le_one w)
  linarith

/-- The area seen in a sector. -/
theorem integral_levelSee {J : ℕ} {ε η s σ : ℝ} (h : Params J ε η s) (hσ : 0 < σ) :
    IntegrableOn (levelSee J ε η s σ) (Icc (-(η - s)) (η - s)) ∧
    2 * η - π * s - 10 * ((J : ℝ) - 1) * ε * η -
        2 / 3 * J * (tan (pieceLen J / 2) - pieceLen J / 2) * η ^ 3 - 8 * J * σ * η ≤
      ∫ w in Icc (-(η - s)) (η - s), levelSee J ε η s σ w := by
  have hπ := pi_gt_three
  have hJ := h.J_pos
  have hε := h.eps_pos
  have hη := h.η_pos
  have hη' := h.η_le
  have hs := h.s_nonneg
  have hsη := h.s_lt
  have hη2 : η < π / 2 := by linarith
  have htan : 0 ≤ tan (pieceLen J / 2) - pieceLen J / 2 := by
    have := le_tan (x := pieceLen J / 2) (by rw [h.len_eq]; positivity)
      (by rw [h.len_eq]; linarith)
    linarith
  set T := tan (pieceLen J / 2) - pieceLen J / 2 with hT
  have harc : ContinuousOn (fun w : ℝ => arcEnd η (|w| + s)) (Icc (-(η - s)) (η - s)) :=
    (continuous_arccos.comp_continuousOn (continuousOn_tan_div hη2)).comp
      (by fun_prop) fun w hw => by
        have := abs_le.2 hw
        exact ⟨by positivity, by linarith⟩
  have hcont : ContinuousOn (levelSee J ε η s σ) (Icc (-(η - s)) (η - s)) := by
    unfold levelSee
    exact (continuous_cos.continuousOn.mul harc).sub (by fun_prop)
  refine ⟨hcont.integrableOn_Icc, ?_⟩
  set c := η - s with hc
  have hc0 : 0 ≤ c := by linarith
  have hi1 : IntervalIntegrable (levelSee J ε η s σ) volume (-c) 0 :=
    (hcont.mono (Icc_subset_Icc le_rfl hc0)).intervalIntegrable_of_Icc (by linarith)
  have hi2 : IntervalIntegrable (levelSee J ε η s σ) volume 0 c :=
    (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hc0
  have heven : ∀ w, levelSee J ε η s σ (-w) = levelSee J ε η s σ w := fun w => by
    unfold levelSee
    rw [cos_neg, abs_neg, neg_sq]
  have hsym : ∫ w in (-c)..0, levelSee J ε η s σ w = ∫ w in (0 : ℝ)..c, levelSee J ε η s σ w := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := c) (levelSee J ε η s σ)
    rw [neg_zero] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun w _ => heven w
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hsym]
  -- the half integral
  have harc' : ContinuousOn (fun w : ℝ => cos w * arcEnd η (w + s)) (Icc 0 c) :=
    continuous_cos.continuousOn.mul ((harc.mono (Icc_subset_Icc (by linarith) le_rfl)).congr
      fun w hw => by simp only [abs_of_nonneg hw.1])
  have e : ∫ w in (0 : ℝ)..c, levelSee J ε η s σ w =
      (∫ w in (0 : ℝ)..c, cos w * arcEnd η (w + s)) -
        ∫ w in (0 : ℝ)..c, (5 * ((J : ℝ) - 1) * ε + J * (w ^ 2 * T) + 4 * J * σ) := by
    rw [← intervalIntegral.integral_sub (harc'.intervalIntegrable_of_Icc hc0)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le hc0] at hw
    simp only [levelSee, abs_of_nonneg hw.1, ← hT]
  have e2 : ∫ w in (0 : ℝ)..c, (5 * ((J : ℝ) - 1) * ε + J * (w ^ 2 * T) + 4 * J * σ) =
      (5 * ((J : ℝ) - 1) * ε + 4 * J * σ) * c + J * T * (c ^ 3 / 3) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w => (5 * ((J : ℝ) - 1) * ε + 4 * J * σ) * w + J * T * (w ^ 3 / 3))
      (fun w _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · ring
    · refine (((hasDerivAt_id w).const_mul _).add
        (((hasDerivAt_pow 3 w).div_const 3).const_mul _)).congr_deriv ?_
      norm_num
      ring
  have h1 := integral_arc_shift hs hsη hη2
  rw [e, e2]
  have h2 : (5 * ((J : ℝ) - 1) * ε + 4 * J * σ) * c ≤ (5 * ((J : ℝ) - 1) * ε + 4 * J * σ) * η := by
    have : 0 ≤ ((J : ℝ) - 1) * ε := mul_nonneg (by linarith) hε.le
    have : 0 ≤ (J : ℝ) * σ := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : J * T * (c ^ 3 / 3) ≤ J * T * (η ^ 3 / 3) := by
    gcongr
    linarith
  linarith

/-- **All pieces of a sector**, from the lengths `f j` seen by the pieces. -/
theorem sector_of_slices (F : IsometricFilling M) {J : ℕ} {ε η s σ : ℝ} {c : ℝ≥0∞}
    (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) (φ : ℝ)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hfm : ∀ j, Measurable (f j))
    (hf : ∀ j < J, ∀ w, |w| ≤ η - s →
      ENNReal.ofReal (f j w) ≤ volume (slabSlice F J ε η σ φ j w))
    (hg : IntegrableOn g (Icc (-(η - s)) (η - s)))
    (hgf : ∀ w, |w| ≤ η - s → g w ≤ ∑ j ∈ Finset.range J, f j w) :
    ENNReal.ofReal (∫ w in Icc (-(η - s)) (η - s), g w) ≤
      ∑ j ∈ Finset.range J, ∑' k : ℤ, c * μH[2] (slabPiece F J ε η σ φ j k) := by
  set S := Icc (-(η - s)) (η - s) with hS
  have hU : S = ⋃ k : ℤ, slabLevels η s σ k := by
    ext w
    simp [slabLevels, hS]
  have hdisj : Pairwise (Function.onFun Disjoint (slabLevels η s σ)) := fun k l hkl =>
    Set.disjoint_left.2 fun w h1 h2 => hkl (h1.2.symm.trans h2.2)
  calc _ ≤ ∫⁻ w in S, ENNReal.ofReal (g w) := ofReal_integral_le hg
    _ ≤ ∫⁻ w in S, ∑ j ∈ Finset.range J, ENNReal.ofReal (f j w) := by
        refine setLIntegral_mono' measurableSet_Icc fun w hw => ?_
        refine (ENNReal.ofReal_le_ofReal (hgf w (abs_le.2 hw))).trans ?_
        exact Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le
          (fun _ _ => ENNReal.ofReal_add_le) _ _
    _ = ∑ j ∈ Finset.range J, ∫⁻ w in S, ENNReal.ofReal (f j w) :=
        lintegral_finsetSum _ fun j _ => (hfm j).ennreal_ofReal
    _ ≤ _ := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [hU, lintegral_iUnion (measurableSet_slabLevels η s σ) hdisj]
        exact tsum_le_tsum fun k => slab_area F hc φ j (hf j (Finset.mem_range.1 hj)) k

theorem sector_area (F : IsometricFilling M) {J : ℕ} {ε η s σ : ℝ} (h : Params J ε η s)
    (hσ : 0 < σ) {c : ℝ≥0∞} (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) (φ : ℝ) :
    ENNReal.ofReal (2 * η - π * s - 10 * ((J : ℝ) - 1) * ε * η -
        2 / 3 * J * (tan (pieceLen J / 2) - pieceLen J / 2) * η ^ 3 - 8 * J * σ * η) ≤
      ∑ j ∈ Finset.range J, ∑' k : ℤ, c * μH[2] (slabPiece F J ε η σ φ j k) := by
  obtain ⟨hint, hle⟩ := integral_levelSee h hσ
  exact (ENNReal.ofReal_le_ofReal hle).trans (sector_of_slices F hc φ
    (measurable_pieceSee J ε η s σ) (fun j hj w hw => slab_slice F h hσ φ hj hw) hint
    fun w hw => levelSee_le h hw)

/-! ### All sectors -/

theorem disjoint_slabPiece {F : IsometricFilling M} {N J : ℕ} {ε η σ : ℝ}
    (hF : ProfileClose F ε) (hη : 0 < η) (hη' : η ≤ 0.3927) (hN : N * η = π) :
    Pairwise (Function.onFun Disjoint fun q : (Fin N × Fin J) × ℤ =>
      slabPiece F J ε η σ (2 * (q.1.1 : ℕ) * η) q.1.2 q.2) := by
  have hπ := pi_gt_three
  have sec : ∀ {i i' j j' : ℕ}, i < i' → i' < N →
      Disjoint (cell (2 * i * η) η (loCos J j) (hiCos J j))
        (cell (2 * i' * η) η (loCos J j') (hiCos J j')) := fun {i i' j j'} h1 h2 => by
    have h3 : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h1
    have h4 : (i' : ℝ) + 1 ≤ N := by exact_mod_cast h2
    have h6 := mul_le_mul_of_nonneg_right h3 hη.le
    have h7 := mul_le_mul_of_nonneg_right h4 hη.le
    have h8 : 0 ≤ (i : ℝ) * η := by positivity
    have := disjoint_cell_sector (φ := 2 * i * η) (ρ := 2 * i' * η - 2 * i * η)
      (lo := loCos J j) (hi := hiCos J j) (lo' := loCos J j') (hi' := hiCos J j') hη
      (by linarith) (by linarith) (by linarith)
    rwa [add_sub_cancel] at this
  have pie : ∀ {φ : ℝ} {j j' : ℕ}, j < j' → j' < J →
      Disjoint (cell φ η (loCos J j) (hiCos J j)) (cell φ η (loCos J j') (hiCos J j')) :=
    fun {φ j j'} h1 h2 => by
      refine disjoint_cell_level ?_
      rw [loCos, hiCos, ite_eq_right (by omega), ite_eq_right (by omega)]
      have h3 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h1
      have h4 : (j' : ℝ) ≤ J := by exact_mod_cast h2.le
      have hJ : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
      have hl : 0 < pieceLen J := by unfold pieceLen; positivity
      have h5 : (J : ℝ) * pieceLen J = π / 2 := by
        unfold pieceLen
        field_simp
      refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ (by gcongr)
      have : (j' : ℝ) * pieceLen J ≤ J * pieceLen J := by gcongr
      linarith
  rintro ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩ hne
  have lift : ∀ {φ φ' : ℝ} {a a' : ℕ} {l l' : ℤ},
      Disjoint (cell φ η (loCos J a) (hiCos J a)) (cell φ' η (loCos J a') (hiCos J a')) →
      Disjoint (slabPiece F J ε η σ φ a l) (slabPiece F J ε η σ φ' a' l') := fun hd =>
    (disjoint_seen hF hd).mono inter_subset_left inter_subset_left
  change Disjoint (slabPiece F J ε η σ (2 * (i : ℕ) * η) j k)
    (slabPiece F J ε η σ (2 * (i' : ℕ) * η) j' k')
  rcases lt_trichotomy (i : ℕ) i' with h1 | h1 | h1
  · exact lift (sec h1 i'.2)
  · obtain rfl : i = i' := Fin.ext h1
    rcases lt_trichotomy (j : ℕ) j' with h2 | h2 | h2
    · exact lift (pie h2 j'.2)
    · obtain rfl : j = j' := Fin.ext h2
      refine Set.disjoint_left.2 fun p hp hp' => hne ?_
      rw [show k = k' from hp.2.symm.trans hp'.2]
    · exact (lift (pie h2 j.2)).symm
  · exact (lift (sec h1 i.2)).symm

/-- **All sectors.** -/
theorem area_of_sectors {F : IsometricFilling M} {N J : ℕ} {ε η σ I : ℝ} (hF : ProfileClose F ε)
    (hη : 0 < η) (hη' : η ≤ 0.3927) (hN : N * η = π) {c : ℝ≥0∞}
    (h : ∀ φ : ℝ, ENNReal.ofReal I ≤
      ∑ j ∈ Finset.range J, ∑' k : ℤ, c * μH[2] (slabPiece F J ε η σ φ j k)) :
    ENNReal.ofReal (N * I) ≤ c * μH[2] (univ : Set M) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc _ = ∑ i : Fin N, ENNReal.ofReal I := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i : Fin N, ∑ j ∈ Finset.range J, ∑' k : ℤ,
        c * μH[2] (slabPiece F J ε η σ (2 * (i : ℕ) * η) j k) :=
        Finset.sum_le_sum fun i _ => h _
    _ = ∑' q : (Fin N × Fin J) × ℤ,
        c * μH[2] (slabPiece F J ε η σ (2 * (q.1.1 : ℕ) * η) q.1.2 q.2) := by
        rw [tsum_prod', tsum_fintype, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_range fun j =>
          ∑' k : ℤ, c * μH[2] (slabPiece F J ε η σ (2 * (i : ℕ) * η) j k)
    _ = c * μH[2] (⋃ q : (Fin N × Fin J) × ℤ,
        slabPiece F J ε η σ (2 * (q.1.1 : ℕ) * η) q.1.2 q.2) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion (disjoint_slabPiece hF hη hη' hN)
          fun q => measurableSet_slabPiece F J ε η σ _ _ _]
    _ ≤ _ := by gcongr; exact subset_univ _

/-- **The covering count**, for all admissible parameters. -/
theorem area_ge_of_params {F : IsometricFilling M} {J : ℕ} {ε η s : ℝ}
    (hF : ProfileClose F ε) (h : Params J ε η s) {c : ℝ≥0∞}
    (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (2 * π - 8 * π * J * s - 10 * π * ((J : ℝ) - 1) * ε -
        16 / 3 * J ^ 2 * (tan (pieceLen J / 2) - pieceLen J / 2) * η ^ 3) ≤
      c * μH[2] (univ : Set M) := by
  have hJ := h.J_pos
  set T := tan (pieceLen J / 2) - pieceLen J / 2 with hT
  set R := 2 * π - 8 * π * J * s - 10 * π * ((J : ℝ) - 1) * ε - 16 / 3 * J ^ 2 * T * η ^ 3 with hR
  have key : ∀ n : ℕ, ENNReal.ofReal (R - 8 * J * π * (1 / ((n : ℝ) + 1))) ≤
      c * μH[2] (univ : Set M) := fun n => by
    set σ := 1 / ((n : ℝ) + 1) with hσd
    have hσ : 0 < σ := by positivity
    have e : R - 8 * J * π * σ = (8 * J : ℕ) * (2 * η - π * s - 10 * ((J : ℝ) - 1) * ε * η -
        2 / 3 * J * T * η ^ 3 - 8 * J * σ * η) := by
      have h1 := h.mul_η
      rw [hR]
      push_cast
      linear_combination (-2 + 10 * ((J : ℝ) - 1) * ε + 8 * J * σ) * h1
    rw [e]
    exact area_of_sectors hF h.η_pos h.η_le (by push_cast; exact h.mul_η)
      fun φ => sector_area F h hσ hc φ
  have hlim : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (R - 8 * J * π * (1 / ((n : ℝ) + 1))))
      Filter.atTop (nhds (ENNReal.ofReal R)) := by
    refine ENNReal.tendsto_ofReal ?_
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (8 * (J : ℝ) * π)
    simpa using h1.const_sub R
  exact le_of_tendsto' hlim key

/-! ### Choice of the number of pieces -/

/-- The loss from chords. -/
theorem chord_loss_le {J : ℕ} {ε η s : ℝ} (h : Params J ε η s) :
    16 / 3 * J ^ 2 * (tan (pieceLen J / 2) - pieceLen J / 2) * η ^ 3 ≤ 0.0877 / (J : ℝ) ^ 4 := by
  have hJ := h.J_pos
  have hη := h.η_pos
  have hπ6 : π ^ 6 ≤ 961.5 := by
    calc π ^ 6 ≤ 3.1416 ^ 6 := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 6
      _ ≤ _ := by norm_num
  have h1 := tan_sub_le (a := pieceLen J / 2) (by rw [h.len_eq]; positivity)
    (by rw [h.len_eq]; linarith [h.η_le])
  have e : pieceLen J / 2 = π / (4 * J) := by
    unfold pieceLen
    field_simp
    norm_num
  calc _ ≤ 16 / 3 * (J : ℝ) ^ 2 * (0.56 * (pieceLen J / 2) ^ 3) * η ^ 3 := by gcongr
    _ = π ^ 6 * (16 / 3 * 0.56 / 32768) / (J : ℝ) ^ 4 := by
        rw [e, h.half_width]
        field_simp
        norm_num
    _ ≤ _ := by
        gcongr
        linarith

/-- Parameters for larger `ε`: one piece. -/
theorem params_one {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 0.671) :
    Params 1 (δ ^ 5) (π / 8) (1.78 * δ ^ 5) := by
  have hπ := pi_gt_d4
  have hπ' := pi_lt_d4
  have h5 : δ ^ 5 ≤ 0.671 ^ 5 := pow_le_pow_left₀ h0.le h1 5
  have h5' : 0 < δ ^ 5 := by positivity
  norm_num at h5
  refine ⟨le_rfl, h5', by norm_num, by positivity, by linarith, ?_, fun h => absurd rfl h⟩
  have hx : |π / 8| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
  have a1 := (abs_le.1 (sin_bound hx)).2
  have a2 := (abs_le.1 (cos_bound hx)).1
  rw [abs_of_pos (by positivity)] at a1 a2
  have x0 : 0.3926 ≤ π / 8 := by linarith
  have x1 : π / 8 ≤ 0.3927 := by linarith
  generalize π / 8 = x at *
  have p2 : x ^ 2 ≤ 0.3927 ^ 2 := by gcongr
  have p3 : 0.3926 ^ 3 ≤ x ^ 3 := by gcongr
  have p4 : x ^ 4 ≤ 0.3927 ^ 4 := by gcongr
  have p5 : x ^ 5 ≤ 0.3927 ^ 5 := by gcongr
  norm_num at p2 p3 p4 p5
  have hs : sin x ≤ 0.383 := by linarith
  have hc : 0.9215 ≤ cos x := by linarith
  have hc3 : 0.9215 ^ 3 ≤ cos x ^ 3 := by gcongr
  norm_num at hc3
  calc δ ^ 5 * (1 + sin x) ≤ δ ^ 5 * 1.383 := by gcongr; linarith
    _ < δ ^ 5 * (1.78 * cos x ^ 3) := by gcongr; linarith
    _ = _ := by ring

/-- Parameters for small `ε`: several pieces. -/
theorem params_many {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 0.3) {J : ℕ} (hJ : 2 ≤ J)
    (hx : J * δ ≤ 0.6) : Params J (δ ^ 5) (π / (8 * J)) (1.3 * δ ^ 5) := by
  have hπ := pi_gt_three
  have hπ' := pi_lt_d4
  have hJ2 : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have h5' : 0 < δ ^ 5 := by positivity
  have e : 8 * J * (π / (8 * J)) = π := by field_simp
  have hη : 0 < π / (8 * J) := by positivity
  set η := π / (8 * J) with hηd
  have hη1 : η ≤ 0.19635 := by nlinarith
  have h4 : δ ^ 4 ≤ 0.3 ^ 4 := pow_le_pow_left₀ h0.le h1.le 4
  norm_num at h4
  have hδη : δ ≤ 1.6 * η := by
    have : J * δ ≤ J * (1.6 * η) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hε : δ ^ 5 ≤ 0.013 * η := by
    calc δ ^ 5 = δ ^ 4 * δ := by ring
      _ ≤ 81 / 10000 * (1.6 * η) := by gcongr
      _ ≤ _ := by linarith
  refine ⟨by omega, h5', rfl, by positivity, by linarith, ?_, fun _ => by linarith⟩
  have hs : sin η ≤ 0.19635 := (sin_le hη.le).trans hη1
  have hc : 0.98 ≤ cos η := by
    have := one_sub_sq_div_two_le_cos (x := η)
    nlinarith
  have hc3 : 0.98 ^ 3 ≤ cos η ^ 3 := by gcongr
  norm_num at hc3
  calc δ ^ 5 * (1 + sin η) ≤ δ ^ 5 * 1.19635 := by gcongr; linarith
    _ < δ ^ 5 * (1.3 * cos η ^ 3) := by gcongr; linarith
    _ = _ := by ring

theorem one_piece_loss {δ : ℝ} (h0 : 0.3 ≤ δ) (h1 : δ ≤ 0.671) :
    0.0877 ≤ (31 - 44.74 * δ) * δ ^ 4 := by
  have key : ∀ {l u : ℝ}, 0 < l → l ≤ δ → δ ≤ u → 0 ≤ 31 - 44.74 * u →
      0.0877 ≤ (31 - 44.74 * u) * l ^ 4 → 0.0877 ≤ (31 - 44.74 * δ) * δ ^ 4 :=
    fun {l u} hl h2 h3 h4 h5 => h5.trans
      (mul_le_mul (by linarith) (by gcongr) (by positivity) (by linarith))
  rcases le_total δ 0.4 with h | h
  · exact key (l := 0.3) (by norm_num) h0 h (by norm_num) (by norm_num)
  rcases le_total δ 0.6 with h' | h'
  · exact key (l := 0.4) (by norm_num) h h' (by norm_num) (by norm_num)
  · exact key (l := 0.6) (by norm_num) h' h1 (by norm_num) (by norm_num)

theorem many_pieces_loss {x : ℝ} (h0 : 0.3 ≤ x) (h1 : x ≤ 0.6) :
    0.0877 ≤ (31 - 9.4248 - 32.6727 * x) * x ^ 4 := by
  have key : ∀ {l u : ℝ}, 0 < l → l ≤ x → x ≤ u → 0 ≤ 31 - 9.4248 - 32.6727 * u →
      0.0877 ≤ (31 - 9.4248 - 32.6727 * u) * l ^ 4 →
      0.0877 ≤ (31 - 9.4248 - 32.6727 * x) * x ^ 4 :=
    fun {l u} hl h2 h3 h4 h5 => h5.trans
      (mul_le_mul (by linarith) (by gcongr) (by positivity) (by linarith))
  rcases le_total x 0.32 with h | h
  · exact key (l := 0.3) (by norm_num) h0 h (by norm_num) (by norm_num)
  rcases le_total x 0.4 with h' | h'
  · exact key (l := 0.32) (by norm_num) h h' (by norm_num) (by norm_num)
  rcases le_total x 0.55 with h'' | h''
  · exact key (l := 0.4) (by norm_num) h' h'' (by norm_num) (by norm_num)
  · exact key (l := 0.55) (by norm_num) h'' h1 (by norm_num) (by norm_num)

/-- The bound in terms of `δ = ε^(1/5)`. -/
theorem area_ge_fifth {F : IsometricFilling M} {δ : ℝ} (hF : ProfileClose F (δ ^ 5)) (h0 : 0 < δ)
    {c : ℝ≥0∞} (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (2 * π - 31 * δ ^ 4) ≤ c * μH[2] (univ : Set M) := by
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  have h5' : 0 < δ ^ 5 := by positivity
  rcases le_or_gt δ 0.671 with h1 | h1
  swap
  · rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · have : (0.671 : ℝ) ^ 4 ≤ δ ^ 4 := pow_le_pow_left₀ (by norm_num) h1.le 4
      norm_num at this
      linarith
  rcases le_or_gt 0.3 δ with h2 | h2
  · have hP := params_one h0 h1
    refine (ENNReal.ofReal_le_ofReal ?_).trans (area_ge_of_params hF hP hc)
    have a1 := chord_loss_le hP
    have a2 := one_piece_loss h2 h1
    have a3 : 8 * π * (1.78 * δ ^ 5) ≤ 44.74 * δ * δ ^ 4 := by
      have : π * δ ^ 5 ≤ 3.1416 * δ ^ 5 := by gcongr
      linarith
    push_cast at a1 ⊢
    norm_num at a1 ⊢
    norm_num at a2 a3
    linarith
  -- several pieces
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈0.3 / δ⌉₊ := ⟨_, rfl⟩
  have j1 : 0.3 ≤ J * δ := by
    have := Nat.le_ceil (0.3 / δ)
    rwa [← hJ, div_le_iff₀ h0] at this
  have j2 : (J - 1) * δ ≤ 0.3 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 0.3 / δ)).le
    rw [← hJ, ← sub_le_iff_le_add, le_div_iff₀ h0] at this
    exact this
  have j3 : 2 ≤ J := by
    by_contra h
    have : (J : ℝ) ≤ 1 := by exact_mod_cast (by omega : J ≤ 1)
    nlinarith
  have hJ2 : (2 : ℝ) ≤ J := by exact_mod_cast j3
  have hx : J * δ ≤ 0.6 := by linarith
  have hP := params_many h0 h2 j3 hx
  refine (ENNReal.ofReal_le_ofReal ?_).trans (area_ge_of_params hF hP hc)
  have a1 := chord_loss_le hP
  have a2 := many_pieces_loss j1 hx
  have q4 : 0 < δ ^ 4 := by positivity
  have a3 : 0.0877 / (J : ℝ) ^ 4 ≤ (31 - 9.4248 - 32.6727 * (J * δ)) * δ ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := a2
      _ = _ := by ring
  have a4 : 8 * π * J * (1.3 * δ ^ 5) ≤ 32.6727 * (J * δ) * δ ^ 4 := by
    have h3 : π * (J * δ * δ ^ 4) ≤ 3.1416 * (J * δ * δ ^ 4) := by gcongr
    have h4 : 0 ≤ J * δ * δ ^ 4 := by positivity
    calc _ = 10.4 * (π * (J * δ * δ ^ 4)) := by ring
      _ ≤ _ := by linarith
  have a5 : 10 * π * ((J : ℝ) - 1) * δ ^ 5 ≤ 9.4248 * δ ^ 4 := by
    calc _ = 10 * π * (((J : ℝ) - 1) * δ) * δ ^ 4 := by ring
      _ ≤ 10 * 3.1416 * 0.3 * δ ^ 4 := by
        have : 0 ≤ ((J : ℝ) - 1) * δ := mul_nonneg (by linarith) h0.le
        gcongr
      _ = _ := by ring
  linarith

theorem area_ge_four_fifths {F : IsometricFilling M} {ε : ℝ} (hF : ProfileClose F ε) (hε : 0 ≤ ε)
    {c : ℝ≥0∞} (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (2 * π - 31 * ε ^ (4 / 5 : ℝ)) ≤ c * μH[2] (univ : Set M) := by
  rcases hε.eq_or_lt with h0 | h0
  · subst h0
    have := area_ge_rpow hF le_rfl fun φ A hA => hc φ (φ + π / 2) A hA
    rw [zero_rpow (by norm_num)] at this ⊢
    simpa using this
  have h3 : (ε ^ (1 / 5 : ℝ)) ^ 5 = ε := by
    rw [← rpow_natCast, ← rpow_mul hε]; norm_num
  have h2 : (ε ^ (1 / 5 : ℝ)) ^ 4 = ε ^ (4 / 5 : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul hε]; norm_num
  rw [← h2]
  exact area_ge_fifth (by rwa [h3]) (by positivity) hc

/-! ### Main theorems -/

/-- **Stability with exponent `4/5`, compact metric fillings.** If every point of the filling has a
partner on the hemisphere with the same distances to the rim up to `ε`, then the Hausdorff area
`μH[2]` of the filling is at least `2π - 31 ε^(4/5)`. -/
theorem metric_stability_four_fifths (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ProfileClose F ε) :
    ENNReal.ofReal (2 * π - 31 * ε ^ (4 / 5 : ℝ)) ≤ μH[2] (univ : Set M) := by
  have := area_ge_four_fifths h hε (c := 1) fun t₁ t₂ A _ =>
    volume_pair_image_le_metric (lipschitz_anc F t₁) (lipschitz_anc F t₂) A
  rwa [one_mul] at this

open Bundle Manifold in
/-- **Stability with exponent `4/5`, Riemannian fillings of any genus.** Let `M` be a compact `C¹`
surface with a continuous Riemannian metric whose boundary is the circle of length `2π`, embedded
isometrically. If every point of `M` has a partner on the hemisphere with the same distances to
the rim up to `ε`, then the area of `M` is at least `2π - 31 ε^(4/5)`. In Mathlib's
normalization `μH[2]` is `4/π` times the area. -/
theorem riemannian_stability_four_fifths [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (F : IsometricFilling M)
    (hbd : (𝓡∂ 2).boundary M = range F.ι) {ε : ℝ} (hε : 0 ≤ ε) (h : ProfileClose F ε) :
    ENNReal.ofReal (4 / π * (2 * π - 31 * ε ^ (4 / 5 : ℝ))) ≤ μH[2] (univ : Set M) := by
  have hπ := pi_pos
  have h1 := area_ge_four_fifths h hε fun t₁ t₂ A hA =>
    volume_pair_image_le F.isometry_ι hbd (lipschitz_anc F t₁) (lipschitz_anc F t₂) hA
  calc _ = ENNReal.ofReal (4 / π) * ENNReal.ofReal (2 * π - 31 * ε ^ (4 / 5 : ℝ)) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (4 / π) * (ENNReal.ofReal (π / 4) * μH[2] (univ : Set M)) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show 4 / π * (π / 4) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

end Stability

end

end
