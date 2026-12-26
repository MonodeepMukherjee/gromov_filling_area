/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.StabilitySums
public import GromovFillingArea.StabilitySlab

/-!
# A finer count for the stability theorem

The proof of `2π - 31 ε^(4/5)` in `StabilitySlab` is wasteful in three ways,
which are removed here.

* The number `N` of sectors is independent of the number `J` of pieces.
* The strips at a cut have the sharp width `cutWidth`, which is `ε` to leading order.
* The arcs of a sector get shorter towards its sides. A cut and a chord only cost something on the
  levels whose arc reaches them.
-/

open MeasureTheory Metric Set Real
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace Stability

/-- The parameters: `N` sectors of half-width `η`, `J` pieces, side strips `s`, slabs `σ`. -/
structure Fine (N J : ℕ) (ε η s σ : ℝ) : Prop where
  two_le : 2 ≤ J
  eps_pos : 0 < ε
  σ_pos : 0 < σ
  η_pos : 0 < η
  s_nonneg : 0 ≤ s
  s_lt : s < η
  s_large : ε * (1 + sin η) < s * cos η ^ 3
  η_le : η + σ ≤ 0.221
  η_cut : η + σ ≤ sin (pieceLen J)
  eps_cut : 100 * ε ≤ sin (pieceLen J)
  mul_η : N * η = π

/-- The width of the strips at cut `i` on level `w`. -/
def width (J : ℕ) (ε σ : ℝ) (i : ℕ) (w : ℝ) : ℝ := cutWidth ε (|w| + σ) (i * pieceLen J)

/-- Levels above `reach` do not come near cut `i`. -/
def reach (J : ℕ) (ε η σ : ℝ) (i : ℕ) : ℝ :=
  tan η * (cos (i * pieceLen J) + cutWidth ε (η + σ) (i * pieceLen J))

/-- The loss on each side of cut `i`. -/
def lossCut (J : ℕ) (ε η σ : ℝ) (i : ℕ) (w : ℝ) : ℝ :=
  if 0 < i ∧ i < J ∧ |w| ≤ reach J ε η σ i then width J ε σ i w else 0

/-- The loss from the chord of piece `j`. -/
def lossChord (J : ℕ) (η : ℝ) (j : ℕ) (w : ℝ) : ℝ :=
  if |w| ≤ tan η * cos (j * pieceLen J) then w ^ 2 * (tan (pieceLen J / 2) - pieceLen J / 2) else 0

/-- The length seen by piece `j` on level `w`. -/
def fineSee (J : ℕ) (ε η s σ : ℝ) (j : ℕ) (w : ℝ) : ℝ :=
  cos w * (min ((j + 1 : ℕ) * pieceLen J) (arcEnd η (|w| + s)) -
    min (j * pieceLen J) (arcEnd η (|w| + s))) - lossCut J ε η σ j w - lossCut J ε η σ (j + 1) w -
    lossChord J η j w - 4 * σ

namespace Fine

variable {N J : ℕ} {ε η s σ : ℝ}

theorem J_pos (h : Fine N J ε η s σ) : (2 : ℝ) ≤ J := by exact_mod_cast h.two_le

theorem len_pos (h : Fine N J ε η s σ) : 0 < pieceLen J := by
  have := h.J_pos
  unfold pieceLen
  positivity

theorem mul_len (h : Fine N J ε η s σ) : J * pieceLen J = π / 2 := by
  have := h.J_pos
  unfold pieceLen
  field_simp

theorem len_le (h : Fine N J ε η s σ) : pieceLen J ≤ π / 4 := by
  nlinarith [h.J_pos, h.len_pos, h.mul_len]

theorem tan_pos (h : Fine N J ε η s σ) : 0 < tan η :=
  tan_pos_of_pos_of_lt_pi_div_two h.η_pos (by linarith [h.η_le, h.σ_pos, pi_gt_three])

theorem chord_nonneg (h : Fine N J ε η s σ) : 0 ≤ tan (pieceLen J / 2) - pieceLen J / 2 := by
  have := h.len_pos
  have := le_tan (x := pieceLen J / 2) (by linarith) (by linarith [h.len_le, pi_pos])
  linarith

theorem le_half_pi (h : Fine N J ε η s σ) {i : ℕ} (hi : i ≤ J) : i * pieceLen J ≤ π / 2 := by
  have h1 : (i : ℝ) ≤ J := by exact_mod_cast hi
  rw [← h.mul_len]
  exact mul_le_mul_of_nonneg_right h1 h.len_pos.le

theorem sin_cut (h : Fine N J ε η s σ) {i : ℕ} (hi : 0 < i) (hiJ : i < J) :
    sin (pieceLen J) ≤ sin (i * pieceLen J) := by
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hl := h.len_pos
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (h.le_half_pi hiJ.le)
    (by nlinarith)

theorem sin_pos (h : Fine N J ε η s σ) {i : ℕ} (hi : 0 < i) (hiJ : i < J) :
    0 < sin (i * pieceLen J) := by
  linarith [h.sin_cut hi hiJ, h.η_cut, h.η_pos, h.σ_pos]

theorem width_nonneg (h : Fine N J ε η s σ) {i : ℕ} (hi : 0 < i) (hiJ : i < J) (w : ℝ) :
    0 ≤ width J ε σ i w := by
  have := h.sin_pos hi hiJ
  have := h.eps_pos
  have := h.σ_pos
  unfold width cutWidth
  positivity

theorem width_le (h : Fine N J ε η s σ) {i : ℕ} (hi : 0 < i) (hiJ : i < J) {w : ℝ}
    (hw : |w| ≤ η) : width J ε σ i w ≤ cutWidth ε (η + σ) (i * pieceLen J) := by
  have := h.sin_pos hi hiJ
  have := h.eps_pos
  unfold width cutWidth
  gcongr

theorem cutWidth_le (h : Fine N J ε η s σ) {i : ℕ} (hi : 0 < i) (hiJ : i < J) :
    cutWidth ε (η + σ) (i * pieceLen J) ≤ 5.14 * ε := by
  have h1 := h.sin_pos hi hiJ
  have h2 := h.sin_cut hi hiJ
  have h3 := h.eps_pos
  have : (3.5 * (η + σ) + 64 * ε) / sin (i * pieceLen J) ≤ 4.14 := by
    rw [div_le_iff₀ h1]
    linarith [h.η_cut, h.eps_cut]
  unfold cutWidth
  nlinarith

theorem lossCut_nonneg (h : Fine N J ε η s σ) (i : ℕ) (w : ℝ) : 0 ≤ lossCut J ε η σ i w := by
  unfold lossCut
  split_ifs with h1
  · exact h.width_nonneg h1.1 h1.2.1 w
  · exact le_rfl

theorem lossChord_nonneg (h : Fine N J ε η s σ) (j : ℕ) (w : ℝ) : 0 ≤ lossChord J η j w := by
  have := h.chord_nonneg
  unfold lossChord
  split_ifs <;> positivity

theorem arcEnd_mem (h : Fine N J ε η s σ) {w : ℝ} (hw : |w| ≤ η - s) :
    arcEnd η (|w| + s) ∈ Icc 0 (π / 2) := by
  have hπ := pi_gt_three
  have h1 := h.η_le
  have h2 := h.s_nonneg
  have h3 := h.σ_pos
  refine ⟨arccos_nonneg _, arccos_le_pi_div_two.2 (div_nonneg ?_ h.tan_pos.le)⟩
  exact tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) (by linarith)

/-- If the arc on level `w` goes beyond `x`, then the level is low. -/
theorem level_le (h : Fine N J ε η s σ) {w x : ℝ} (hw : |w| ≤ η - s) (hx : 0 ≤ x)
    (hxΘ : x < arcEnd η (|w| + s)) : |w| ≤ tan η * cos x := by
  have hπ := pi_gt_three
  have h1 := h.η_le
  have h2 := h.s_nonneg
  have h3 := h.σ_pos
  have ht := h.tan_pos
  have h4 : |w| + s ≤ tan (|w| + s) := le_tan (by positivity) (by linarith)
  have h5 : tan (|w| + s) ≤ tan η :=
    strictMonoOn_tan.monotoneOn ⟨by linarith [abs_nonneg w], by linarith⟩
      ⟨by linarith [h.η_pos], by linarith⟩ (by linarith)
  have h6 : cos (arcEnd η (|w| + s)) = tan (|w| + s) / tan η :=
    cos_arccos (by
      have : 0 ≤ tan (|w| + s) / tan η := div_nonneg (by linarith [abs_nonneg w]) ht.le
      linarith) ((div_le_one ht).2 h5)
  have h7 : cos (arcEnd η (|w| + s)) ≤ cos x :=
    cos_le_cos_of_nonneg_of_le_pi hx (arccos_le_pi _) hxΘ.le
  rw [h6, div_le_iff₀ ht] at h7
  linarith

/-- If the arc on level `w` comes near cut `i`, then the loss is counted. -/
theorem lossCut_eq (h : Fine N J ε η s σ) {i : ℕ} (hi : 0 < i) (hiJ : i < J) {w : ℝ}
    (hw : |w| ≤ η - s) (hΘ : i * pieceLen J - width J ε σ i w < arcEnd η (|w| + s)) :
    lossCut J ε η σ i w = width J ε σ i w := by
  have h0 := h.width_nonneg hi hiJ w
  have h1 := h.width_le hi hiJ (w := w) (by linarith [h.s_nonneg])
  have h2 := h.cutWidth_le hi hiJ
  have h3 := h.sin_cut hi hiJ
  have h4 : sin (i * pieceLen J) ≤ i * pieceLen J := sin_le (by have := h.len_pos; positivity)
  have h5 := h.level_le hw (by linarith [h.eps_cut, h.eps_pos]) hΘ
  refine ite_eq_left ⟨hi, hiJ, h5.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ h.tan_pos.le
  have h6 := abs_sin_sub_le (π / 2 - (i * pieceLen J - width J ε σ i w)) (π / 2 - i * pieceLen J)
  rw [sin_pi_div_two_sub, sin_pi_div_two_sub] at h6
  have h7 : |π / 2 - (i * pieceLen J - width J ε σ i w) - (π / 2 - i * pieceLen J)| =
      width J ε σ i w := by
    rw [show π / 2 - (i * pieceLen J - width J ε σ i w) - (π / 2 - i * pieceLen J) =
      width J ε σ i w by ring, abs_of_nonneg h0]
  rw [h7] at h6
  linarith [(abs_le.1 h6).2]

end Fine

/-! ### One piece of one slab -/

/-- The rim point of a slab is turned at most as far as its levels, in the same direction. -/
theorem slabTilt_perp {J : ℕ} {η σ : ℝ} (hη : 0 < η) (hη' : η ≤ 0.3927) (hσ : 0 < σ) {j : ℕ}
    (hj : j < J) {w : ℝ} (hw : |w| ≤ η) {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) :
    |slabTilt J η σ j ⌊w / σ⌋| ≤ |w| + σ ∧
      |sin w * cos (slabTilt J η σ j ⌊w / σ⌋) - Q * sin (slabTilt J η σ j ⌊w / σ⌋)| ≤ |w| + σ := by
  have hπ := pi_gt_three
  have hJ : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hw' := abs_le.1 hw
  have hl : 0 < pieceLen J := by unfold pieceLen; positivity
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjJ : ((j : ℝ) + 1) * pieceLen J ≤ π / 2 := by
    have h1 : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
    calc _ ≤ (J : ℝ) * pieceLen J := by gcongr
      _ = π / 2 := by
        unfold pieceLen
        field_simp
  have hjl : 0 ≤ (j : ℝ) * pieceLen J := by positivity
  have hsl : cos (((j : ℝ) + 1 / 2) * pieceLen J) / cos (pieceLen J / 2) ∈ Icc (0 : ℝ) 1 :=
    slope_mem (by positivity) (by linarith) (by linarith) (by linarith)
  have f1 : (⌊w / σ⌋ : ℝ) * σ ≤ w := by
    have := Int.floor_le (w / σ)
    rwa [le_div_iff₀ hσ] at this
  have f2 : w < (⌊w / σ⌋ : ℝ) * σ + σ := by
    have := Int.lt_floor_add_one (w / σ)
    rw [div_lt_iff₀ hσ] at this
    linarith
  unfold slabTilt
  set w' := max (-η) (⌊w / σ⌋ * σ) with hw'd
  have f3 : w' ≤ w := max_le hw'.1 f1
  have f4 : w - σ ≤ w' := by
    have := le_max_right (-η) (⌊w / σ⌋ * σ)
    linarith
  have f5 : |w'| ≤ η := abs_le.2 ⟨le_max_left _ _, by linarith⟩
  have f6 : |w - w'| ≤ σ := abs_le.2 ⟨by linarith, by linarith⟩
  have hβ := abs_tilt_le hsl (w := w') (by linarith)
  have hs : 0 ≤ tilt w' (((j : ℝ) + 1 / 2) * pieceLen J) (pieceLen J / 2) * w' := by
    have g := abs_le.1 f5
    unfold tilt
    rcases le_total 0 w' with h2 | h2
    · refine mul_nonneg (arctan_nonneg.2 (mul_nonneg hsl.1 ?_)) h2
      exact tan_nonneg_of_nonneg_of_le_pi_div_two h2 (by linarith)
    · refine mul_nonneg_of_nonpos_of_nonpos ?_ h2
      rw [← arctan_zero]
      refine arctan_mono (mul_nonpos_of_nonneg_of_nonpos hsl.1 ?_)
      exact tan_nonpos_of_nonpos_of_neg_pi_div_two_le h2 (by linarith)
  refine ⟨hβ.trans ?_, abs_perp_le (by linarith) (by linarith) f6 hβ hs h0 h1⟩
  have := abs_sub_abs_le_abs_sub w' w
  rw [abs_sub_comm] at this
  linarith

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem exists_fine_point (F : IsometricFilling M) {N J : ℕ} {ε η s σ : ℝ} (h : Fine N J ε η s σ)
    (φ : ℝ) {j : ℕ} (hj : j < J) {w θ : ℝ} (hw : |w| ≤ η - s) (hθ0 : 0 ≤ θ)
    (h1 : 0 < j → j * pieceLen J + width J ε σ j w ≤ θ)
    (h2 : j + 1 < J → θ ≤ (j + 1 : ℕ) * pieceLen J - width J ε σ (j + 1) w)
    (h3 : θ ≤ arcEnd η (|w| + s)) :
    ∃ p ∈ seen F ε (cell φ η (loCos J j) (hiCos J j)), anc F (φ + π / 2) p = π / 2 - w ∧
      anc F (φ + slabTilt J η σ j ⌊w / σ⌋) p = arcDist (slabTilt J η σ j ⌊w / σ⌋) w θ := by
  have hπ := pi_gt_three
  have hε := h.eps_pos
  have hη := h.η_pos
  have hη' := h.η_le
  have hσ := h.σ_pos
  have hs := h.s_nonneg
  have hθ2 := h3.trans (h.arcEnd_mem hw).2
  have hw' : |w| ≤ η := by linarith
  have hw2 := abs_le.1 hw'
  have hcw : 0 ≤ cos w := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcθ : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ2⟩
  obtain ⟨b1, b2⟩ := slabTilt_perp hη (by linarith) hσ hj hw' (mul_nonneg hcw hcθ)
    ((mul_le_of_le_one_left hcθ (cos_le_one w)).trans (cos_le_one θ))
  have b3 := (slab_length hη (by linarith) hσ hj hw' (A := j * pieceLen J) le_rfl le_rfl
    (by nlinarith [h.len_pos])).1
  have cut : ∀ {i : ℕ}, 0 < i → i < J → ∀ yh xh,
      Close ε (slabTilt J η σ j ⌊w / σ⌋) w θ yh xh →
      (i * pieceLen J + width J ε σ i w ≤ θ → yh < √(1 - xh ^ 2) * cos (i * pieceLen J)) ∧
      (θ ≤ i * pieceLen J - width J ε σ i w → √(1 - xh ^ 2) * cos (i * pieceLen J) < yh) :=
    fun {i} hi hiJ yh xh hc =>
      hc.cut_sharp hε (by linarith) b1 (by linarith) b2 (by have := h.len_pos; positivity)
        (h.le_half_pi hiJ.le) (by linarith [h.sin_cut hi hiJ, h.η_cut])
        (h.eps_cut.trans (h.sin_cut hi hiJ)) hθ0 hθ2
  refine exists_mem_cell F φ hη (by linarith) b3 hs h.s_large (by linarith) hθ0 h3 ?_ ?_
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact Or.inl (ite_eq_left h0)
    · refine Or.inr fun yh xh hc => ?_
      rw [loCos, ite_eq_right (by omega)]
      exact (cut h0 hj yh xh hc).1 (h1 h0)
  · by_cases h0 : j + 1 = J
    · exact Or.inl (ite_eq_left h0)
    · refine Or.inr fun yh xh hc => ?_
      have := (cut (i := j + 1) (by omega) (by omega) yh xh hc).2 (h2 (by omega))
      rw [hiCos, ite_eq_right h0]
      push_cast at this
      exact this

/-- **A slab piece at one level**, fine count. -/
theorem fine_slice (F : IsometricFilling M) {N J : ℕ} {ε η s σ : ℝ} (h : Fine N J ε η s σ)
    (φ : ℝ) {j : ℕ} (hj : j < J) {w : ℝ} (hw : |w| ≤ η - s) :
    ENNReal.ofReal (fineSee J ε η s σ j w) ≤ volume (slabSlice F J ε η σ φ j w) := by
  have hπ := pi_gt_three
  have hη := h.η_pos
  have hη' := h.η_le
  have hσ := h.σ_pos
  have hs := h.s_nonneg
  have hl := h.len_pos
  have hw1 : |w| ≤ η := by linarith
  have hw' := abs_le.1 hw1
  have hcw : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcw1 := cos_le_one w
  have hT := h.chord_nonneg
  have hΘ := h.arcEnd_mem hw
  have n1 := h.lossCut_nonneg j w
  have n2 := h.lossCut_nonneg (j + 1) w
  have n3 := h.lossChord_nonneg j w
  have hjl : 0 ≤ (j : ℝ) * pieceLen J := by positivity
  have hjs : ((j + 1 : ℕ) : ℝ) * pieceLen J = (j + 1) * pieceLen J := by push_cast; ring
  have hlast : j + 1 = J → arcEnd η (|w| + s) ≤ (j + 1 : ℕ) * pieceLen J := fun h0 => by
    rw [h0, h.mul_len]
    exact hΘ.2
  set Θ := arcEnd η (|w| + s) with hΘd
  have zero : fineSee J ε η s σ j w ≤ 0 →
      ENNReal.ofReal (fineSee J ε η s σ j w) ≤ volume (slabSlice F J ε η σ φ j w) := fun h0 => by
    rw [ENNReal.ofReal_of_nonpos h0]
    exact zero_le
  rcases le_or_gt Θ (j * pieceLen J) with h1 | h1
  · refine zero ?_
    unfold fineSee
    rw [← hΘd, min_eq_right h1, min_eq_right (by rw [hjs]; linarith)]
    linarith
  -- the ends of the visible piece
  set A := j * pieceLen J + lossCut J ε η σ j w with hA
  set B := min ((j + 1 : ℕ) * pieceLen J - lossCut J ε η σ (j + 1) w) Θ with hB
  have hchord : lossChord J η j w = w ^ 2 * (tan (pieceLen J / 2) - pieceLen J / 2) :=
    ite_eq_left (h.level_le hw hjl h1)
  have hmin : min ((j + 1 : ℕ) * pieceLen J) Θ ≤ B + lossCut J ε η σ (j + 1) w := by
    rw [hB, ← min_add_add_right, sub_add_cancel]
    exact min_le_min le_rfl (by linarith)
  have hsee : fineSee J ε η s σ j w ≤
      cos w * (B - A) - w ^ 2 * (tan (pieceLen J / 2) - pieceLen J / 2) - 4 * σ := by
    unfold fineSee
    rw [← hΘd, min_eq_left h1.le, hchord]
    have k1 : cos w * (min ((j + 1 : ℕ) * pieceLen J) Θ - j * pieceLen J) ≤
        cos w * (B - A + (lossCut J ε η σ j w + lossCut J ε η σ (j + 1) w)) :=
      mul_le_mul_of_nonneg_left (by linarith) hcw.le
    have k2 : cos w * (lossCut J ε η σ j w + lossCut J ε η σ (j + 1) w) ≤
        lossCut J ε η σ j w + lossCut J ε η σ (j + 1) w :=
      mul_le_of_le_one_left (by linarith) hcw1
    linarith
  rcases lt_or_ge B A with h2 | hAB
  · refine zero (hsee.trans ?_)
    have : cos w * (B - A) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcw.le (by linarith)
    have : 0 ≤ w ^ 2 * (tan (pieceLen J / 2) - pieceLen J / 2) := by positivity
    linarith
  obtain ⟨-, hlen⟩ := slab_length hη (by linarith) hσ hj hw1
    (by linarith : j * pieceLen J ≤ A) hAB
    ((min_le_left _ _).trans (by rw [hjs]; linarith))
  have hpt : ∀ θ ∈ Icc A B, ∃ p ∈ seen F ε (cell φ η (loCos J j) (hiCos J j)),
      anc F (φ + π / 2) p = π / 2 - w ∧
      anc F (φ + slabTilt J η σ j ⌊w / σ⌋) p = arcDist (slabTilt J η σ j ⌊w / σ⌋) w θ :=
    fun θ ⟨t1, t2⟩ => by
      have t3 : θ ≤ Θ := t2.trans (min_le_right _ _)
      have t4 := t2.trans (min_le_left _ _)
      refine exists_fine_point F h φ hj hw (by linarith) (fun h0 => ?_) (fun h0 => ?_) t3
      · rwa [← h.lossCut_eq h0 hj hw (by linarith [h.width_nonneg h0 hj w])]
      · by_contra h5
        rw [not_le] at h5
        rw [h.lossCut_eq (by omega) h0 hw (by linarith)] at t4
        linarith
  set β := slabTilt J η σ j ⌊w / σ⌋
  have hsub : Icc (arcDist β w A) (arcDist β w B) ⊆ slabSlice F J ε η σ φ j w := by
    have hcont : ContinuousOn (arcDist β w) (Icc A B) :=
      (continuous_arccos.comp (by fun_prop)).continuousOn
    refine (intermediate_value_Icc hAB hcont).trans ?_
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨p, hp, hp1, hp2⟩ := hpt θ hθ
    refine ⟨p, ⟨hp, ?_⟩, Prod.ext hp1 hp2⟩
    change ⌊(π / 2 - anc F (φ + π / 2) p) / σ⌋ = _
    rw [hp1, sub_sub_cancel]
  refine le_trans ?_ (measure_mono hsub)
  rw [Real.volume_Icc]
  refine ENNReal.ofReal_le_ofReal (hsee.trans (le_trans ?_ hlen))
  have k1 : 2 * (1 - cos w) ≤ w ^ 2 := by linarith [one_sub_sq_div_two_le_cos (x := w)]
  have := mul_le_mul_of_nonneg_right k1 hT
  linarith

/-! ### All levels of a sector -/

/-- Losses that are only counted up to a level `R`. -/
theorem integral_ite_le {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ w, 0 ≤ f w) (R : ℝ) (S : Set ℝ) :
    Integrable (fun w => if |w| ≤ R then f w else 0) ∧
      ∫ w in S, (if |w| ≤ R then f w else 0) ≤ ∫ w in Icc (-R) R, f w := by
  have e : (fun w => if |w| ≤ R then f w else 0) = (Icc (-R) R).indicator f := by
    ext w
    simp only [indicator, mem_Icc, abs_le]
  have hi : Integrable ((Icc (-R) R).indicator f) :=
    (integrable_indicator_iff measurableSet_Icc).2 hf.continuousOn.integrableOn_Icc
  rw [e]
  refine ⟨hi, ?_⟩
  rw [← integral_indicator measurableSet_Icc]
  exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun w =>
    indicator_nonneg (fun w _ => h0 w) w)

/-- The area lost on each side of cut `i`. -/
def areaCut (J : ℕ) (ε η σ : ℝ) (i : ℕ) : ℝ :=
  2 * (ε * (1 + (3.5 * σ + 64 * ε) / sin (i * pieceLen J))) * reach J ε η σ i +
    3.5 * ε / sin (i * pieceLen J) * reach J ε η σ i ^ 2

theorem lossCut_of_not {J : ℕ} {ε η σ : ℝ} {i : ℕ} (h : ¬(0 < i ∧ i < J)) :
    lossCut J ε η σ i = fun _ => 0 :=
  funext fun _ => ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩

namespace Fine

variable {N J : ℕ} {ε η s σ : ℝ}

theorem reach_nonneg (h : Fine N J ε η s σ) {i : ℕ} (hi : 0 < i) (hiJ : i < J) :
    0 ≤ reach J ε η σ i := by
  have h1 := h.width_nonneg hi hiJ 0
  have h2 := h.width_le hi hiJ (w := 0) (by simpa using h.η_pos.le)
  have h3 : 0 ≤ cos (i * pieceLen J) :=
    cos_nonneg_of_mem_Icc ⟨by have := h.len_pos; have : 0 ≤ (i : ℝ) * pieceLen J := by positivity
                              linarith [pi_pos], h.le_half_pi hiJ.le⟩
  exact mul_nonneg h.tan_pos.le (by linarith)

theorem integral_lossCut (h : Fine N J ε η s σ) {i : ℕ} (hi : 0 < i) (hiJ : i < J) (S : Set ℝ) :
    Integrable (lossCut J ε η σ i) ∧ ∫ w in S, lossCut J ε η σ i w ≤ areaCut J ε η σ i := by
  have e : lossCut J ε η σ i = fun w => if |w| ≤ reach J ε η σ i then width J ε σ i w else 0 := by
    ext w
    simp only [lossCut, hi, hiJ, true_and]
  have e2 : width J ε σ i = fun w => ε * (1 + (3.5 * σ + 64 * ε) / sin (i * pieceLen J)) +
      3.5 * ε / sin (i * pieceLen J) * |w| + 0 * w ^ 2 := by
    ext w
    unfold width cutWidth
    ring
  have hc : Continuous (width J ε σ i) := by rw [e2]; fun_prop
  obtain ⟨h1, h2⟩ := integral_ite_le hc (h.width_nonneg hi hiJ) (reach J ε η σ i) S
  rw [e]
  refine ⟨h1, h2.trans_eq ?_⟩
  rw [e2, integral_quad _ _ _ (h.reach_nonneg hi hiJ)]
  unfold areaCut
  ring

theorem integral_lossChord (h : Fine N J ε η s σ) {j : ℕ} (hj : j < J) (S : Set ℝ) :
    Integrable (lossChord J η j) ∧ ∫ w in S, lossChord J η j w ≤
      2 / 3 * (tan (pieceLen J / 2) - pieceLen J / 2) * (tan η * cos (j * pieceLen J)) ^ 3 := by
  have hl := h.len_pos
  have h0 : 0 ≤ tan η * cos (j * pieceLen J) := mul_nonneg h.tan_pos.le
    (cos_nonneg_of_mem_Icc ⟨(by linarith [pi_pos] : -(π / 2) ≤ 0).trans (by positivity),
      h.le_half_pi hj.le⟩)
  have hT := h.chord_nonneg
  obtain ⟨h1, h2⟩ := integral_ite_le
    (f := fun w => w ^ 2 * (tan (pieceLen J / 2) - pieceLen J / 2)) (by fun_prop)
    (fun w => by positivity) (tan η * cos (j * pieceLen J)) S
  refine ⟨h1, h2.trans_eq ?_⟩
  have := integral_quad 0 0 (tan (pieceLen J / 2) - pieceLen J / 2) h0
  have e : ∀ w : ℝ, w ^ 2 * (tan (pieceLen J / 2) - pieceLen J / 2) =
      0 + 0 * |w| + (tan (pieceLen J / 2) - pieceLen J / 2) * w ^ 2 := fun w => by ring
  simp only [e]
  rw [this]
  ring

theorem integrable_lossCut (h : Fine N J ε η s σ) (i : ℕ) : Integrable (lossCut J ε η σ i) := by
  by_cases hi : 0 < i ∧ i < J
  · exact (h.integral_lossCut hi.1 hi.2 univ).1
  · rw [lossCut_of_not hi]
    exact integrable_zero _ _ _

theorem measurable_lossCut (J : ℕ) (ε η σ : ℝ) (i : ℕ) : Measurable (lossCut J ε η σ i) := by
  have hw : Measurable (width J ε σ i) := by unfold width cutWidth; fun_prop
  by_cases hi : 0 < i ∧ i < J
  · have e : lossCut J ε η σ i = fun w =>
        if |w| ≤ reach J ε η σ i then width J ε σ i w else 0 := by
      ext w
      simp only [lossCut, hi, true_and]
    rw [e]
    exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) hw
      measurable_const
  · rw [lossCut_of_not hi]
    exact measurable_const

theorem measurable_fineSee (J : ℕ) (ε η s σ : ℝ) (j : ℕ) : Measurable (fineSee J ε η s σ j) := by
  have ht : Measurable tan := by
    have : tan = fun x => sin x / cos x := funext tan_eq_sin_div_cos
    rw [this]
    exact measurable_sin.div measurable_cos
  have h1 : Measurable fun w : ℝ => arcEnd η (|w| + s) :=
    continuous_arccos.measurable.comp
      ((ht.comp ((continuous_abs.measurable).add_const s)).div_const _)
  have h2 : Measurable (lossChord J η j) :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (by fun_prop) measurable_const
  unfold fineSee
  exact ((((measurable_cos.mul ((measurable_const.min h1).sub (measurable_const.min h1))).sub
    (measurable_lossCut J ε η σ j)).sub (measurable_lossCut J ε η σ (j + 1))).sub h2).sub_const _

/-- The total length seen on a level. -/
theorem sum_fineSee (h : Fine N J ε η s σ) {w : ℝ} (hw : |w| ≤ η - s) :
    ∑ j ∈ Finset.range J, fineSee J ε η s σ j w = cos w * arcEnd η (|w| + s) -
      2 * ∑ j ∈ Finset.range J, lossCut J ε η σ j w - ∑ j ∈ Finset.range J, lossChord J η j w -
      4 * J * σ := by
  have hΘ := h.arcEnd_mem hw
  have e1 : ∑ j ∈ Finset.range J, lossCut J ε η σ (j + 1) w =
      ∑ j ∈ Finset.range J, lossCut J ε η σ j w := by
    have h1 := Finset.sum_range_succ' (fun j => lossCut J ε η σ j w) J
    rw [Finset.sum_range_succ, lossCut_of_not (i := J) (by omega),
      lossCut_of_not (i := 0) (by omega)] at h1
    linarith
  have h2 := Finset.sum_range_sub
    (fun j : ℕ => min ((j : ℝ) * pieceLen J) (arcEnd η (|w| + s))) J
  rw [Nat.cast_zero, zero_mul, min_eq_left hΘ.1, h.mul_len, min_eq_right hΘ.2] at h2
  unfold fineSee
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, h2, e1, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

/-- The area seen in a sector. -/
theorem integral_fineSee (h : Fine N J ε η s σ) :
    IntegrableOn (fun w => cos w * arcEnd η (|w| + s) -
      2 * ∑ j ∈ Finset.range J, lossCut J ε η σ j w - ∑ j ∈ Finset.range J, lossChord J η j w -
      4 * J * σ) (Icc (-(η - s)) (η - s)) ∧
    2 * η - π * s - 2 * ∑ i ∈ Finset.range (J - 1), areaCut J ε η σ (i + 1) -
      2 / 3 * (tan (pieceLen J / 2) - pieceLen J / 2) * tan η ^ 3 *
        ∑ j ∈ Finset.range J, cos (j * pieceLen J) ^ 3 - 8 * J * σ * η ≤
      ∫ w in Icc (-(η - s)) (η - s), (cos w * arcEnd η (|w| + s) -
        2 * ∑ j ∈ Finset.range J, lossCut J ε η σ j w - ∑ j ∈ Finset.range J, lossChord J η j w -
        4 * J * σ) := by
  have hs := h.s_nonneg
  have hsη := h.s_lt
  have hσ := h.σ_pos
  obtain ⟨hc, harc⟩ := integral_arc_sym hs hsη
    (by linarith [h.η_le, h.σ_pos, pi_gt_three] : η < π / 2)
  set S := Icc (-(η - s)) (η - s) with hS
  have i1 : IntegrableOn (fun w => cos w * arcEnd η (|w| + s)) S := hc.integrableOn_Icc
  have i2 : IntegrableOn (fun w => 2 * ∑ j ∈ Finset.range J, lossCut J ε η σ j w) S :=
    ((integrable_finsetSum _ fun j _ => h.integrable_lossCut j).const_mul 2).integrableOn
  have i3 : IntegrableOn (fun w => ∑ j ∈ Finset.range J, lossChord J η j w) S :=
    (integrable_finsetSum _ fun j hj =>
      (h.integral_lossChord (Finset.mem_range.1 hj) univ).1).integrableOn
  have i4 : IntegrableOn (fun _ : ℝ => 4 * J * σ) S :=
    continuous_const.continuousOn.integrableOn_Icc
  have i5 : IntegrableOn (fun w => cos w * arcEnd η (|w| + s) -
      2 * ∑ j ∈ Finset.range J, lossCut J ε η σ j w) S := i1.sub i2
  have i6 : IntegrableOn (fun w => cos w * arcEnd η (|w| + s) -
      2 * ∑ j ∈ Finset.range J, lossCut J ε η σ j w -
        ∑ j ∈ Finset.range J, lossChord J η j w) S := i5.sub i3
  refine ⟨i6.sub i4, ?_⟩
  rw [integral_sub i6 i4, integral_sub i5 i3, integral_sub i1 i2,
    integral_const_mul, integral_finsetSum _ fun j _ => (h.integrable_lossCut j).integrableOn,
    integral_finsetSum _ fun j hj =>
      (h.integral_lossChord (Finset.mem_range.1 hj) univ).1.integrableOn]
  have e4 : ∫ _ in S, 4 * (J : ℝ) * σ ≤ 8 * J * σ * η := by
    rw [setIntegral_const, smul_eq_mul, hS, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    have : 0 ≤ (J : ℝ) * σ * s := by positivity
    linarith
  have e2 : ∑ j ∈ Finset.range J, ∫ w in S, lossCut J ε η σ j w ≤
      ∑ i ∈ Finset.range (J - 1), areaCut J ε η σ (i + 1) := by
    obtain ⟨n, hn⟩ : ∃ n, J = n + 1 := ⟨J - 1, by have := h.two_le; omega⟩
    have e : J - 1 = n := by omega
    rw [e]
    nth_rewrite 1 [hn]
    rw [Finset.sum_range_succ', lossCut_of_not (i := 0) (by omega)]
    simp only [integral_zero, add_zero]
    exact Finset.sum_le_sum fun i hi => (h.integral_lossCut (by omega)
      (by have := Finset.mem_range.1 hi; omega) S).2
  have e3 : ∑ j ∈ Finset.range J, ∫ w in S, lossChord J η j w ≤
      2 / 3 * (tan (pieceLen J / 2) - pieceLen J / 2) * tan η ^ 3 *
        ∑ j ∈ Finset.range J, cos (j * pieceLen J) ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj =>
      (h.integral_lossChord (Finset.mem_range.1 hj) S).2.trans_eq ?_
    ring
  linarith

end Fine

/-- **The fine covering count**, for all admissible parameters. -/
theorem area_ge_of_fine {F : IsometricFilling M} {N J : ℕ} {ε η s σ : ℝ}
    (hF : ProfileClose F ε) (h : Fine N J ε η s σ) {c : ℝ≥0∞}
    (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) :
    ENNReal.ofReal (N * (2 * η - π * s - 2 * ∑ i ∈ Finset.range (J - 1), areaCut J ε η σ (i + 1) -
      2 / 3 * (tan (pieceLen J / 2) - pieceLen J / 2) * tan η ^ 3 *
        ∑ j ∈ Finset.range J, cos (j * pieceLen J) ^ 3 - 8 * J * σ * η)) ≤
      c * μH[2] (univ : Set M) := by
  obtain ⟨hint, hle⟩ := h.integral_fineSee
  have hη : η ≤ 0.3927 := by linarith [h.η_le, h.σ_pos]
  refine area_of_sectors (J := J) (σ := σ) hF h.η_pos hη h.mul_η fun φ => ?_
  exact (ENNReal.ofReal_le_ofReal hle).trans (sector_of_slices F hc φ
    (Fine.measurable_fineSee J ε η s σ) (fun j hj w hw => fine_slice F h φ hj hw) hint
    fun w hw => (h.sum_fineSee hw).ge)

end Stability

end

end
