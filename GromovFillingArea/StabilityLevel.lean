/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.StabilityTilt
public import GromovFillingArea.StabilitySlab

/-!
# Tiles whose cuts depend on the level

All slabs of a sector use the same first coordinate, so slabs have no border losses. Hence every
slab can be cut into its own number of pieces for free. In `StabilitySlab` and `StabilityFine` all
slabs use the same cuts. Here slab `k` is cut into `J k` pieces of length `l k`. Slabs near the
middle of a sector are almost great circles and need few cuts.
-/

open MeasureTheory Metric Set Real
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace Stability

/-! ### Definitions -/

/-- Cosine of the lower end of piece `j`; there is no lower end for `j = 0`. -/
def levelLo (l : ℝ) (j : ℕ) : ℝ := if j = 0 then 2 else cos (j * l)

/-- Cosine of the upper end of piece `j` of `J`. -/
def levelHi (J : ℕ) (l : ℝ) (j : ℕ) : ℝ := if j + 1 = J then 0 else cos ((j + 1) * l)

/-- The angle of the rim point for piece `j` of length `l` and slab `k` of width `σ`. -/
def levelTilt (η σ l : ℝ) (j : ℕ) (k : ℤ) : ℝ :=
  tilt (max (-η) (k * σ)) ((j + 1 / 2) * l) (l / 2)

/-- The conditions on the pieces of the slab of level `w`. -/
structure Cuts (ε κ η s : ℝ) (J : ℕ) (l w : ℝ) : Prop where
  J_pos : 0 < J
  l_pos : 0 < l
  mul_le : J * l ≤ π / 2
  reach : arcEnd η (|w| + s) ≤ J * l
  cut : 2 ≤ J → ε ≤ κ * sin l ∧ 100 * ε ≤ sin l

/-- The parameters: `N` sectors of half-width `η`, side strips `s`, slabs `σ`, strips `ε'` at cuts,
and slab `k` cut into `J k` pieces of length `l k`. -/
structure Level (N : ℕ) (ε ε' κ η s σ : ℝ) (J : ℤ → ℕ) (l : ℤ → ℝ) : Prop where
  eps_pos : 0 < ε
  σ_pos : 0 < σ
  σ_le : σ ≤ 0.01 * ε
  η_pos : 0 < η
  η_le : η ≤ 0.26
  tan_le : tan η ≤ 0.26
  s_ge : ε ≤ s
  s_lt : s < η
  s_large : ε * (1 + sin η) < s * cos η ^ 3
  mul_η : N * η = π
  eps'_ge : ε * (1 + 4.6 * tan η + 10 * κ) ≤ ε'
  κ_nonneg : 0 ≤ κ
  cuts : ∀ w, |w| ≤ η - s → Cuts ε κ η s (J ⌊w / σ⌋) (l ⌊w / σ⌋) w

/-- The length seen by piece `j` on level `w`. -/
def levelPiece (ε' η s σ : ℝ) (J : ℕ) (l : ℝ) (j : ℕ) (w : ℝ) : ℝ :=
  cos w * (min ((j + 1 : ℕ) * l) (arcEnd η (|w| + s)) - min (j * l) (arcEnd η (|w| + s))) -
    (cutL j + cutR J j) * ε' - w ^ 2 * (tan (l / 2) - l / 2) - 4 * σ

/-! ### Lengths -/

/-- Lengths seen from the rim point of a slab, for a piece of any length. -/
theorem level_length {η σ l : ℝ} (hη : 0 < η) (hη' : η ≤ 0.3927) (hσ : 0 < σ) (hl : 0 < l) {j : ℕ}
    (hjl : ((j : ℝ) + 1) * l ≤ π / 2) {w : ℝ} (hw1 : |w| ≤ η) {A B : ℝ} (hA : j * l ≤ A)
    (hAB : A ≤ B) (hB : B ≤ (j + 1) * l) :
    |levelTilt η σ l j ⌊w / σ⌋| ≤ η ∧ |max (-η) (⌊w / σ⌋ * σ)| ≤ η ∧
    |w - max (-η) (⌊w / σ⌋ * σ)| ≤ σ ∧
    cos w * (B - A) - 2 * (1 - cos w) * (tan (l / 2) - l / 2) - 4 * σ ≤
      arcDist (levelTilt η σ l j ⌊w / σ⌋) w B - arcDist (levelTilt η σ l j ⌊w / σ⌋) w A := by
  have hπ := pi_gt_three
  have hw' := abs_le.1 hw1
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hl' : l ≤ π / 2 := by nlinarith
  have hjl0 : 0 ≤ (j : ℝ) * l := by positivity
  set m := ((j : ℝ) + 1 / 2) * l with hm
  set a := l / 2 with ha
  have e1 : m - a = j * l := by rw [hm, ha]; ring
  have e2 : m + a = (j + 1) * l := by rw [hm, ha]; ring
  have hsl : cos m / cos a ∈ Icc (0 : ℝ) 1 :=
    slope_mem (by positivity) (by linarith) (by linarith) (by linarith)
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
  refine ⟨(abs_tilt_le hsl (by linarith)).trans f5, f5, f6, ?_⟩
  change _ ≤ arcDist (tilt w' m a) w B - arcDist (tilt w' m a) w A
  linarith

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The points of the filling in sector `φ`, slab `k`, piece `j < J k`. -/
def levelTile (F : IsometricFilling M) (ε η σ : ℝ) (J : ℤ → ℕ) (l : ℤ → ℝ) (φ : ℝ) (j : ℕ)
    (k : ℤ) : Set M :=
  {_p | j < J k} ∩ (seen F ε (cell φ η (levelLo (l k) j) (levelHi (J k) (l k) j)) ∩
    {p | ⌊(π / 2 - anc F (φ + π / 2) p) / σ⌋ = k})

theorem measurableSet_levelTile (F : IsometricFilling M) (ε η σ : ℝ) (J : ℤ → ℕ) (l : ℤ → ℝ)
    (φ : ℝ) (j : ℕ) (k : ℤ) : MeasurableSet (levelTile F ε η σ J l φ j k) := by
  refine (MeasurableSet.const _).inter ((measurableSet_seen F ε (isOpen_cell _ _ _ _)).inter ?_)
  have h : Measurable fun p => ⌊(π / 2 - anc F (φ + π / 2) p) / σ⌋ :=
    Int.measurable_floor.comp
      (((lipschitz_anc F _).continuous.measurable.const_sub _).div_const _)
  exact h (measurableSet_singleton k)

variable {N : ℕ} {ε ε' κ η s σ : ℝ} {J : ℤ → ℕ} {l : ℤ → ℝ}

theorem Level.arcEnd_mem (h : Level N ε ε' κ η s σ J l) {w : ℝ} (hw : |w| ≤ η - s) :
    arcEnd η (|w| + s) ∈ Icc 0 (π / 2) := by
  have hπ := pi_gt_three
  have h1 := h.η_le
  have h2 : 0 < s := h.eps_pos.trans_le h.s_ge
  have h3 := h.η_pos
  refine ⟨arccos_nonneg _, arccos_le_pi_div_two.2 (div_nonneg ?_ ?_)⟩
  · exact tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) (by linarith)
  · exact tan_nonneg_of_nonneg_of_le_pi_div_two h3.le (by linarith)

theorem exists_level_point (F : IsometricFilling M) (h : Level N ε ε' κ η s σ J l) (φ : ℝ)
    {w θ : ℝ} (hw : |w| ≤ η - s) {j : ℕ} (hj : j < J ⌊w / σ⌋)
    (h1 : j * l ⌊w / σ⌋ + cutL j * ε' ≤ θ)
    (h2 : θ ≤ (j + 1) * l ⌊w / σ⌋ - cutR (J ⌊w / σ⌋) j * ε') (h3 : θ ≤ arcEnd η (|w| + s)) :
    ∃ p ∈ seen F ε (cell φ η (levelLo (l ⌊w / σ⌋) j) (levelHi (J ⌊w / σ⌋) (l ⌊w / σ⌋) j)),
      anc F (φ + π / 2) p = π / 2 - w ∧
      anc F (φ + levelTilt η σ (l ⌊w / σ⌋) j ⌊w / σ⌋) p =
        arcDist (levelTilt η σ (l ⌊w / σ⌋) j ⌊w / σ⌋) w θ := by
  have hπ := pi_gt_three
  have hε := h.eps_pos
  have hη := h.η_pos
  have hη' := h.η_le
  have hκ := h.κ_nonneg
  have hs : 0 < s := hε.trans_le h.s_ge
  have hc := h.cuts w hw
  set k := ⌊w / σ⌋ with hk
  have hl := hc.l_pos
  have hj1 : (j : ℝ) + 1 ≤ J k := by exact_mod_cast hj
  have hjl : ((j : ℝ) + 1) * l k ≤ π / 2 :=
    (mul_le_mul_of_nonneg_right hj1 hl.le).trans hc.mul_le
  have hj0 : 0 ≤ (j : ℝ) * l k := by positivity
  have hw1 : |w| ≤ η := by linarith
  have ht0 : 0 < tan η := tan_pos_of_pos_of_lt_pi_div_two hη (by linarith)
  have hε' : 0 ≤ ε' := le_trans (by positivity) h.eps'_ge
  have hL := mul_nonneg (cutL_nonneg j) hε'
  have hR := mul_nonneg (cutR_nonneg (J k) j) hε'
  have hθ0 : 0 ≤ θ := by linarith
  obtain ⟨b1, b2, b3, -⟩ := level_length hη (by linarith) h.σ_pos hl hjl hw1 (A := j * l k)
    le_rfl le_rfl (by linarith)
  have hηt : η ≤ tan η := le_tan hη.le (by linarith)
  have hw2 := abs_le.1 hw1
  have P : Piece ε (tan η) σ w (max (-η) (k * σ)) ((j + 1 / 2) * l k) (l k / 2) := by
    refine ⟨hε, h.tan_le, h.σ_le, by linarith, by linarith, ?_, ?_, b3, by positivity,
      by linarith, by linarith⟩
    · have mono : ∀ {x : ℝ}, -η ≤ x → x ≤ η → tan x ≤ tan η := fun {x} g1 g2 =>
        strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ g2
      refine abs_le.2 ⟨?_, mono hw2.1 hw2.2⟩
      have := mono (x := -w) (by linarith) (by linarith)
      rw [tan_neg] at this
      linarith
    · have := abs_sin_sub_le w 0
      rw [sin_zero, sub_zero, sub_zero] at this
      linarith [h.s_ge]
  have e1 : ((j : ℝ) + 1 / 2) * l k - l k / 2 = j * l k := by ring
  have e2 : ((j : ℝ) + 1 / 2) * l k + l k / 2 = (j + 1) * l k := by ring
  have hsin : ∀ {x : ℝ}, l k ≤ x → x ≤ π / 2 → 2 ≤ J k →
      ε ≤ κ * sin x ∧ 100 * ε ≤ sin x := fun {x} g1 g2 g3 => by
    obtain ⟨c1, c2⟩ := hc.cut g3
    have := sin_le_sin_of_le_of_le_pi_div_two (by linarith) g2 g1
    exact ⟨c1.trans (mul_le_mul_of_nonneg_left this hκ), c2.trans this⟩
  refine exists_mem_cell F φ hη (by linarith) b1 hs.le h.s_large (by linarith) hθ0 h3 ?_ ?_
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact Or.inl (ite_eq_left h0)
    · refine Or.inr fun yh xh hcl => ?_
      have h0' : (1 : ℝ) ≤ j := by exact_mod_cast h0
      have g1 : l k ≤ j * l k := le_mul_of_one_le_left hl.le h0'
      obtain ⟨c1, c2⟩ := hsin g1 (by linarith) (by omega)
      rw [cutL, ite_eq_right (by omega), one_mul] at h1
      have := P.cut_lower (κ := κ) hcl (by rw [e1]; linarith) (by rwa [e1]) (by rwa [e1])
        (by rw [e1]; linarith [h.eps'_ge]) (by rw [e2]; linarith)
      rw [levelLo, ite_eq_right (by omega)]
      rwa [e1] at this
  · by_cases h0 : j + 1 = J k
    · exact Or.inl (ite_eq_left h0)
    · refine Or.inr fun yh xh hcl => ?_
      obtain ⟨c1, c2⟩ := hsin (by linarith : l k ≤ (j + 1) * l k) hjl (by omega)
      rw [cutR, ite_eq_right h0, one_mul] at h2
      have := P.cut_upper (κ := κ) hcl (by rwa [e2]) (by rwa [e2]) (by rw [e1]; linarith)
        (by rw [e2]; linarith [h.eps'_ge])
      rw [levelHi, ite_eq_right h0]
      rwa [e2] at this

/-- **A piece of a slab at one level.** -/
theorem level_slice (F : IsometricFilling M) (h : Level N ε ε' κ η s σ J l) (φ : ℝ) {w : ℝ}
    (hw : |w| ≤ η - s) {j : ℕ} (hj : j < J ⌊w / σ⌋) :
    ENNReal.ofReal (levelPiece ε' η s σ (J ⌊w / σ⌋) (l ⌊w / σ⌋) j w) ≤
      volume {v | (π / 2 - w, v) ∈ (fun p => (anc F (φ + π / 2) p,
        anc F (φ + levelTilt η σ (l ⌊w / σ⌋) j ⌊w / σ⌋) p)) ''
          levelTile F ε η σ J l φ j ⌊w / σ⌋} := by
  have hπ := pi_gt_three
  have hε := h.eps_pos
  have hη := h.η_pos
  have hη' := h.η_le
  have hκ := h.κ_nonneg
  have hσ := h.σ_pos
  have hs : 0 < s := hε.trans_le h.s_ge
  have hc := h.cuts w hw
  have hΘ := h.arcEnd_mem hw
  have hw1 : |w| ≤ η := by linarith
  have hw' := abs_le.1 hw1
  have hcw : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcw1 := cos_le_one w
  set k := ⌊w / σ⌋ with hk
  have hl := hc.l_pos
  have hj1 : (j : ℝ) + 1 ≤ J k := by exact_mod_cast hj
  have hjl : ((j : ℝ) + 1) * l k ≤ π / 2 :=
    (mul_le_mul_of_nonneg_right hj1 hl.le).trans hc.mul_le
  have hj0 : 0 ≤ (j : ℝ) * l k := by positivity
  have ht0 : 0 < tan η := tan_pos_of_pos_of_lt_pi_div_two hη (by linarith)
  have hε' : 0 ≤ ε' := le_trans (by positivity) h.eps'_ge
  have hL := mul_nonneg (cutL_nonneg j) hε'
  have hR := mul_nonneg (cutR_nonneg (J k) j) hε'
  have hT : 0 ≤ tan (l k / 2) - l k / 2 := by
    have := le_tan (x := l k / 2) (by linarith) (by linarith)
    linarith
  have hwT : 0 ≤ w ^ 2 * (tan (l k / 2) - l k / 2) := by positivity
  have hjs : ((j + 1 : ℕ) : ℝ) * l k = (j + 1) * l k := by push_cast; ring
  set Θ := arcEnd η (|w| + s) with hΘd
  set V := {v | (π / 2 - w, v) ∈ (fun p => (anc F (φ + π / 2) p,
        anc F (φ + levelTilt η σ (l k) j k) p)) '' levelTile F ε η σ J l φ j k} with hV
  have zero : levelPiece ε' η s σ (J k) (l k) j w ≤ 0 →
      ENNReal.ofReal (levelPiece ε' η s σ (J k) (l k) j w) ≤ volume V := fun h0 => by
    rw [ENNReal.ofReal_of_nonpos h0]
    exact zero_le
  rcases le_or_gt Θ (j * l k) with h1 | h1
  · refine zero ?_
    unfold levelPiece
    rw [← hΘd, min_eq_right h1, min_eq_right (by rw [hjs]; linarith)]
    linarith
  set A := j * l k + cutL j * ε' with hA
  set B := min ((j + 1) * l k - cutR (J k) j * ε') Θ with hB
  have hmin : min ((j + 1 : ℕ) * l k) Θ ≤ B + cutR (J k) j * ε' := by
    rw [hB, ← min_add_add_right, sub_add_cancel, hjs]
    exact min_le_min le_rfl (by linarith)
  have hsee : levelPiece ε' η s σ (J k) (l k) j w ≤
      cos w * (B - A) - w ^ 2 * (tan (l k / 2) - l k / 2) - 4 * σ := by
    unfold levelPiece
    rw [← hΘd, min_eq_left h1.le]
    have k1 : cos w * (min ((j + 1 : ℕ) * l k) Θ - j * l k) ≤
        cos w * (B - A + (cutL j + cutR (J k) j) * ε') :=
      mul_le_mul_of_nonneg_left (by linarith) hcw.le
    have k2 : cos w * ((cutL j + cutR (J k) j) * ε') ≤ (cutL j + cutR (J k) j) * ε' :=
      mul_le_of_le_one_left (by linarith) hcw1
    linarith
  rcases lt_or_ge B A with h2 | hAB
  · refine zero (hsee.trans ?_)
    have : cos w * (B - A) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcw.le (by linarith)
    linarith
  obtain ⟨-, -, -, hlen⟩ := level_length hη (by linarith) hσ hl hjl hw1
    (by linarith : j * l k ≤ A) hAB ((min_le_left _ _).trans (by linarith))
  rw [← hk] at hlen
  have hsub : Icc (arcDist (levelTilt η σ (l k) j k) w A)
      (arcDist (levelTilt η σ (l k) j k) w B) ⊆ V := by
    have hcont : ContinuousOn (arcDist (levelTilt η σ (l k) j k) w) (Icc A B) :=
      (continuous_arccos.comp (by fun_prop)).continuousOn
    refine (intermediate_value_Icc hAB hcont).trans ?_
    rintro _ ⟨θ, ⟨t1, t2⟩, rfl⟩
    obtain ⟨p, hp, hp1, hp2⟩ := exists_level_point F h φ hw hj t1
      (t2.trans (min_le_left _ _)) (t2.trans (min_le_right _ _))
    refine ⟨p, ⟨hj, hp, ?_⟩, Prod.ext hp1 hp2⟩
    change ⌊(π / 2 - anc F (φ + π / 2) p) / σ⌋ = _
    rw [hp1, sub_sub_cancel]
  refine le_trans ?_ (measure_mono hsub)
  rw [Real.volume_Icc]
  refine ENNReal.ofReal_le_ofReal (hsee.trans (le_trans ?_ hlen))
  have k1 : 2 * (1 - cos w) ≤ w ^ 2 := by linarith [one_sub_sq_div_two_le_cos (x := w)]
  have := mul_le_mul_of_nonneg_right k1 hT
  linarith

/-! ### One sector -/

/-- The area of a set is at least the integral of the lengths of the slices of its image. -/
theorem area_of_slices (F : IsometricFilling M) {c : ℝ≥0∞}
    (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) (t₁ t₂ : ℝ) {A : Set M}
    (hA : MeasurableSet A) {L : Set ℝ} (hL : MeasurableSet L) {f : ℝ → ℝ}
    (hf : ∀ w ∈ L, ENNReal.ofReal (f w) ≤
      volume {v | (π / 2 - w, v) ∈ (fun p => (anc F t₁ p, anc F t₂ p)) '' A}) :
    ∫⁻ w in L, ENNReal.ofReal (f w) ≤ c * μH[2] A := by
  refine le_trans ?_ (hc t₁ t₂ _ hA)
  set I := (fun p => (anc F t₁ p, anc F t₂ p)) '' A with hI
  rw [← measure_toMeasurable I, Measure.volume_eq_prod,
    Measure.prod_apply (measurableSet_toMeasurable _ _),
    ← lintegral_sub_left_eq_self
      (fun u => volume (Prod.mk u ⁻¹' toMeasurable (volume.prod volume) I)) (π / 2)]
  refine (setLIntegral_mono' hL fun w hw => ?_).trans (setLIntegral_le_lintegral _ _)
  exact (hf w hw).trans (measure_mono fun v hv => subset_toMeasurable _ _ hv)

theorem measurable_levelPiece (ε' η s σ : ℝ) (J : ℕ) (l : ℝ) (j : ℕ) :
    Measurable (levelPiece ε' η s σ J l j) := by
  have ht : Measurable tan := by
    have : tan = fun x => sin x / cos x := funext tan_eq_sin_div_cos
    rw [this]
    exact measurable_sin.div measurable_cos
  have h1 : Measurable fun w : ℝ => arcEnd η (|w| + s) :=
    continuous_arccos.measurable.comp
      ((ht.comp ((continuous_abs.measurable).add_const s)).div_const _)
  unfold levelPiece
  exact (((measurable_cos.mul ((measurable_const.min h1).sub (measurable_const.min h1))).sub_const
    _).sub (by fun_prop)).sub_const _

/-- The total length seen on a level by `J` pieces of length `l`. -/
theorem sum_levelPiece {J : ℕ} {l w : ℝ} (hJ : 0 < J) (h0 : 0 ≤ arcEnd η (|w| + s))
    (h1 : arcEnd η (|w| + s) ≤ J * l) :
    ∑ j ∈ Finset.range J, levelPiece ε' η s σ J l j w = cos w * arcEnd η (|w| + s) -
      (2 * ((J : ℝ) - 1) * ε' + J * (w ^ 2 * (tan (l / 2) - l / 2)) + 4 * J * σ) := by
  have h2 := Finset.sum_range_sub (fun j : ℕ => min ((j : ℝ) * l) (arcEnd η (|w| + s))) J
  rw [Nat.cast_zero, zero_mul, min_eq_left h0, min_eq_right h1] at h2
  unfold levelPiece
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h2, ← Finset.sum_mul, sum_cuts hJ, Finset.sum_const, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- **A sector.** The loss on level `w` is at most `G w`. -/
theorem level_sector (F : IsometricFilling M) (h : Level N ε ε' κ η s σ J l) {c : ℝ≥0∞}
    (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) (φ : ℝ) {G : ℝ → ℝ}
    (hG : IntegrableOn G (Icc (-(η - s)) (η - s)))
    (hloss : ∀ w, |w| ≤ η - s → 2 * ((J ⌊w / σ⌋ : ℝ) - 1) * ε' +
      J ⌊w / σ⌋ * (w ^ 2 * (tan (l ⌊w / σ⌋ / 2) - l ⌊w / σ⌋ / 2)) + 4 * J ⌊w / σ⌋ * σ ≤ G w) :
    ENNReal.ofReal (2 * η - π * s - ∫ w in Icc (-(η - s)) (η - s), G w) ≤
      ∑' k : ℤ, ∑' j : ℕ, c * μH[2] (levelTile F ε η σ J l φ j k) := by
  have hs : 0 < s := h.eps_pos.trans_le h.s_ge
  obtain ⟨hc1, harc⟩ := integral_arc_sym hs.le h.s_lt
    (by linarith [h.η_le, pi_gt_three] : η < π / 2)
  set S := Icc (-(η - s)) (η - s) with hS
  have i1 : IntegrableOn (fun w => cos w * arcEnd η (|w| + s)) S := hc1.integrableOn_Icc
  have hU : S = ⋃ k : ℤ, slabLevels η s σ k := by
    ext w
    simp [slabLevels, hS]
  have hdisj : Pairwise (Function.onFun Disjoint (slabLevels η s σ)) := fun k l hkl =>
    Set.disjoint_left.2 fun w h1 h2 => hkl (h1.2.symm.trans h2.2)
  calc _ ≤ ENNReal.ofReal (∫ w in S, (cos w * arcEnd η (|w| + s) - G w)) := by
        rw [integral_sub i1 hG]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ∫⁻ w in S, ENNReal.ofReal (cos w * arcEnd η (|w| + s) - G w) :=
        ofReal_integral_le (i1.sub hG)
    _ = ∑' k : ℤ, ∫⁻ w in slabLevels η s σ k,
          ENNReal.ofReal (cos w * arcEnd η (|w| + s) - G w) := by
        rw [hU, lintegral_iUnion (measurableSet_slabLevels η s σ) hdisj]
    _ ≤ _ := by
        refine tsum_le_tsum fun k => ?_
        calc _ ≤ ∫⁻ w in slabLevels η s σ k, ∑ j ∈ Finset.range (J k),
              ENNReal.ofReal (levelPiece ε' η s σ (J k) (l k) j w) := by
              refine setLIntegral_mono' (measurableSet_slabLevels η s σ k) fun w hw => ?_
              obtain ⟨hw1, rfl⟩ := hw
              have hw2 : |w| ≤ η - s := abs_le.2 hw1
              have hcu := h.cuts w hw2
              refine le_trans (ENNReal.ofReal_le_ofReal ?_) (Finset.le_sum_of_subadditive _
                ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) _ _)
              rw [sum_levelPiece hcu.J_pos (h.arcEnd_mem hw2).1 hcu.reach]
              linarith [hloss w hw2]
          _ = ∑ j ∈ Finset.range (J k), ∫⁻ w in slabLevels η s σ k,
              ENNReal.ofReal (levelPiece ε' η s σ (J k) (l k) j w) :=
              lintegral_finsetSum _ fun j _ => (measurable_levelPiece _ _ _ _ _ _ j).ennreal_ofReal
          _ ≤ ∑ j ∈ Finset.range (J k), c * μH[2] (levelTile F ε η σ J l φ j k) := by
              refine Finset.sum_le_sum fun j hj => area_of_slices F hc (φ + π / 2)
                (φ + levelTilt η σ (l k) j k) (measurableSet_levelTile F ε η σ J l φ j k)
                (measurableSet_slabLevels η s σ k) fun w hw => ?_
              obtain ⟨hw1, rfl⟩ := hw
              exact level_slice F h φ (abs_le.2 hw1) (Finset.mem_range.1 hj)
          _ ≤ _ := sum_le_tsum _

/-! ### All sectors -/

theorem disjoint_levelTile {F : IsometricFilling M} (hF : ProfileClose F ε) (hη : 0 < η)
    (hη' : η ≤ 0.3927) (hN : N * η = π)
    (hl : ∀ k, (∃ w, |w| ≤ η - s ∧ ⌊w / σ⌋ = k) ∨ J k = 0)
    (hcut : ∀ w, |w| ≤ η - s → Cuts ε κ η s (J ⌊w / σ⌋) (l ⌊w / σ⌋) w) :
    Pairwise (Function.onFun Disjoint fun q : (Fin N × ℕ) × ℤ =>
      levelTile F ε η σ J l (2 * (q.1.1 : ℕ) * η) q.1.2 q.2) := by
  have hπ := pi_gt_three
  have sec : ∀ {i i' : ℕ} {lo hi lo' hi' : ℝ}, i < i' → i' < N →
      Disjoint (cell (2 * i * η) η lo hi) (cell (2 * i' * η) η lo' hi') :=
    fun {i i' lo hi lo' hi'} h1 h2 => by
      have h3 : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h1
      have h4 : (i' : ℝ) + 1 ≤ N := by exact_mod_cast h2
      have h6 := mul_le_mul_of_nonneg_right h3 hη.le
      have h7 := mul_le_mul_of_nonneg_right h4 hη.le
      have h8 : 0 ≤ (i : ℝ) * η := by positivity
      have := disjoint_cell_sector (φ := 2 * i * η) (ρ := 2 * i' * η - 2 * i * η)
        (lo := lo) (hi := hi) (lo' := lo') (hi' := hi') hη
        (by linarith) (by linarith) (by linarith)
      rwa [add_sub_cancel] at this
  have pie : ∀ {φ : ℝ} {k : ℤ} {j j' : ℕ}, j < j' → j' < J k →
      Disjoint (cell φ η (levelLo (l k) j) (levelHi (J k) (l k) j))
        (cell φ η (levelLo (l k) j') (levelHi (J k) (l k) j')) :=
    fun {φ k j j'} h1 h2 => by
      refine disjoint_cell_level ?_
      rw [levelLo, levelHi, ite_eq_right (by omega), ite_eq_right (by omega)]
      obtain ⟨w, hw, rfl⟩ := (hl k).resolve_right (by omega)
      have hcu := hcut w hw
      have h3 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h1
      have h4 : (j' : ℝ) ≤ J ⌊w / σ⌋ := by exact_mod_cast h2.le
      have h5 := mul_le_mul_of_nonneg_right h3 hcu.l_pos.le
      have h6 := mul_le_mul_of_nonneg_right h4 hcu.l_pos.le
      have h7 := hcu.l_pos
      exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [hcu.mul_le]) h5
  rintro ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩ hne
  change Disjoint (levelTile F ε η σ J l (2 * (i : ℕ) * η) j k)
    (levelTile F ε η σ J l (2 * (i' : ℕ) * η) j' k')
  rcases lt_trichotomy (i : ℕ) i' with h1 | h1 | h1
  · exact (disjoint_seen hF (sec h1 i'.2)).mono (inter_subset_right.trans inter_subset_left)
      (inter_subset_right.trans inter_subset_left)
  · obtain rfl : i = i' := Fin.ext h1
    refine Set.disjoint_left.2 fun p hp hp' => ?_
    obtain rfl : k = k' := hp.2.2.symm.trans hp'.2.2
    rcases lt_trichotomy j j' with h2 | h2 | h2
    · exact Set.disjoint_left.1 (disjoint_seen hF (pie h2 hp'.1)) hp.2.1 hp'.2.1
    · exact hne (by rw [h2])
    · exact Set.disjoint_left.1 (disjoint_seen hF (pie h2 hp.1)) hp'.2.1 hp.2.1
  · exact ((disjoint_seen hF (sec h1 i.2)).mono (inter_subset_right.trans inter_subset_left)
      (inter_subset_right.trans inter_subset_left)).symm

/-- **The covering count** for tiles whose cuts depend on the level. -/
theorem area_ge_of_level {F : IsometricFilling M} (hF : ProfileClose F ε)
    (h : Level N ε ε' κ η s σ J l) {c : ℝ≥0∞}
    (hl : ∀ k, (∃ w, |w| ≤ η - s ∧ ⌊w / σ⌋ = k) ∨ J k = 0)
    (hc : ∀ (t₁ t₂ : ℝ) (A : Set M), MeasurableSet A →
      volume ((fun p => (anc F t₁ p, anc F t₂ p)) '' A) ≤ c * μH[2] A) {G : ℝ → ℝ}
    (hG : IntegrableOn G (Icc (-(η - s)) (η - s)))
    (hloss : ∀ w, |w| ≤ η - s → 2 * ((J ⌊w / σ⌋ : ℝ) - 1) * ε' +
      J ⌊w / σ⌋ * (w ^ 2 * (tan (l ⌊w / σ⌋ / 2) - l ⌊w / σ⌋ / 2)) + 4 * J ⌊w / σ⌋ * σ ≤ G w) :
    ENNReal.ofReal (N * (2 * η - π * s - ∫ w in Icc (-(η - s)) (η - s), G w)) ≤
      c * μH[2] (univ : Set M) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc _ = ∑ i : Fin N, ENNReal.ofReal
        (2 * η - π * s - ∫ w in Icc (-(η - s)) (η - s), G w) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i : Fin N, ∑' k : ℤ, ∑' j : ℕ,
        c * μH[2] (levelTile F ε η σ J l (2 * (i : ℕ) * η) j k) :=
        Finset.sum_le_sum fun i _ => level_sector F h hc _ hG hloss
    _ = ∑' q : (Fin N × ℕ) × ℤ,
        c * μH[2] (levelTile F ε η σ J l (2 * (q.1.1 : ℕ) * η) q.1.2 q.2) := by
        rw [tsum_prod', tsum_prod', tsum_fintype]
        exact Finset.sum_congr rfl fun i _ => tsum_comm
    _ = c * μH[2] (⋃ q : (Fin N × ℕ) × ℤ,
        levelTile F ε η σ J l (2 * (q.1.1 : ℕ) * η) q.1.2 q.2) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion
          (disjoint_levelTile hF h.η_pos (by linarith [h.η_le]) h.mul_η hl h.cuts)
          fun q => measurableSet_levelTile F ε η σ J l _ _ _]
    _ ≤ _ := by gcongr; exact subset_univ _

end Stability

end

end
