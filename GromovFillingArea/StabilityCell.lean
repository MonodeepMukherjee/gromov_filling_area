/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.StabilityArc

/-!
# Cells of the hemisphere and the points of a filling that belong to them

* `seen F ε U` is the set of points of the filling all of whose partners on the hemisphere lie over
  the open set `U` of the disk. These sets are measurable, and disjoint for disjoint `U`.
* `cell φ η lo hi` is the part of the disk with longitude within `η` of `φ` and, along the level
  arcs of the distance to `φ + π/2`, cosine between `hi` and `lo`.
* `exists_mem_cell`: every point of a cell that is a little inside is the exact image, for the
  distances to `φ + π/2` and `φ + β`, of a point of the filling that belongs to the cell.
-/

open MeasureTheory Metric Set Real

@[expose] public section

noncomputable section

namespace Stability

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-! ### Points whose partners lie in a given set -/

/-- The point `(a, b)` of the disk is a partner of `p` up to `ε`. -/
def Near (F : IsometricFilling M) (ε : ℝ) (p : M) (a b : ℝ) : Prop :=
  a ^ 2 + b ^ 2 ≤ 1 ∧
    ∀ t : ℝ, |dist (F.ι (t : Circle2Pi)) p - arccos (a * cos t + b * sin t)| ≤ ε

/-- The points all of whose partners lie in `U`. -/
def seen (F : IsometricFilling M) (ε : ℝ) (U : Set (ℝ × ℝ)) : Set M :=
  {p | ∀ a b, Near F ε p a b → (a, b) ∈ U}

theorem measurableSet_seen (F : IsometricFilling M) (ε : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    MeasurableSet (seen F ε U) := by
  set C : Set (M × (ℝ × ℝ)) := {q | Near F ε q.1 q.2.1 q.2.2} ∩ {q | q.2 ∈ Uᶜ} with hC
  have hcl : IsClosed C := by
    refine IsClosed.inter ?_ (hU.isClosed_compl.preimage continuous_snd)
    have e : {q : M × (ℝ × ℝ) | Near F ε q.1 q.2.1 q.2.2} =
        {q | q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1} ∩ ⋂ t : ℝ, {q | |dist (F.ι (t : Circle2Pi)) q.1 -
          arccos (q.2.1 * cos t + q.2.2 * sin t)| ≤ ε} := by
      ext q
      simp [Near]
    rw [e]
    refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
      (isClosed_iInter fun t => isClosed_le ?_ continuous_const)
    exact ((continuous_const.dist continuous_fst).sub
      (continuous_arccos.comp (by fun_prop))).abs
  have hcomp : IsCompact C := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ.prod ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))) hcl ?_
    rintro ⟨p, a, b⟩ ⟨⟨h, -⟩, -⟩
    simp only at h
    exact ⟨mem_univ _, abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg b])),
      abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg a]))⟩
  have e : seen F ε U = (Prod.fst '' C)ᶜ := by
    ext p
    simp only [seen, mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and, hC,
      mem_inter_iff]
    constructor
    · rintro h ⟨p', a, b⟩ ⟨h1, h2⟩ rfl
      exact h2 (h a b h1)
    · intro h a b h1
      by_contra h2
      exact h (p, a, b) ⟨h1, h2⟩ rfl
  rw [e]
  exact (hcomp.image continuous_fst).isClosed.measurableSet.compl

theorem disjoint_seen {F : IsometricFilling M} {ε : ℝ} (hF : ProfileClose F ε)
    {U V : Set (ℝ × ℝ)} (h : Disjoint U V) : Disjoint (seen F ε U) (seen F ε V) := by
  rw [Set.disjoint_left]
  intro p hU hV
  obtain ⟨a, b, hab, hd⟩ := exists_partner hF p
  exact Set.disjoint_left.1 h (hU a b ⟨hab, hd⟩) (hV a b ⟨hab, hd⟩)

/-! ### Cells -/

/-- The coordinate towards `φ`. -/
def cy (φ : ℝ) (q : ℝ × ℝ) : ℝ := q.1 * cos φ + q.2 * sin φ

/-- The coordinate towards `φ + π/2`. -/
def cx (φ : ℝ) (q : ℝ × ℝ) : ℝ := -q.1 * sin φ + q.2 * cos φ

/-- The part of the disk with longitude within `η` of `φ` and level cosine between `hi`, `lo`. -/
def cell (φ η lo hi : ℝ) : Set (ℝ × ℝ) :=
  {q | |cx φ q| * cos η < cy φ q * sin η ∧ √(1 - cx φ q ^ 2) * hi < cy φ q ∧
    cy φ q < √(1 - cx φ q ^ 2) * lo}

theorem isOpen_cell (φ η lo hi : ℝ) : IsOpen (cell φ η lo hi) := by
  have hy : Continuous (cy φ) := by unfold cy; fun_prop
  have hx : Continuous (cx φ) := by unfold cx; fun_prop
  have hr : Continuous fun q => √(1 - cx φ q ^ 2) := by fun_prop
  exact (isOpen_lt (hx.abs.mul continuous_const) (hy.mul continuous_const)).inter
    ((isOpen_lt (hr.mul continuous_const) hy).inter (isOpen_lt hy (hr.mul continuous_const)))

theorem disjoint_cell_level {φ η lo hi lo' hi' : ℝ} (h : lo' ≤ hi) :
    Disjoint (cell φ η lo hi) (cell φ η lo' hi') := by
  rw [Set.disjoint_left]
  rintro q ⟨-, h1, -⟩ ⟨-, -, h2⟩
  linarith [mul_le_mul_of_nonneg_left h (sqrt_nonneg (1 - cx φ q ^ 2))]

/-- Different sectors are disjoint. -/
theorem disjoint_cell_sector {φ ρ η lo hi lo' hi' : ℝ} (hη : 0 < η) (hη' : η < π / 2)
    (h1 : 2 * η ≤ ρ) (h2 : ρ ≤ 2 * π - 2 * η) :
    Disjoint (cell φ η lo hi) (cell (φ + ρ) η lo' hi') := by
  rw [Set.disjoint_left]
  rintro q ⟨hq, -, -⟩ ⟨hq', -, -⟩
  have hc : 0 < cos η := cos_pos_of_mem_Ioo ⟨by linarith, hη'⟩
  have hy : cy (φ + ρ) q = cy φ q * cos ρ + cx φ q * sin ρ := by
    unfold cy cx
    rw [cos_add, sin_add]
    ring
  have hx : cx (φ + ρ) q = -cy φ q * sin ρ + cx φ q * cos ρ := by
    unfold cy cx
    rw [cos_add, sin_add]
    ring
  rw [hx, hy] at hq'
  generalize cx φ q = x at *
  generalize cy φ q = y at *
  have a1 : 0 < y * sin η - x * cos η := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self x) hc.le]
  have a2 : 0 < y * sin η + x * cos η := by
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs x) hc.le]
  have b1 : 0 < (y * cos ρ + x * sin ρ) * sin η - (-y * sin ρ + x * cos ρ) * cos η := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (-y * sin ρ + x * cos ρ)) hc.le]
  have b2 : 0 < (y * cos ρ + x * sin ρ) * sin η + (-y * sin ρ + x * cos ρ) * cos η := by
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs (-y * sin ρ + x * cos ρ)) hc.le]
  have hs2 : 0 < sin (2 * η) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have E := sin_sq_add_cos_sq η
  rcases le_total ρ π with h | h
  · have s1 : 0 ≤ sin ρ := sin_nonneg_of_nonneg_of_le_pi (by linarith) h
    have s2 : sin (2 * η - ρ) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have e : ((y * cos ρ + x * sin ρ) * sin η + (-y * sin ρ + x * cos ρ) * cos η) * sin (2 * η) =
        (y * sin η + x * cos η) * sin (2 * η - ρ) - (y * sin η - x * cos η) * sin ρ := by
      rw [sin_sub, sin_two_mul, cos_two_mul]
      linear_combination (2 * x * cos η * sin ρ) * E
    have := mul_pos b2 hs2
    nlinarith [mul_nonneg a1.le s1, mul_nonneg a2.le (neg_nonneg.2 s2)]
  · have s1 : sin ρ ≤ 0 := by
      have := sin_nonneg_of_nonneg_of_le_pi (x := ρ - π) (by linarith) (by linarith)
      rw [sin_sub_pi] at this
      linarith
    have s2 : sin (2 * η + ρ) ≤ 0 := by
      have := sin_nonneg_of_nonneg_of_le_pi (x := 2 * η + ρ - π) (by linarith) (by linarith)
      rw [sin_sub_pi] at this
      linarith
    have e : ((y * cos ρ + x * sin ρ) * sin η - (-y * sin ρ + x * cos ρ) * cos η) * sin (2 * η) =
        (y * sin η - x * cos η) * sin (2 * η + ρ) + (y * sin η + x * cos η) * sin ρ := by
      rw [sin_add, sin_two_mul, cos_two_mul]
      linear_combination (2 * x * cos η * sin ρ) * E
    have := mul_pos b1 hs2
    nlinarith [mul_nonneg a1.le (neg_nonneg.2 s2), mul_nonneg a2.le (neg_nonneg.2 s1)]

/-! ### Margins -/

/-- Cosines of close angles, with the sine as a factor. -/
theorem abs_cos_sub_le_mul {A B ε : ℝ} (h : |A - B| ≤ ε) (hs : 0 ≤ sin A) :
    |cos A - cos B| ≤ ε * (sin A + ε) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h
  have e : cos A - cos B = 2 * sin ((A - B) / 2) * (-sin ((A + B) / 2)) := by
    rw [cos_sub_cos]; ring
  have h1 : |2 * sin ((A - B) / 2)| ≤ ε := by
    rw [abs_mul, abs_two]
    have := abs_sin_sub_le ((A - B) / 2) 0
    rw [sin_zero, sub_zero, sub_zero, abs_div, abs_two] at this
    linarith
  have h2 : |(-sin ((A + B) / 2))| ≤ sin A + ε := by
    rw [abs_neg]
    have h3 := abs_sin_sub_le ((A + B) / 2) A
    rw [show (A + B) / 2 - A = -((A - B) / 2) by ring, abs_neg, abs_div, abs_two] at h3
    have h4 := abs_sub_abs_le_abs_sub (sin ((A + B) / 2)) (sin A)
    rw [abs_of_nonneg hs] at h4
    linarith
  rw [e, abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) hε

/-- Difference of cosines on the first quadrant. -/
theorem cos_gap {c θ : ℝ} (hc : 0 ≤ c) (h : c ≤ θ) (hθ : θ ≤ π / 2) :
    (θ - c) / 2 * (sin c + sin θ) ≤ cos c - cos θ := by
  have hπ := pi_pos
  set g := (θ - c) / 2 with hg
  set m := (θ + c) / 2 with hm
  have e1 : cos c - cos θ = 2 * sin m * sin g := by
    rw [cos_sub_cos, show (c + θ) / 2 = m by rw [hm]; ring,
      show (c - θ) / 2 = -g by rw [hg]; ring, sin_neg]
    ring
  have e2 : sin c + sin θ = 2 * sin m * cos g := by
    rw [show c = m - g by rw [hm, hg]; ring, show θ = m + g by rw [hm, hg]; ring, sin_sub, sin_add]
    ring
  have hg0 : 0 ≤ g := by linarith
  have hcg : 0 < cos g := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : g * cos g ≤ sin g := by
    have := le_tan hg0 (by linarith)
    rwa [tan_eq_sin_div_cos, le_div_iff₀ hcg] at this
  have h2 : 0 ≤ sin m := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

/-- What a partner `(yh, xh)` of an exactly placed point knows about the point `θ` of the arc. -/
structure Close (ε β w θ yh xh : ℝ) : Prop where
  disk : yh ^ 2 + xh ^ 2 ≤ 1
  level : |sin w - xh| ≤ ε
  dist : |arcDist β w θ - arccos (yh * cos β + xh * sin β)| ≤ ε

theorem arcDist_cos_sin {β w θ : ℝ} (hw : 0 ≤ cos w) (hθ : 0 ≤ sin θ) :
    cos (arcDist β w θ) = cos w * cos θ * cos β + sin w * sin β ∧
      sin (arcDist β w θ) ≤ cos w * sin θ + |sin w| + |sin β| := by
  have hid : 1 - (cos w * cos θ * cos β + sin w * sin β) ^ 2 =
      (cos w * sin θ) ^ 2 + (sin w * cos β - cos w * cos θ * sin β) ^ 2 := by
    linear_combination (-cos w ^ 2) * sin_sq_add_cos_sq θ - sin_sq_add_cos_sq w -
      (cos w ^ 2 * cos θ ^ 2 + sin w ^ 2) * sin_sq_add_cos_sq β
  have h2 := abs_le.1 ((abs_le_one_iff_mul_self_le_one
    (a := cos w * cos θ * cos β + sin w * sin β)).2
      (by nlinarith [sq_nonneg (cos w * sin θ),
        sq_nonneg (sin w * cos β - cos w * cos θ * sin β)]))
  refine ⟨cos_arccos h2.1 h2.2, ?_⟩
  have hz : 0 ≤ cos w * sin θ := mul_nonneg hw hθ
  have h3 : |sin w * cos β - cos w * cos θ * sin β| ≤ |sin w| + |sin β| := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one β)
    · rw [abs_mul, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one w)).trans (abs_cos_le_one θ)
  rw [arcDist, sin_arccos, hid]
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h4 := sq_abs (sin w * cos β - cos w * cos θ * sin β)
  have h5 := abs_nonneg (sin w * cos β - cos w * cos θ * sin β)
  rw [← h4, add_assoc]
  generalize |sin w * cos β - cos w * cos θ * sin β| = P at *
  generalize |sin w| + |sin β| = Q at *
  nlinarith [mul_nonneg hz (h5.trans h3)]

theorem Close.cos_partner {ε β w θ yh xh : ℝ} (h : Close ε β w θ yh xh) :
    cos (arccos (yh * cos β + xh * sin β)) = yh * cos β + xh * sin β := by
  have h1 := abs_le.1 ((abs_le_one_iff_mul_self_le_one (a := yh * cos β + xh * sin β)).2
    (by nlinarith [lin_sq_le yh xh β, h.disk]))
  exact cos_arccos h1.1 h1.2

/-- Error of the coordinate along the arc. -/
theorem Close.abs_sub_le {ε β w θ yh xh E : ℝ} (h : Close ε β w θ yh xh) (hw : 0 ≤ cos w)
    (hθ : 0 ≤ sin θ) (hβ : 0 ≤ cos β)
    (hE : |cos (arcDist β w θ) - cos (arccos (yh * cos β + xh * sin β))| ≤ E) :
    |cos w * cos θ - yh| * cos β ≤ E + ε * |sin β| := by
  rw [h.cos_partner, (arcDist_cos_sin hw hθ).1] at hE
  have e : (cos w * cos θ - yh) * cos β = (cos w * cos θ * cos β + sin w * sin β -
      (yh * cos β + xh * sin β)) - (sin w - xh) * sin β := by ring
  calc |cos w * cos θ - yh| * cos β = |(cos w * cos θ - yh) * cos β| := by
        rw [abs_mul, abs_of_nonneg hβ]
    _ ≤ _ := by
        rw [e]
        refine (abs_sub _ _).trans (add_le_add hE ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right h.level (abs_nonneg _)

/-- **Side margin.** -/
theorem Close.side {ε β w θ yh xh η s : ℝ} (h : Close ε β w θ yh xh) (hη : 0 < η)
    (hη' : η < π / 2) (hβ : |β| ≤ η) (hs0 : 0 ≤ s) (hs : ε * (1 + sin η) < s * cos η ^ 3)
    (hw : |w| + s ≤ η) (hθ0 : 0 ≤ θ) (hθ : θ ≤ arcEnd η (|w| + s)) :
    |xh| * cos η < yh * sin η := by
  have hπ := pi_pos
  have hw0 := abs_nonneg w
  have hcη : 0 < cos η := cos_pos_of_mem_Ioo ⟨by linarith, hη'⟩
  have hsη : 0 < sin η := sin_pos_of_pos_of_lt_pi hη (by linarith)
  have hcw' : 0 < cos (|w| + s) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcw : cos (|w| + s) ≤ cos w := by
    rw [← cos_abs w]
    exact cos_le_cos_of_nonneg_of_le_pi hw0 (by linarith) (by linarith)
  have hcβ : cos η ≤ cos β := by
    rw [← cos_abs β]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hβ
  have hsβ : |sin β| ≤ sin η := by
    rw [abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg β]) hη'.le hβ
  have hsw : |sin w| = sin |w| := abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)
  have htη : 0 < tan η := tan_pos_of_pos_of_lt_pi_div_two hη hη'
  have ht0 : 0 ≤ tan (|w| + s) := tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  have ht1 : tan (|w| + s) ≤ tan η := by
    rcases hw.eq_or_lt with h1 | h1
    · rw [h1]
    · exact (tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) hη' h1).le
  have hq0 : 0 ≤ tan (|w| + s) / tan η := by positivity
  have hend : arcEnd η (|w| + s) ≤ π / 2 := arccos_le_pi_div_two.2 hq0
  -- the point is inside the sector with a margin
  have hθc : tan (|w| + s) / tan η ≤ cos θ := by
    have := cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith) hθ
    rwa [arcEnd, cos_arccos (by linarith) ((div_le_one htη).2 ht1)] at this
  have hθ' : sin (|w| + s) * cos η ≤ cos (|w| + s) * cos θ * sin η := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_div_div_eq, div_le_iff₀ (by positivity)] at hθc
    linarith
  have hcθ : 0 ≤ cos θ := hq0.trans hθc
  have k1 : sin |w| + s * cos η ≤ sin (|w| + s) := by
    have k := sin_sub_le (a := |w| + s) hs0 (by linarith) (by linarith)
    rw [add_sub_cancel_right] at k
    have : s * cos η ≤ s * cos (|w| + s) := by
      gcongr
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hw
    linarith
  have k2 : (sin |w| + s * cos η) * cos η ≤ cos w * cos θ * sin η := by
    calc _ ≤ sin (|w| + s) * cos η := by gcongr
      _ ≤ _ := hθ'
      _ ≤ _ := by gcongr
  -- errors
  have hε : 0 ≤ ε := (abs_nonneg _).trans h.level
  have k3 : |xh| ≤ sin |w| + ε := by
    have := abs_sub_abs_le_abs_sub xh (sin w)
    rw [abs_sub_comm] at this
    linarith [h.level]
  have k4 := h.abs_sub_le (hcw'.le.trans hcw)
    (sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)) (hcη.le.trans hcβ)
    ((abs_cos_sub_le _ _).trans h.dist)
  have k5 : (cos w * cos θ - yh) * cos η ≤ ε * (1 + sin η) := by
    have k6 : |cos w * cos θ - yh| * cos η ≤ |cos w * cos θ - yh| * cos β := by gcongr
    have k7 : (cos w * cos θ - yh) * cos η ≤ |cos w * cos θ - yh| * cos η := by
      gcongr
      exact le_abs_self _
    have k8 : ε * |sin β| ≤ ε * sin η := by gcongr
    linarith
  refine lt_of_mul_lt_mul_right ?_ hcη.le
  have k9 := mul_le_mul_of_nonneg_right k5 hsη.le
  have k10 := mul_le_mul_of_nonneg_right k2 hcη.le
  have k11 : |xh| * cos η * cos η ≤ (sin |w| + ε) * cos η * cos η := by gcongr
  have k12 : ε * cos η * cos η + ε * (1 + sin η) * sin η = ε * (1 + sin η) := by
    linear_combination ε * sin_sq_add_cos_sq η
  linarith

/-- The radius of the level of a partner. -/
theorem abs_radius_sub_le {ε w xh η : ℝ} (h : |sin w - xh| ≤ ε) (hη : η ≤ 0.25) (hε : ε ≤ 0.03)
    (hw : |w| ≤ η) : |√(1 - xh ^ 2) - cos w| ≤ ε * ((2 * η + ε) * 0.556) := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans h
  have h0 := abs_nonneg w
  have hcw : 0.96 ≤ cos w := by
    have := one_sub_sq_div_two_le_cos (x := w)
    nlinarith [sq_abs w]
  have hsw : |sin w| ≤ η := by
    have := abs_sin_sub_le w 0
    rw [sin_zero, sub_zero, sub_zero] at this
    linarith
  have hx : |xh| ≤ η + ε := by
    have := abs_sub_abs_le_abs_sub xh (sin w)
    rw [abs_sub_comm] at this
    linarith
  have hx2 : xh ^ 2 ≤ 0.0784 := by
    rw [← sq_abs]
    calc |xh| ^ 2 ≤ 0.28 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      _ = _ := by norm_num
  have hR : 0.9 ≤ √(1 - xh ^ 2) := le_sqrt_of_sq_le (by linarith)
  have hR2 : √(1 - xh ^ 2) ^ 2 = 1 - xh ^ 2 := sq_sqrt (by linarith)
  set R := √(1 - xh ^ 2)
  have h1 : |R - cos w| * 1.8 ≤ |sin w - xh| * |sin w + xh| := by
    rw [← abs_mul, show (sin w - xh) * (sin w + xh) = (R - cos w) * (R + cos w) by
      linear_combination sin_sq_add_cos_sq w - hR2, abs_mul,
      abs_of_pos (by linarith : 0 < R + cos w)]
    gcongr
    linarith
  have h2 : |sin w + xh| ≤ 2 * η + ε := (abs_add_le _ _).trans (by linarith)
  have h3 : |sin w - xh| * |sin w + xh| ≤ ε * (2 * η + ε) := by gcongr
  have h4 : 0 ≤ ε * (2 * η + ε) := (by positivity : 0 ≤ |sin w - xh| * |sin w + xh|).trans h3
  linarith

/-- **Margin at a cut** `c` of the arcs. -/
theorem Close.cut {ε β w θ yh xh η c : ℝ} (h : Close ε β w θ yh xh) (hε : 0 < ε)
    (hη : η ≤ 0.2) (hβ : |β| ≤ η) (hw : |w| ≤ η) (hεη : ε ≤ 0.12 * η) (hc0 : 0 ≤ c)
    (hc : c ≤ π / 2) (hcs : 3.58 * η ≤ sin c) (hθ0 : 0 ≤ θ) (hθ : θ ≤ π / 2) :
    (c + 2.5 * ε ≤ θ → yh < √(1 - xh ^ 2) * cos c) ∧
      (θ ≤ c - 2.5 * ε → √(1 - xh ^ 2) * cos c < yh) := by
  have hπ := pi_pos
  have small : ∀ {v : ℝ}, |v| ≤ η → 0.98 ≤ cos v ∧ |sin v| ≤ η := fun {v} hv => by
    have h1 := one_sub_sq_div_two_le_cos (x := v)
    have h2 := abs_sin_sub_le v 0
    rw [sin_zero, sub_zero, sub_zero] at h2
    exact ⟨by nlinarith [sq_abs v, abs_nonneg v], h2.trans hv⟩
  obtain ⟨cw, sw⟩ := small hw
  obtain ⟨cb, sb⟩ := small hβ
  have hsθ : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hcc : 0 ≤ cos c := cos_nonneg_of_mem_Icc ⟨by linarith, hc⟩
  have r1 := abs_radius_sub_le h.level (by linarith) (by linarith) hw
  have hA := arcDist_cos_sin (β := β) (by linarith : 0 ≤ cos w) hsθ
  have r2 := h.abs_sub_le (by linarith) hsθ (by linarith)
    (abs_cos_sub_le_mul h.dist (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)))
  have r3 : |cos w * cos θ - yh| ≤ ε * ((sin θ + 3 * η + ε) * 1.021) := by
    have t1 : cos w * sin θ ≤ sin θ := mul_le_of_le_one_left hsθ (cos_le_one w)
    have t2 : |cos w * cos θ - yh| * 0.98 ≤ ε * (sin θ + 3 * η + ε) := by
      calc _ ≤ |cos w * cos θ - yh| * cos β := by gcongr
        _ ≤ _ := r2
        _ = ε * (sin (arcDist β w θ) + ε + |sin β|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hA.2]) hε.le
    have t3 : 0 ≤ ε * (sin θ + 3 * η + ε) :=
      (by positivity : 0 ≤ |cos w * cos θ - yh| * 0.98).trans t2
    linarith
  have r4 : |√(1 - xh ^ 2) * cos c - cos w * cos c| ≤ ε * ((2 * η + ε) * 0.556) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hcc]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cos_le_one c)).trans r1
  have r5 : ε * ((sin θ + 3 * η + ε) * 1.021) + ε * ((2 * η + ε) * 0.556) <
      0.98 * (2.5 * ε / 2 * (sin c + sin θ)) := by
    have : 0 < ε * (0.98 * 1.25 * (sin c + sin θ) - (sin θ + 3 * η + ε) * 1.021 -
        (2 * η + ε) * 0.556) := by
      refine mul_pos hε ?_
      linarith
    linarith
  have hS : 0 ≤ sin c + sin θ := by linarith
  have gap : ∀ {g G : ℝ}, 2.5 * ε ≤ g → g / 2 * (sin c + sin θ) ≤ G →
      0.98 * (2.5 * ε / 2 * (sin c + sin θ)) ≤ cos w * G := fun {g G} h1 h2 => by
    have h3 : 2.5 * ε / 2 * (sin c + sin θ) ≤ G := le_trans (by gcongr) h2
    have h4 : 0 ≤ 2.5 * ε / 2 * (sin c + sin θ) := by positivity
    exact mul_le_mul cw h3 h4 (by linarith)
  have e3 := abs_le.1 r3
  have e4 := abs_le.1 r4
  constructor
  · intro hle
    have := gap (by linarith : 2.5 * ε ≤ θ - c) (cos_gap hc0 (by linarith) hθ)
    linarith
  · intro hle
    have := gap (by linarith : 2.5 * ε ≤ c - θ)
      ((by rw [add_comm (sin c)] : _ = _).le.trans (cos_gap hθ0 (by linarith) hc))
    linarith

/-! ### Covering with a tilted pair of rim points -/

/-- **Covering, exact on the rim**, for the distances to `φ + β` and `φ + π/2`. -/
theorem exists_anc_tilt (F : IsometricFilling M) (φ : ℝ) {β X Y : ℝ} (hβ : 0 < cos β)
    (h : Y ^ 2 + X ^ 2 ≤ 1) :
    ∃ p, anc F (φ + π / 2) p = arccos X ∧ anc F (φ + β) p = arccos (Y * cos β + X * sin β) := by
  let f : M → ℂ := fun p =>
    ⟨(cos (anc F (φ + β) p) - cos (anc F (φ + π / 2) p) * sin β) / cos β,
      cos (anc F (φ + π / 2) p)⟩
  have h1 := continuous_cos.comp (lipschitz_anc F (φ + β)).continuous
  have h2 := continuous_cos.comp (lipschitz_anc F (φ + π / 2)).continuous
  have hf : Continuous f := Complex.equivRealProdCLM.symm.continuous.comp
    (((h1.sub (h2.mul continuous_const)).div_const _).prodMk h2)
  have hmem : (⟨Y, X⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [Complex.sq_norm, Complex.normSq_mk]
    nlinarith
  obtain ⟨p, hp⟩ := disk_covered_of_no_retraction F one_pos f hf
    ((Homeomorph.addRight (-(φ : Circle2Pi))).trans SphericalFilling.circleHomeo) (fun θ => by
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
      change (SphericalFilling.circleHomeo ((s : Circle2Pi) + -(φ : Circle2Pi)) : ℂ) = _
      rw [← sub_eq_add_neg, ← AddCircle.coe_sub, SphericalFilling.circleHomeo_coe]
      have e : cos (anc F (φ + π / 2) (F.ι (s : Circle2Pi))) = sin (s - φ) := by
        rw [cos_anc_rim, show s - (φ + π / 2) = (s - φ) - π / 2 by ring, cos_sub_pi_div_two]
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re]
        change _ = (cos (anc F (φ + β) (F.ι (s : Circle2Pi))) -
          cos (anc F (φ + π / 2) (F.ι (s : Circle2Pi))) * sin β) / cos β
        rw [e, cos_anc_rim, show s - (φ + β) = (s - φ) - β by ring, cos_sub (s - φ) β]
        field_simp
        ring
      · rw [Complex.exp_ofReal_mul_I_im]
        exact e.symm)
    F.no_boundary_retraction hmem
  have hX : cos (anc F (φ + π / 2) p) = X := congrArg Complex.im hp
  have hY : (cos (anc F (φ + β) p) - cos (anc F (φ + π / 2) p) * sin β) / cos β = Y :=
    congrArg Complex.re hp
  refine ⟨p, ?_, ?_⟩
  · rw [← hX, arccos_cos (anc_mem F _ p).1 (anc_mem F _ p).2]
  · rw [hX, div_eq_iff hβ.ne'] at hY
    rw [show Y * cos β + X * sin β = cos (anc F (φ + β) p) by linarith,
      arccos_cos (anc_mem F _ p).1 (anc_mem F _ p).2]

/-- Partners of an exactly placed point are close to its place. -/
theorem close_of_near {F : IsometricFilling M} {ε φ β w θ a b : ℝ} {p : M}
    (hX : anc F (φ + π / 2) p = arccos (sin w)) (hY : anc F (φ + β) p = arcDist β w θ)
    (h : Near F ε p a b) : Close ε β w θ (cy φ (a, b)) (cx φ (a, b)) := by
  obtain ⟨hab, hd⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · unfold cy cx
    simp only
    rw [show (a * cos φ + b * sin φ) ^ 2 + (-a * sin φ + b * cos φ) ^ 2 = a ^ 2 + b ^ 2 from
      frame_sq a b φ]
    exact hab
  · have := abs_cos_anc_sub_le hab (hd (φ + π / 2))
    rwa [hX, cos_arccos (neg_one_le_sin w) (sin_le_one w), cos_add_pi_div_two, sin_add_pi_div_two,
      show a * -sin φ + b * cos φ = -a * sin φ + b * cos φ by ring] at this
  · have := abs_anc_sub_le (hd (φ + β))
    rwa [hY, show a * cos (φ + β) + b * sin (φ + β) =
      cy φ (a, b) * cos β + cx φ (a, b) * sin β by
        unfold cy cx
        rw [cos_add, sin_add]
        ring] at this

/-- **Every point well inside a cell is seen by a point of that cell.** Here `lo` and `hi` are the
cosines of the ends; the first end is dropped with `lo = 2`, the last one with `hi = 0`. -/
theorem exists_mem_cell (F : IsometricFilling M) (φ : ℝ) {ε η s β w θ lo hi : ℝ} (hη : 0 < η)
    (hη' : η < π / 2) (hβ : |β| ≤ η) (hs0 : 0 ≤ s) (hs : ε * (1 + sin η) < s * cos η ^ 3)
    (hw : |w| + s ≤ η) (hθ0 : 0 ≤ θ) (hθ : θ ≤ arcEnd η (|w| + s))
    (hlo : lo = 2 ∨ ∀ yh xh, Close ε β w θ yh xh → yh < √(1 - xh ^ 2) * lo)
    (hhi : hi = 0 ∨ ∀ yh xh, Close ε β w θ yh xh → √(1 - xh ^ 2) * hi < yh) :
    ∃ p ∈ seen F ε (cell φ η lo hi),
      anc F (φ + π / 2) p = π / 2 - w ∧ anc F (φ + β) p = arcDist β w θ := by
  have hβ' := abs_le.1 hβ
  have hw' := abs_le.1 (show |w| ≤ η by linarith)
  have hsη : 0 < sin η := sin_pos_of_pos_of_lt_pi hη (by linarith)
  obtain ⟨p, h1, h2⟩ := exists_anc_tilt F φ (β := β) (X := sin w) (Y := cos w * cos θ)
    (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) (by
      nlinarith [sin_sq_add_cos_sq w, sin_sq_add_cos_sq θ, sq_nonneg (cos w * sin θ)])
  refine ⟨p, fun a b hab => ?_, ?_, h2⟩
  · have hc := close_of_near h1 h2 hab
    have hside := hc.side hη hη' hβ hs0 hs hw hθ0 hθ
    have hy : 0 < cy φ (a, b) := by
      have : 0 ≤ |cx φ (a, b)| * cos η :=
        mul_nonneg (abs_nonneg _) (cos_nonneg_of_mem_Icc ⟨by linarith, hη'.le⟩)
      exact pos_of_mul_pos_left (this.trans_lt hside) hsη.le
    refine ⟨hside, ?_, ?_⟩
    · rcases hhi with h | h
      · rwa [h, mul_zero]
      · exact h _ _ hc
    · rcases hlo with h | h
      · rw [h]
        have := le_sqrt_of_sq_le (x := cy φ (a, b)) (y := 1 - cx φ (a, b) ^ 2)
          (by linarith [hc.disk])
        linarith
      · exact h _ _ hc
  · rw [h1, arccos, arcsin_sin (by linarith) (by linarith)]

end Stability

end

end
