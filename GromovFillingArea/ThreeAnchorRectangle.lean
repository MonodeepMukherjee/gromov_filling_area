/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ThreePointEmbedding

/-!
# Two-Anchor Rectangles and the Three-Anchor Projections

For boundary anchors `a₀` and `a₀ + φ` with `0 < φ < π`, the pair map
`anchorPair F a₀ φ x = (d(x, a₀), d(x, a₀ + φ))` sends the boundary circle onto the boundary of
the rotated rectangle

`anchorRect φ = {(x, y) : φ ≤ x + y ≤ 2π - φ, |x - y| ≤ φ}`,

of area `2φ(π - φ)`. For `φ = π/2` this is the quarter diamond of `DiamondAreaBound`.

* `anchorRect_subset_range`: `anchorRect φ ⊆ range (anchorPair F a₀ φ)`.
* `volume_anchorRect`, `hausdorffMeasure_two_anchorRect`: the area is `2φ(π - φ)`.
* `threePointMap_proj_01_superset`, `threePointMap_proj_12_superset`,
  `threePointMap_proj_20_superset`: every coordinate-pair projection of the three-anchor map
  `threePointMap F` contains `anchorRect (2π/3)`, of area `4π²/9`
  (`hausdorffMeasure_two_anchorRect_twoThirds`).

**Proof.** The affine map `rectToDiamond φ` carries `anchorRect φ` onto `quarterDiamond` and its
boundary onto the diamond boundary, so the radial chart `diamondToComplex` of `DiamondAreaBound`
turns the rectangle into the disk of radius `π/2`. The boundary curve is computed explicitly from
an offset `t ∈ (-π, π]` (`anchorPair_boundary`), shown injective (`anchor_offset_injective`) and
onto the rectangle boundary (`exists_boundary_offset`). `disk_covered_of_no_retraction` then gives
the covering.

This is step 1 of the rectifiable `16π²/27` route (`plans/sixteen_pi_sq_27.md`).
-/

open MeasureTheory Metric Set AddCircle

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

namespace ThreeAnchor

/-! ### Circle distances to two anchors -/

/-- Every boundary angle is `a₀ + t` for an offset `t ∈ (-π, π]`. -/
theorem exists_shift_rep (a₀ : ℝ) (θ : Circle2Pi) :
    ∃ t ∈ Ioc (-Real.pi) Real.pi, θ = ((a₀ + t : ℝ) : Circle2Pi) := by
  obtain ⟨t, ht, h⟩ := circle2Pi_exists_rep_Ioc (θ - (a₀ : Circle2Pi))
  refine ⟨t, ht, ?_⟩
  rw [AddCircle.coe_add, h]
  abel

theorem dist_shift_self (a₀ t : ℝ) :
    dist ((a₀ + t : ℝ) : Circle2Pi) (a₀ : Circle2Pi) = ‖(t : Circle2Pi)‖ := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, show a₀ + t - a₀ = t by ring]

theorem dist_shift (a₀ t s : ℝ) :
    dist ((a₀ + t : ℝ) : Circle2Pi) ((a₀ + s : ℝ) : Circle2Pi) = ‖((t - s : ℝ) : Circle2Pi)‖ := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, show a₀ + t - (a₀ + s) = t - s by ring]

/-- The distance from `a₀ + t` to `a₀ + φ`, as an explicit function of the offset `t`. -/
def anchorY (φ t : ℝ) : ℝ :=
  if t < φ - Real.pi then t - φ + 2 * Real.pi else if t < φ then φ - t else t - φ

theorem norm_coe_sub_eq_anchorY {φ t : ℝ} (hφ0 : 0 < φ) (hφ : φ < Real.pi)
    (ht0 : -Real.pi ≤ t) (ht1 : t ≤ Real.pi) :
    ‖((t - φ : ℝ) : Circle2Pi)‖ = anchorY φ t := by
  have hπ := Real.pi_pos
  unfold anchorY
  split_ifs with h₁ h₂
  · rw [← AddCircle.coe_add_period (p := 2 * Real.pi) (t - φ),
      circle2Pi_norm_coe_of_abs_le _ (abs_le.2 ⟨by linarith, by linarith⟩),
      abs_of_nonneg (by linarith)]
  · rw [circle2Pi_norm_coe_of_abs_le _ (abs_le.2 ⟨by linarith, by linarith⟩),
      abs_of_neg (by linarith)]
    ring
  · rw [circle2Pi_norm_coe_of_abs_le _ (abs_le.2 ⟨by linarith, by linarith⟩),
      abs_of_nonneg (by linarith)]

/-- Equal distances to both anchors force equal offsets. -/
theorem anchor_offset_injective {φ t₁ t₂ : ℝ} (hφ0 : 0 < φ) (hφ : φ < Real.pi)
    (h₁ : t₁ ∈ Ioc (-Real.pi) Real.pi) (h₂ : t₂ ∈ Ioc (-Real.pi) Real.pi)
    (hx : |t₁| = |t₂|) (hy : anchorY φ t₁ = anchorY φ t₂) : t₁ = t₂ := by
  obtain ⟨a₁, b₁⟩ := h₁
  obtain ⟨a₂, b₂⟩ := h₂
  rcases abs_eq_abs.mp hx with h | h
  · exact h
  subst h
  unfold anchorY at hy
  split_ifs at hy <;> linarith

/-! ### The pair map -/

/-- The two-anchor pair map `x ↦ ![d(x, a₀), d(x, a₀ + φ)]`. -/
def anchorPair (F : IsometricFilling M) (a₀ φ : ℝ) (x : M) : Fin 2 → ℝ :=
  ![kuratowskiMap F x (a₀ : Circle2Pi), kuratowskiMap F x ((a₀ + φ : ℝ) : Circle2Pi)]

theorem anchorPair_lipschitzWith (F : IsometricFilling M) (a₀ φ : ℝ) :
    LipschitzWith 1 (anchorPair F a₀ φ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · change dist (kuratowskiMap F x (a₀ : Circle2Pi)) (kuratowskiMap F y (a₀ : Circle2Pi)) ≤
      dist x y
    rw [Real.dist_eq]
    exact kuratowski_nonexpansive F x y _
  · change dist (kuratowskiMap F x ((a₀ + φ : ℝ) : Circle2Pi))
      (kuratowskiMap F y ((a₀ + φ : ℝ) : Circle2Pi)) ≤ dist x y
    rw [Real.dist_eq]
    exact kuratowski_nonexpansive F x y _

/-- On the boundary, the pair map is `(|t|, anchorY φ t)` in the offset `t`. -/
theorem anchorPair_boundary (F : IsometricFilling M) {a₀ φ t : ℝ} (hφ0 : 0 < φ)
    (hφ : φ < Real.pi) (ht0 : -Real.pi ≤ t) (ht1 : t ≤ Real.pi) :
    anchorPair F a₀ φ (F.ι ((a₀ + t : ℝ) : Circle2Pi)) = ![|t|, anchorY φ t] := by
  rw [anchorPair, kuratowskiMap_boundary, kuratowskiMap_boundary, dist_shift_self, dist_shift,
    circle2Pi_norm_coe_of_abs_le t (abs_le.2 ⟨ht0, ht1⟩), norm_coe_sub_eq_anchorY hφ0 hφ ht0 ht1]

theorem vec2_eq {a b : ℝ} {p : Fin 2 → ℝ} (h0 : a = p 0) (h1 : b = p 1) : ![a, b] = p := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem anchorPair_boundary_injective (F : IsometricFilling M) (a₀ : ℝ) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ : φ < Real.pi) :
    Function.Injective (fun θ : Circle2Pi => anchorPair F a₀ φ (F.ι θ)) := by
  intro θ₁ θ₂ h
  obtain ⟨t₁, ht₁, rfl⟩ := exists_shift_rep a₀ θ₁
  obtain ⟨t₂, ht₂, rfl⟩ := exists_shift_rep a₀ θ₂
  dsimp only at h
  rw [anchorPair_boundary F hφ0 hφ ht₁.1.le ht₁.2,
    anchorPair_boundary F hφ0 hφ ht₂.1.le ht₂.2] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [anchor_offset_injective hφ0 hφ ht₁ ht₂ h0 h1]

/-! ### The rectangle and its chart -/

/-- Closed rectangle conditions in the coordinates `x + y` and `x - y`. -/
def RectIn (φ x y : ℝ) : Prop :=
  φ ≤ x + y ∧ x + y ≤ 2 * Real.pi - φ ∧ -φ ≤ x - y ∧ x - y ≤ φ

/-- Open rectangle conditions. -/
def RectStrict (φ x y : ℝ) : Prop :=
  φ < x + y ∧ x + y < 2 * Real.pi - φ ∧ -φ < x - y ∧ x - y < φ

/-- The rectangle `{φ ≤ x + y ≤ 2π - φ, |x - y| ≤ φ}`. -/
def anchorRect (φ : ℝ) : Set (Fin 2 → ℝ) := {p | RectIn φ (p 0) (p 1)}

/-- Normalized coordinate `(x + y - π) / (π - φ)`, in `[-1, 1]` on the rectangle. -/
def rectU (φ : ℝ) (p : Fin 2 → ℝ) : ℝ := (p 0 + p 1 - Real.pi) / (Real.pi - φ)

/-- Normalized coordinate `(x - y) / φ`, in `[-1, 1]` on the rectangle. -/
def rectV (φ : ℝ) (p : Fin 2 → ℝ) : ℝ := (p 0 - p 1) / φ

/-- The affine map carrying `anchorRect φ` onto `quarterDiamond`. -/
def rectToDiamond (φ : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.pi / 2 + Real.pi / 4 * (rectU φ p + rectV φ p),
    Real.pi / 2 + Real.pi / 4 * (rectU φ p - rectV φ p)]

theorem continuous_rectToDiamond (φ : ℝ) : Continuous (rectToDiamond φ) := by
  unfold rectToDiamond rectU rectV
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop

theorem rectToDiamond_injective {φ : ℝ} (hφ0 : 0 < φ) (hφ : φ < Real.pi) :
    Function.Injective (rectToDiamond φ) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [rectToDiamond, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hπ := Real.pi_pos
  have hU : rectU φ p = rectU φ q := by nlinarith
  have hV : rectV φ p = rectV φ q := by nlinarith
  unfold rectU at hU
  unfold rectV at hV
  have hd : Real.pi - φ ≠ 0 := by linarith
  rw [div_left_inj₀ hd] at hU
  rw [div_left_inj₀ hφ0.ne'] at hV
  refine vec2_eq ?_ ?_ |>.symm.trans (vec2_eq rfl rfl) <;> linarith

theorem diamondGauge_rectToDiamond (φ : ℝ) (p : Fin 2 → ℝ) :
    diamondGauge (rectToDiamond φ p) =
      Real.pi / 4 * (|rectU φ p + rectV φ p| + |rectU φ p - rectV φ p|) := by
  have hπ : 0 ≤ Real.pi / 4 := by positivity
  simp only [diamondGauge, rectToDiamond, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_sub_cancel_left, abs_mul, abs_of_nonneg hπ]
  ring

theorem abs_add_abs_sub_le_two_iff (u v : ℝ) :
    |u + v| + |u - v| ≤ 2 ↔ |u| ≤ 1 ∧ |v| ≤ 1 := by
  rw [abs_le, abs_le]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [le_abs_self (u + v), neg_abs_le (u + v), le_abs_self (u - v),
        neg_abs_le (u - v)]
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rcases abs_cases (u + v) with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
      rcases abs_cases (u - v) with ⟨e2, -⟩ | ⟨e2, -⟩ <;> rw [e1, e2] <;> linarith

theorem abs_add_abs_sub_lt_two_iff (u v : ℝ) :
    |u + v| + |u - v| < 2 ↔ |u| < 1 ∧ |v| < 1 := by
  rw [abs_lt, abs_lt]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [le_abs_self (u + v), neg_abs_le (u + v), le_abs_self (u - v),
        neg_abs_le (u - v)]
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rcases abs_cases (u + v) with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
      rcases abs_cases (u - v) with ⟨e2, -⟩ | ⟨e2, -⟩ <;> rw [e1, e2] <;> linarith

theorem abs_rectU_le_iff {φ : ℝ} (hφ : φ < Real.pi) (p : Fin 2 → ℝ) :
    |rectU φ p| ≤ 1 ↔ φ ≤ p 0 + p 1 ∧ p 0 + p 1 ≤ 2 * Real.pi - φ := by
  have hd : 0 < Real.pi - φ := by linarith
  rw [rectU, abs_div, abs_of_pos hd, div_le_one hd, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem abs_rectU_lt_iff {φ : ℝ} (hφ : φ < Real.pi) (p : Fin 2 → ℝ) :
    |rectU φ p| < 1 ↔ φ < p 0 + p 1 ∧ p 0 + p 1 < 2 * Real.pi - φ := by
  have hd : 0 < Real.pi - φ := by linarith
  rw [rectU, abs_div, abs_of_pos hd, div_lt_one hd, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem abs_rectV_le_iff {φ : ℝ} (hφ0 : 0 < φ) (p : Fin 2 → ℝ) :
    |rectV φ p| ≤ 1 ↔ -φ ≤ p 0 - p 1 ∧ p 0 - p 1 ≤ φ := by
  rw [rectV, abs_div, abs_of_pos hφ0, div_le_one hφ0, abs_le]

theorem abs_rectV_lt_iff {φ : ℝ} (hφ0 : 0 < φ) (p : Fin 2 → ℝ) :
    |rectV φ p| < 1 ↔ -φ < p 0 - p 1 ∧ p 0 - p 1 < φ := by
  rw [rectV, abs_div, abs_of_pos hφ0, div_lt_one hφ0, abs_lt]

theorem pi_div_four_mul_le_iff (S : ℝ) : Real.pi / 4 * S ≤ Real.pi / 2 ↔ S ≤ 2 := by
  have hπ := Real.pi_pos
  constructor <;> intro h <;> nlinarith

theorem pi_div_four_mul_lt_iff (S : ℝ) : Real.pi / 4 * S < Real.pi / 2 ↔ S < 2 := by
  have hπ := Real.pi_pos
  constructor <;> intro h <;> nlinarith

theorem gauge_le_iff {φ : ℝ} (hφ0 : 0 < φ) (hφ : φ < Real.pi) (p : Fin 2 → ℝ) :
    diamondGauge (rectToDiamond φ p) ≤ Real.pi / 2 ↔ RectIn φ (p 0) (p 1) := by
  rw [diamondGauge_rectToDiamond, pi_div_four_mul_le_iff, abs_add_abs_sub_le_two_iff,
    abs_rectU_le_iff hφ, abs_rectV_le_iff hφ0, RectIn, and_assoc]

theorem gauge_lt_iff {φ : ℝ} (hφ0 : 0 < φ) (hφ : φ < Real.pi) (p : Fin 2 → ℝ) :
    diamondGauge (rectToDiamond φ p) < Real.pi / 2 ↔ RectStrict φ (p 0) (p 1) := by
  rw [diamondGauge_rectToDiamond, pi_div_four_mul_lt_iff, abs_add_abs_sub_lt_two_iff,
    abs_rectU_lt_iff hφ, abs_rectV_lt_iff hφ0, RectStrict, and_assoc]

theorem gauge_eq_iff {φ : ℝ} (hφ0 : 0 < φ) (hφ : φ < Real.pi) (p : Fin 2 → ℝ) :
    diamondGauge (rectToDiamond φ p) = Real.pi / 2 ↔
      RectIn φ (p 0) (p 1) ∧ ¬ RectStrict φ (p 0) (p 1) := by
  rw [eq_iff_le_not_lt, gauge_le_iff hφ0 hφ, gauge_lt_iff hφ0 hφ]

/-- The boundary curve lies on the rectangle boundary. -/
theorem gauge_boundary (F : IsometricFilling M) (a₀ : ℝ) {φ : ℝ} (hφ0 : 0 < φ)
    (hφ : φ < Real.pi) (θ : Circle2Pi) :
    diamondGauge (rectToDiamond φ (anchorPair F a₀ φ (F.ι θ))) = Real.pi / 2 := by
  have hπ := Real.pi_pos
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := exists_shift_rep a₀ θ
  rw [anchorPair_boundary F hφ0 hφ ht0.le ht1, gauge_eq_iff hφ0 hφ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RectIn, RectStrict]
  unfold anchorY
  rcases abs_cases t with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> split_ifs <;>
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
      fun hs => by linarith [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]⟩

/-- Every point of the rectangle boundary is hit by the boundary curve. -/
theorem exists_boundary_offset (F : IsometricFilling M) (a₀ : ℝ) {φ : ℝ} (hφ0 : 0 < φ)
    (hφ : φ < Real.pi) {p : Fin 2 → ℝ} (hin : RectIn φ (p 0) (p 1))
    (hns : ¬ RectStrict φ (p 0) (p 1)) :
    ∃ θ : Circle2Pi, anchorPair F a₀ φ (F.ι θ) = p := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2, h3, h4⟩ := hin
  unfold RectStrict at hns
  by_cases e1 : p 0 + p 1 = 2 * Real.pi - φ
  · refine ⟨((a₀ + -p 0 : ℝ) : Circle2Pi), ?_⟩
    rw [anchorPair_boundary F hφ0 hφ (by linarith) (by linarith)]
    refine vec2_eq ?_ ?_
    · rw [abs_neg, abs_of_nonneg (by linarith)]
    · unfold anchorY
      split_ifs <;> linarith
  by_cases e2 : p 0 + p 1 = φ
  · refine ⟨((a₀ + p 0 : ℝ) : Circle2Pi), ?_⟩
    rw [anchorPair_boundary F hφ0 hφ (by linarith) (by linarith)]
    refine vec2_eq ?_ ?_
    · rw [abs_of_nonneg (by linarith)]
    · unfold anchorY
      split_ifs <;> linarith
  by_cases e3 : p 0 - p 1 = φ
  · refine ⟨((a₀ + p 0 : ℝ) : Circle2Pi), ?_⟩
    rw [anchorPair_boundary F hφ0 hφ (by linarith) (by linarith)]
    refine vec2_eq ?_ ?_
    · rw [abs_of_nonneg (by linarith)]
    · unfold anchorY
      split_ifs <;> linarith
  have e4 : p 0 - p 1 = -φ := by
    by_contra e4
    exact hns ⟨lt_of_le_of_ne h1 (Ne.symm e2), lt_of_le_of_ne h2 e1,
      lt_of_le_of_ne h3 (Ne.symm e4), lt_of_le_of_ne h4 e3⟩
  refine ⟨((a₀ + -p 0 : ℝ) : Circle2Pi), ?_⟩
  rw [anchorPair_boundary F hφ0 hφ (by linarith) (by linarith)]
  refine vec2_eq ?_ ?_
  · rw [abs_neg, abs_of_nonneg (by linarith)]
  · unfold anchorY
    split_ifs <;> linarith

/-- The disk chart of the rectangle. -/
def rectChart (φ : ℝ) (p : Fin 2 → ℝ) : ℂ := diamondToComplex (rectToDiamond φ p)

/-- The boundary curve hits every point of `sphere 0 (π/2)` in the chart. -/
theorem rectChart_boundary_surjective (F : IsometricFilling M) (a₀ : ℝ) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ : φ < Real.pi) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) (Real.pi / 2)) :
    ∃ θ : Circle2Pi, rectChart φ (anchorPair F a₀ φ (F.ι θ)) = w := by
  have hπ := Real.pi_pos
  rw [mem_sphere_zero_iff_norm] at hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hw
    linarith
  set q := diamondFromComplex w with hq
  have hgq : diamondGauge q = Real.pi / 2 := by
    rw [hq, diamondGauge_diamondFromComplex hw0, hw]
  -- the affine preimage of `q`
  set U := (q 0 - Real.pi / 2 + (q 1 - Real.pi / 2)) * (2 / Real.pi) with hU
  set V := (q 0 - Real.pi / 2 - (q 1 - Real.pi / 2)) * (2 / Real.pi) with hV
  set p : Fin 2 → ℝ := ![(Real.pi + (Real.pi - φ) * U + φ * V) / 2,
    (Real.pi + (Real.pi - φ) * U - φ * V) / 2] with hp
  have hd : Real.pi - φ ≠ 0 := by linarith
  have hpU : rectU φ p = U := by
    simp only [rectU, hp, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have hpV : rectV φ p = V := by
    simp only [rectV, hp, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have hpq : rectToDiamond φ p = q := by
    refine (vec2_eq ?_ ?_)
    · rw [hpU, hpV, hU, hV]
      field_simp
      ring
    · rw [hpU, hpV, hU, hV]
      field_simp
      ring
  have hgp : diamondGauge (rectToDiamond φ p) = Real.pi / 2 := by rw [hpq, hgq]
  obtain ⟨hin, hns⟩ := (gauge_eq_iff hφ0 hφ p).1 hgp
  obtain ⟨θ, hθ⟩ := exists_boundary_offset F a₀ hφ0 hφ hin hns
  refine ⟨θ, ?_⟩
  rw [rectChart, hθ, hpq, hq, diamondToComplex_diamondFromComplex hw0]

/-- **Rectangle covering.** The pair map of a filling covers the whole rectangle. -/
theorem anchorRect_subset_range (F : IsometricFilling M) (a₀ : ℝ) {φ : ℝ} (hφ0 : 0 < φ)
    (hφ : φ < Real.pi) : anchorRect φ ⊆ range (anchorPair F a₀ φ) := by
  have hπ := Real.pi_pos
  have hΦc : Continuous (rectChart φ) :=
    continuous_diamondToComplex.comp (continuous_rectToDiamond φ)
  have hΦi : Function.Injective (rectChart φ) :=
    diamondToComplex_injective.comp (rectToDiamond_injective hφ0 hφ)
  have hΦn : ∀ p, ‖rectChart φ p‖ = diamondGauge (rectToDiamond φ p) :=
    fun p => norm_diamondToComplex _
  have hf : Continuous (rectChart φ ∘ anchorPair F a₀ φ) :=
    hΦc.comp (anchorPair_lipschitzWith F a₀ φ).continuous
  let g : Circle2Pi → sphere (0 : ℂ) (Real.pi / 2) := fun θ =>
    ⟨rectChart φ (anchorPair F a₀ φ (F.ι θ)), by
      rw [mem_sphere_zero_iff_norm, hΦn]
      exact gauge_boundary F a₀ hφ0 hφ θ⟩
  have hg_cont : Continuous g := (hf.comp F.isometry_ι.continuous).subtype_mk _
  have hg_bij : Function.Bijective g := by
    refine ⟨fun θ₁ θ₂ h => anchorPair_boundary_injective F a₀ hφ0 hφ
      (hΦi (congrArg Subtype.val h)), ?_⟩
    rintro ⟨w, hw⟩
    obtain ⟨θ, hθ⟩ := rectChart_boundary_surjective F a₀ hφ0 hφ hw
    exact ⟨θ, Subtype.ext hθ⟩
  let e : Circle2Pi ≃ₜ sphere (0 : ℂ) (Real.pi / 2) :=
    hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij)
  have hcov := disk_covered_of_no_retraction F (by positivity : (0 : ℝ) < Real.pi / 2)
    (rectChart φ ∘ anchorPair F a₀ φ) hf e (fun _ => rfl) F.no_boundary_retraction
  intro p hp
  have hmem : rectChart φ p ∈ closedBall (0 : ℂ) (Real.pi / 2) := by
    rw [mem_closedBall_zero_iff, hΦn]
    exact (gauge_le_iff hφ0 hφ p).2 hp
  obtain ⟨x, hx⟩ := hcov hmem
  exact ⟨x, hΦi hx⟩

/-! ### Area of the rectangle -/

theorem anchorRect_eq_preimage (φ : ℝ) :
    anchorRect φ = quarterShear ⁻¹' Icc ![φ, -φ] ![2 * Real.pi - φ, φ] := by
  ext p
  simp only [anchorRect, RectIn, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def,
    Fin.forall_fin_two, quarterShear_apply_zero, quarterShear_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    exact ⟨h1, h2, h3, h4⟩

theorem volume_anchorRect {φ : ℝ} (hφ : φ < Real.pi) :
    volume (anchorRect φ) = ENNReal.ofReal (2 * φ * (Real.pi - φ)) := by
  rw [anchorRect_eq_preimage,
    MeasureTheory.Measure.addHaar_preimage_linearMap _ (by rw [det_quarterShear]; norm_num),
    det_quarterShear, Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_neg (by norm_num)]
  ring

/-- The rectangle has `2`-dimensional Hausdorff measure `2φ(π - φ)` in the sup-norm plane. -/
theorem hausdorffMeasure_two_anchorRect {φ : ℝ} (hφ : φ < Real.pi) :
    Measure.hausdorffMeasure 2 (anchorRect φ) = ENNReal.ofReal (2 * φ * (Real.pi - φ)) := by
  have hvol : (volume : Measure (Fin 2 → ℝ)) = Measure.hausdorffMeasure 2 := by
    rw [← hausdorffMeasure_pi_real]
    norm_num
  rw [← hvol, volume_anchorRect hφ]

/-- Every filling has area at least `2φ(π - φ)`, for each anchor spacing `0 < φ < π`. -/
theorem anchorRect_area_le (F : IsometricFilling M) {φ : ℝ} (hφ0 : 0 < φ)
    (hφ : φ < Real.pi) :
    ENNReal.ofReal (2 * φ * (Real.pi - φ)) ≤ Measure.hausdorffMeasure 2 (univ : Set M) := by
  have himg := (anchorPair_lipschitzWith F 0 φ).hausdorffMeasure_image_le (d := 2)
    (by norm_num) (univ : Set M)
  rw [image_univ, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at himg
  rw [← hausdorffMeasure_two_anchorRect hφ]
  exact (measure_mono (anchorRect_subset_range F 0 hφ0 hφ)).trans himg

/-! ### The three coordinate-pair projections of `threePointMap` -/

/-- The coordinate-pair projection `q ↦ ![q i, q j]`. -/
def pairProj (i j : Fin 3) (q : Fin 3 → ℝ) : Fin 2 → ℝ := ![q i, q j]

theorem twoThirds_pos : 0 < 2 * Real.pi / 3 := by positivity

theorem twoThirds_lt_pi : 2 * Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]

theorem pairProj_01_threePointMap (F : IsometricFilling M) :
    pairProj 0 1 ∘ threePointMap F = anchorPair F 0 (2 * Real.pi / 3) := by
  funext x
  simp only [Function.comp_apply, pairProj, threePointMap, anchorPair, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, AddCircle.coe_zero]

theorem pairProj_12_threePointMap (F : IsometricFilling M) :
    pairProj 1 2 ∘ threePointMap F = anchorPair F (2 * Real.pi / 3) (2 * Real.pi / 3) := by
  funext x
  have h : 2 * Real.pi / 3 + 2 * Real.pi / 3 = 4 * Real.pi / 3 := by ring
  simp [pairProj, threePointMap, anchorPair, h]

theorem pairProj_20_threePointMap (F : IsometricFilling M) :
    pairProj 2 0 ∘ threePointMap F = anchorPair F (4 * Real.pi / 3) (2 * Real.pi / 3) := by
  funext x
  have h : ((4 * Real.pi / 3 + 2 * Real.pi / 3 : ℝ) : Circle2Pi) = 0 := by
    rw [show 4 * Real.pi / 3 + 2 * Real.pi / 3 = 2 * Real.pi by ring, AddCircle.coe_period]
  simp [pairProj, threePointMap, anchorPair, h]

theorem anchorRect_subset_proj_image (F : IsometricFilling M) {i j : Fin 3} {a₀ : ℝ}
    (h : pairProj i j ∘ threePointMap F = anchorPair F a₀ (2 * Real.pi / 3)) :
    anchorRect (2 * Real.pi / 3) ⊆ pairProj i j '' range (threePointMap F) := by
  rw [← range_comp, h]
  exact anchorRect_subset_range F a₀ twoThirds_pos twoThirds_lt_pi

/-- The `(0, 1)` projection of the three-anchor map contains `anchorRect (2π/3)`. -/
theorem threePointMap_proj_01_superset (F : IsometricFilling M) :
    anchorRect (2 * Real.pi / 3) ⊆ pairProj 0 1 '' range (threePointMap F) :=
  anchorRect_subset_proj_image F (pairProj_01_threePointMap F)

/-- The `(1, 2)` projection of the three-anchor map contains `anchorRect (2π/3)`. -/
theorem threePointMap_proj_12_superset (F : IsometricFilling M) :
    anchorRect (2 * Real.pi / 3) ⊆ pairProj 1 2 '' range (threePointMap F) :=
  anchorRect_subset_proj_image F (pairProj_12_threePointMap F)

/-- The `(2, 0)` projection of the three-anchor map contains `anchorRect (2π/3)`. -/
theorem threePointMap_proj_20_superset (F : IsometricFilling M) :
    anchorRect (2 * Real.pi / 3) ⊆ pairProj 2 0 '' range (threePointMap F) :=
  anchorRect_subset_proj_image F (pairProj_20_threePointMap F)

/-- The three-anchor rectangle has area `4π²/9`. -/
theorem hausdorffMeasure_two_anchorRect_twoThirds :
    Measure.hausdorffMeasure 2 (anchorRect (2 * Real.pi / 3)) =
      ENNReal.ofReal (4 * Real.pi ^ 2 / 9) := by
  rw [hausdorffMeasure_two_anchorRect twoThirds_lt_pi]
  congr 1
  ring

end ThreeAnchor
