/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.InjectiveEnvelopeBound
public import GromovFillingArea.DiamondGeometry
public import GromovFillingArea.BoundaryProfile

/-!
# The tight span `T_4` of four equidistant anchors is `quarterDiamond`

For the four anchors `0, π/2, π, 3π/2` of `Circle2Pi`, the tight span `T_4` is mapped
isometrically (sup norm) onto `quarterDiamond` by `v ↦ (π/2 + (v 2 - v 0)/2, π/2 + (v 3 - v 1)/2)`.
-/

open Metric

@[expose] public section

noncomputable section

/-- Close a four-way disjunction goal by linear arithmetic. -/
macro "pick4" : tactic =>
  `(tactic| first
    | (left; linarith)
    | (right; left; linarith)
    | (right; right; left; linarith)
    | (right; right; right; linarith))

/-- Pick the right disjunct of `dist_coe_eq_of_sub`. -/
macro "sub4" : tactic =>
  `(tactic| first
    | (left; ring1)
    | (right; left; ring1)
    | (right; right; left; ring1)
    | (right; right; right; ring1))

/-- Tight span as "all sums dominate distances, and every index is attained". -/
theorem mem_tightSpan_iff (n : ℕ) (v : Fin n → ℝ) :
    v ∈ tightSpan n ↔ (∀ i j, anchorDist n i j ≤ v i + v j) ∧
      ∀ i, ∃ j, v i + v j = anchorDist n i j := by
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · have : Nonempty (Fin n) := ⟨i⟩
      have h1 : anchorDist n i j - v j ≤ ⨆ j, (anchorDist n i j - v j) :=
        le_ciSup (f := fun j => anchorDist n i j - v j) (Finite.bddAbove_range _) j
      have h' := h i
      linarith
    · have : Nonempty (Fin n) := ⟨i⟩
      obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => anchorDist n i j - v j)
      refine ⟨j, ?_⟩
      have h2 : anchorDist n i j - v j = ⨆ j, (anchorDist n i j - v j) := hj
      have := h i
      linarith
  · rintro ⟨h1, h2⟩ i
    have : Nonempty (Fin n) := ⟨i⟩
    apply le_antisymm
    · obtain ⟨j, hj⟩ := h2 i
      exact le_ciSup_of_le (Finite.bddAbove_range _) j (by linarith)
    · exact ciSup_le fun j => by linarith [h1 i j]

/-- Circle distance of two reals whose difference is `±c` or `±(2π - c)`, `0 ≤ c ≤ π`. -/
theorem dist_coe_eq_of_sub (s t c : ℝ) (hc : 0 ≤ c) (hcπ : c ≤ Real.pi)
    (h : s - t = c ∨ t - s = c ∨ s - t = 2 * Real.pi - c ∨ t - s = 2 * Real.pi - c) :
    dist (s : Circle2Pi) (t : Circle2Pi) = c := by
  have wrap : ∀ x : ℝ, ((x : ℝ) : Circle2Pi) = ((x - 2 * Real.pi : ℝ) : Circle2Pi) := by
    intro x
    have := AddCircle.coe_add_period (p := 2 * Real.pi) (x - 2 * Real.pi)
    rwa [sub_add_cancel] at this
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  rcases h with h | h | h | h
  · rw [h, circle2Pi_norm_coe_of_abs_le c (by rwa [abs_of_nonneg hc]), abs_of_nonneg hc]
  · have e : s - t = -c := by linarith
    rw [e, circle2Pi_norm_coe_of_abs_le (-c) (by rwa [abs_neg, abs_of_nonneg hc]), abs_neg,
      abs_of_nonneg hc]
  · rw [wrap (s - t)]
    have e : s - t - 2 * Real.pi = -c := by linarith
    rw [e, circle2Pi_norm_coe_of_abs_le (-c) (by rwa [abs_neg, abs_of_nonneg hc]), abs_neg,
      abs_of_nonneg hc]
  · have e : s - t = c - 2 * Real.pi := by linarith
    rw [e, ← wrap c, circle2Pi_norm_coe_of_abs_le c (by rwa [abs_of_nonneg hc]),
      abs_of_nonneg hc]

theorem anchor_four (i : Fin 4) :
    anchor 4 i = ((Real.pi * ((i : ℕ) : ℝ) / 2 : ℝ) : Circle2Pi) := by
  unfold anchor
  congr 1
  push_cast
  ring

/-- Anchor distance table for `n = 4`, in units of `π / 2`. -/
def ad4 (k l : ℕ) : ℝ :=
  Real.pi / 2 * (if k = l then 0 else if (k + l) % 2 = 0 then 2 else 1)

theorem dist_four_nat (k l : ℕ) (hk : k < 4) (hl : l < 4) :
    dist ((Real.pi * (k : ℝ) / 2 : ℝ) : Circle2Pi) ((Real.pi * (l : ℝ) / 2 : ℝ) : Circle2Pi) =
      ad4 k l := by
  unfold ad4
  interval_cases k <;> interval_cases l <;>
    simp only [↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff] <;>
    push_cast <;>
    first
    | (simp; done)
    | exact dist_coe_eq_of_sub _ _ _ (by positivity) (by linarith [Real.pi_pos]) (by sub4)

theorem anchorDist_four (i j : Fin 4) : anchorDist 4 i j = ad4 i j := by
  unfold anchorDist
  rw [anchor_four, anchor_four]
  exact dist_four_nat _ _ i.2 j.2

/-- Distance table of `n = 4` in units of `π / 2`. -/
def m4 : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, 2, 1], ![1, 0, 1, 2], ![2, 1, 0, 1], ![1, 2, 1, 0]]

theorem ad4_eq (i j : Fin 4) : ad4 i j = Real.pi / 2 * m4 i j := by
  unfold ad4
  fin_cases i <;> fin_cases j <;> simp [m4]

set_option maxHeartbeats 2000000 in -- `key` is a 256-way case split closed by `linarith`
/-- **Description of `T_4`:** `v ∈ T_4` iff `v₀ + v₂ = π`, `v₁ + v₃ = π`
and `|v₂ - v₀| + |v₃ - v₁| ≤ π`. -/
theorem tightSpan_four_iff (v : Fin 4 → ℝ) :
    v ∈ tightSpan 4 ↔ v 0 + v 2 = Real.pi ∧ v 1 + v 3 = Real.pi ∧
      |v 2 - v 0| + |v 3 - v 1| ≤ Real.pi := by
  rw [mem_tightSpan_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have S : ∀ i j : Fin 4, Real.pi / 2 * m4 i j ≤ v i + v j := fun i j => by
      rw [← ad4_eq, ← anchorDist_four]; exact h1 i j
    have T : ∀ i : Fin 4, ∃ j : Fin 4, v i + v j = Real.pi / 2 * m4 i j := fun i => by
      obtain ⟨j, hj⟩ := h2 i
      exact ⟨j, by rw [← ad4_eq, ← anchorDist_four]; exact hj⟩
    have s02 := S 0 2
    have s13 := S 1 3
    have s01 := S 0 1
    have s12 := S 1 2
    have s23 := S 2 3
    have s03 := S 0 3
    have s00 := S 0 0
    have s11 := S 1 1
    have s22 := S 2 2
    have s33 := S 3 3
    simp [m4] at s02 s13 s01 s12 s23 s03 s00 s11 s22 s33
    have D0 : v 0 + v 0 = 0 ∨ v 0 + v 1 = Real.pi / 2 ∨ v 0 + v 2 = Real.pi ∨
        v 0 + v 3 = Real.pi / 2 := by
      obtain ⟨j, hj⟩ := T 0
      fin_cases j <;> simp [m4] at hj <;> pick4
    have D1 : v 1 + v 0 = Real.pi / 2 ∨ v 1 + v 1 = 0 ∨ v 1 + v 2 = Real.pi / 2 ∨
        v 1 + v 3 = Real.pi := by
      obtain ⟨j, hj⟩ := T 1
      fin_cases j <;> simp [m4] at hj <;> pick4
    have D2 : v 2 + v 0 = Real.pi ∨ v 2 + v 1 = Real.pi / 2 ∨ v 2 + v 2 = 0 ∨
        v 2 + v 3 = Real.pi / 2 := by
      obtain ⟨j, hj⟩ := T 2
      fin_cases j <;> simp [m4] at hj <;> pick4
    have D3 : v 3 + v 0 = Real.pi / 2 ∨ v 3 + v 1 = Real.pi ∨ v 3 + v 2 = Real.pi / 2 ∨
        v 3 + v 3 = 0 := by
      obtain ⟨j, hj⟩ := T 3
      fin_cases j <;> simp [m4] at hj <;> pick4
    have key : v 0 + v 2 = Real.pi ∧ v 1 + v 3 = Real.pi := by
      rcases D0 with h0 | h0 | h0 | h0 <;> rcases D1 with h1 | h1 | h1 | h1 <;>
        rcases D2 with h2 | h2 | h2 | h2 <;> rcases D3 with h3 | h3 | h3 | h3 <;>
        constructor <;> linarith [Real.pi_pos]
    refine ⟨key.1, key.2, ?_⟩
    rcases abs_cases (v 2 - v 0) with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases abs_cases (v 3 - v 1) with ⟨b, _⟩ | ⟨b, _⟩ <;>
      rw [a, b] <;> linarith [key.1, key.2]
  · rintro ⟨hs1, hs2, hd⟩
    have q1 : (v 2 - v 0) + (v 3 - v 1) ≤ Real.pi := by
      linarith [le_abs_self (v 2 - v 0), le_abs_self (v 3 - v 1)]
    have q2 : -(v 2 - v 0) + (v 3 - v 1) ≤ Real.pi := by
      linarith [neg_le_abs (v 2 - v 0), le_abs_self (v 3 - v 1)]
    have q3 : (v 2 - v 0) + -(v 3 - v 1) ≤ Real.pi := by
      linarith [le_abs_self (v 2 - v 0), neg_le_abs (v 3 - v 1)]
    have q4 : -(v 2 - v 0) + -(v 3 - v 1) ≤ Real.pi := by
      linarith [neg_le_abs (v 2 - v 0), neg_le_abs (v 3 - v 1)]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [anchorDist_four, ad4_eq]
      fin_cases i <;> fin_cases j <;> simp [m4] <;> linarith
    · fin_cases i
      · exact ⟨2, by rw [anchorDist_four, ad4_eq]; simp [m4]; linarith⟩
      · exact ⟨3, by rw [anchorDist_four, ad4_eq]; simp [m4]; linarith⟩
      · exact ⟨0, by rw [anchorDist_four, ad4_eq]; simp [m4]; linarith⟩
      · exact ⟨1, by rw [anchorDist_four, ad4_eq]; simp [m4]; linarith⟩

/-- The isometry from `T_4` to the plane: `v ↦ (π/2 + (v₂ - v₀)/2, π/2 + (v₃ - v₁)/2)`. -/
def toDiamond (v : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![Real.pi / 2 + (v 2 - v 0) / 2, Real.pi / 2 + (v 3 - v 1) / 2]

theorem toDiamond_zero (v : Fin 4 → ℝ) :
    toDiamond v 0 = Real.pi / 2 + (v 2 - v 0) / 2 := rfl

theorem toDiamond_one (v : Fin 4 → ℝ) :
    toDiamond v 1 = Real.pi / 2 + (v 3 - v 1) / 2 := rfl

/-- Inverse parametrization of `T_4` by diamond points. -/
def fromD (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![Real.pi / 2 - (p 0 - Real.pi / 2), Real.pi / 2 - (p 1 - Real.pi / 2),
    Real.pi / 2 + (p 0 - Real.pi / 2), Real.pi / 2 + (p 1 - Real.pi / 2)]

theorem fromD_0 (p : Fin 2 → ℝ) : fromD p 0 = Real.pi / 2 - (p 0 - Real.pi / 2) := rfl
theorem fromD_1 (p : Fin 2 → ℝ) : fromD p 1 = Real.pi / 2 - (p 1 - Real.pi / 2) := rfl
theorem fromD_2 (p : Fin 2 → ℝ) : fromD p 2 = Real.pi / 2 + (p 0 - Real.pi / 2) := rfl
theorem fromD_3 (p : Fin 2 → ℝ) : fromD p 3 = Real.pi / 2 + (p 1 - Real.pi / 2) := rfl

theorem toDiamond_dist {v w : Fin 4 → ℝ} (hv : v ∈ tightSpan 4) (hw : w ∈ tightSpan 4) :
    dist (toDiamond v) (toDiamond w) = dist v w := by
  obtain ⟨v1, v2, -⟩ := (tightSpan_four_iff v).1 hv
  obtain ⟨w1, w2, -⟩ := (tightSpan_four_iff w).1 hw
  have hk : ∀ k, |v k - w k| ≤ dist v w := fun k => by
    simpa [Real.dist_eq] using dist_le_pi_dist v w k
  have hk' : ∀ k, |toDiamond v k - toDiamond w k| ≤ dist (toDiamond v) (toDiamond w) :=
    fun k => by simpa [Real.dist_eq] using dist_le_pi_dist (toDiamond v) (toDiamond w) k
  refine le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun k => ?_)
    ((dist_pi_le_iff dist_nonneg).2 fun k => ?_)
  · have a := abs_le.mp (hk 2)
    have b := abs_le.mp (hk 3)
    rw [Real.dist_eq, abs_le]
    fin_cases k <;> simp [toDiamond] <;> constructor <;> linarith
  · have a := abs_le.mp (hk' 0)
    have b := abs_le.mp (hk' 1)
    rw [Real.dist_eq, abs_le]
    fin_cases k <;> simp [toDiamond] at a b ⊢ <;> constructor <;> linarith

theorem toDiamond_image : toDiamond '' tightSpan 4 = quarterDiamond := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨-, -, hd⟩ := (tightSpan_four_iff v).1 hv
    change |toDiamond v 0 - Real.pi / 2| + |toDiamond v 1 - Real.pi / 2| ≤ Real.pi / 2
    simp only [toDiamond, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show Real.pi / 2 + (v 2 - v 0) / 2 - Real.pi / 2 = (v 2 - v 0) / 2 by ring,
      show Real.pi / 2 + (v 3 - v 1) / 2 - Real.pi / 2 = (v 3 - v 1) / 2 by ring,
      abs_div, abs_div, abs_two]
    linarith
  · intro hp
    change |p 0 - Real.pi / 2| + |p 1 - Real.pi / 2| ≤ Real.pi / 2 at hp
    refine ⟨fromD p, ?_, ?_⟩
    · rw [tightSpan_four_iff, fromD_0, fromD_1, fromD_2, fromD_3]
      refine ⟨by ring, by ring, ?_⟩
      rw [show Real.pi / 2 + (p 0 - Real.pi / 2) - (Real.pi / 2 - (p 0 - Real.pi / 2))
          = 2 * (p 0 - Real.pi / 2) by ring,
        show Real.pi / 2 + (p 1 - Real.pi / 2) - (Real.pi / 2 - (p 1 - Real.pi / 2))
          = 2 * (p 1 - Real.pi / 2) by ring, abs_mul, abs_mul, abs_two]
      linarith
    · ext k
      fin_cases k
      · change toDiamond (fromD p) 0 = p 0
        rw [toDiamond_zero, fromD_0, fromD_2]
        ring
      · change toDiamond (fromD p) 1 = p 1
        rw [toDiamond_one, fromD_1, fromD_3]
        ring

/-- **`T_4 ≅ quarterDiamond`:** the tight span of the four equidistant anchors is isometric
(sup norm) to `quarterDiamond`, via `toDiamond`. -/
theorem tightSpan_four_isometric_quarterDiamond :
    (∀ v ∈ tightSpan 4, ∀ w ∈ tightSpan 4, dist (toDiamond v) (toDiamond w) = dist v w) ∧
      toDiamond '' tightSpan 4 = quarterDiamond :=
  ⟨fun _ hv _ hw => toDiamond_dist hv hw, toDiamond_image⟩

/-- **`μH[2] (T_4) = π² / 2`:** the tight span of four equidistant anchors has the same
`2`-dimensional Hausdorff area as `quarterDiamond`, hence exactly `π² / 2`. -/
theorem hausdorffMeasure_two_tightSpan_four :
    MeasureTheory.Measure.hausdorffMeasure 2 (tightSpan 4) =
      ENNReal.ofReal (Real.pi ^ 2 / 2) := by
  let g : tightSpan 4 → (Fin 2 → ℝ) := fun x => toDiamond x.1
  have hg : Isometry g := Isometry.of_dist_eq fun x y => toDiamond_dist x.2 y.2
  have h1 := hg.hausdorffMeasure_image (d := 2) (Or.inl (by norm_num)) Set.univ
  have h2 := (isometry_subtype_coe (s := tightSpan 4)).hausdorffMeasure_image (d := 2)
    (Or.inl (by norm_num)) Set.univ
  have e1 : g '' Set.univ = quarterDiamond := by
    rw [Set.image_univ, ← toDiamond_image]
    ext p
    simp [g]
  have e2 : Subtype.val '' (Set.univ : Set (tightSpan 4)) = tightSpan 4 := by simp
  rw [e1] at h1
  rw [e2] at h2
  exact h2.trans (h1.symm.trans hausdorffMeasure_two_quarterDiamond)

end

end
