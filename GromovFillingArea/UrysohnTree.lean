/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnStar

/-!
# Tree-like targets: fibre width `≥ 2π/3` via a Helly property

A space `Y` has the **connected Helly property** (`ConnectedHelly Y`) if every three pairwise
intersecting preconnected subsets have a common point. Subtrees of a tree (and of an `ℝ`-tree,
a dendrite, an interval, a star) have this property. A circle does not: three arcs covering
it pairwise intersect with empty triple intersection. This is consistent with cycle-graph
targets defeating boundary-only width bounds.

## Results

* `two_pi_div_three_le_max_dist`: if `x ∈ [0, 2π/3]`, `y ∈ [2π/3, 4π/3]`, `z ∈ [4π/3, 2π]`,
  some two of `x, y, z` are at circle distance `≥ 2π/3`.
* `exists_far_pair_of_connectedHelly`: every continuous `g : S¹ → Y` into a connected-Helly
  space identifies two points at distance `≥ 2π/3`. The images of the three closed thirds of
  the circle are connected and pairwise intersect, so they share a point, whose fibre meets
  all three thirds.
* `two_pi_div_three_le_fibreWidth_of_connectedHelly` and
  `two_pi_div_three_le_widthInto_of_connectedHelly`: for every isometric filling `M` and every
  connected-Helly target, the fibre width is `≥ 2π/3`.
* `connectedHelly_real`: `ℝ` is connected-Helly (the median of three points).

This covers every tree target, given the (classical, here unformalized) Helly property of
subtrees. The star case is also proved directly in `UrysohnStar`.
-/

open Set Metric UrysohnWidth UrysohnStar
open scoped ENNReal

@[expose] public section

noncomputable section

namespace UrysohnTree

/-- Three pairwise intersecting preconnected sets have a common point. -/
def ConnectedHelly (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ A B C : Set Y, IsPreconnected A → IsPreconnected B → IsPreconnected C →
    (A ∩ B).Nonempty → (B ∩ C).Nonempty → (C ∩ A).Nonempty → (A ∩ B ∩ C).Nonempty

/-- Lifts `u ≤ v` with `2π/3 ≤ v - u ≤ 4π/3` are at circle distance `≥ 2π/3`. -/
theorem le_dist_of_gap {u v : ℝ} (h1 : 2 * Real.pi / 3 ≤ v - u)
    (h2 : v - u ≤ 4 * Real.pi / 3) :
    2 * Real.pi / 3 ≤ dist (u : Circle2Pi) (v : Circle2Pi) := by
  have hπ := Real.pi_pos
  rcases le_total (v - u) Real.pi with h | h
  · rw [dist_coe_coe_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [← AddCircle.coe_add_period (2 * Real.pi) u,
      dist_coe_coe_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
      abs_of_nonneg (by linarith)]
    linarith

/-- **Three points in the three thirds of the circle.** -/
theorem two_pi_div_three_le_max_dist {x y z : ℝ} (hx : x ∈ Icc 0 (2 * Real.pi / 3))
    (hy : y ∈ Icc (2 * Real.pi / 3) (4 * Real.pi / 3)) (hz : z ∈ Icc (4 * Real.pi / 3)
      (2 * Real.pi)) :
    2 * Real.pi / 3 ≤ dist (x : Circle2Pi) (y : Circle2Pi) ∨
      2 * Real.pi / 3 ≤ dist (y : Circle2Pi) (z : Circle2Pi) ∨
      2 * Real.pi / 3 ≤ dist (z : Circle2Pi) (x : Circle2Pi) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hz1, hz2⟩ := hz
  by_cases ha : 2 * Real.pi / 3 ≤ y - x
  · exact Or.inl (le_dist_of_gap ha (by linarith))
  by_cases hb : 2 * Real.pi / 3 ≤ z - y
  · exact Or.inr (Or.inl (le_dist_of_gap hb (by linarith)))
  refine Or.inr (Or.inr ?_)
  have h := le_dist_of_gap (u := z) (v := x + 2 * Real.pi) (by linarith) (by linarith)
  rwa [AddCircle.coe_add_period] at h

variable {Y : Type*} [TopologicalSpace Y]

/-- **Connected-Helly targets identify a pair at distance `≥ 2π/3`.** -/
theorem exists_far_pair_of_connectedHelly (hY : ConnectedHelly Y) {g : Circle2Pi → Y}
    (hg : Continuous g) : ∃ θ θ' : Circle2Pi, g θ = g θ' ∧ 2 * Real.pi / 3 ≤ dist θ θ' := by
  have hπ := Real.pi_pos
  set G : ℝ → Y := fun t => g t with hGdef
  have hG : Continuous G := hg.comp (AddCircle.continuous_mk' _)
  set I₁ := Icc (0 : ℝ) (2 * Real.pi / 3)
  set I₂ := Icc (2 * Real.pi / 3) (4 * Real.pi / 3)
  set I₃ := Icc (4 * Real.pi / 3) (2 * Real.pi)
  have hc : ∀ a b : ℝ, IsPreconnected (G '' Icc a b) := fun a b =>
    isPreconnected_Icc.image G hG.continuousOn
  have h12 : (G '' I₁ ∩ G '' I₂).Nonempty :=
    ⟨G (2 * Real.pi / 3), mem_image_of_mem G ⟨by linarith, le_rfl⟩,
      mem_image_of_mem G ⟨le_rfl, by linarith⟩⟩
  have h23 : (G '' I₂ ∩ G '' I₃).Nonempty :=
    ⟨G (4 * Real.pi / 3), mem_image_of_mem G ⟨by linarith, le_rfl⟩,
      mem_image_of_mem G ⟨le_rfl, by linarith⟩⟩
  have h31 : (G '' I₃ ∩ G '' I₁).Nonempty := by
    refine ⟨G (2 * Real.pi), mem_image_of_mem G ⟨by linarith, le_rfl⟩, ?_⟩
    have : G (2 * Real.pi) = G 0 := by
      simp only [hGdef, AddCircle.coe_period, AddCircle.coe_zero]
    rw [this]
    exact mem_image_of_mem G ⟨le_rfl, by linarith⟩
  obtain ⟨w, ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩, ⟨z, hz, hzx⟩⟩ :=
    hY _ _ _ (hc _ _) (hc _ _) (hc _ _) h12 h23 h31
  rcases two_pi_div_three_le_max_dist hx hy hz with h | h | h
  · exact ⟨x, y, hyx.symm, h⟩
  · exact ⟨y, z, hyx.trans hzx.symm, h⟩
  · exact ⟨z, x, hzx, h⟩

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Tree width of a filling.** -/
theorem two_pi_div_three_le_fibreWidth_of_connectedHelly (F : IsometricFilling M)
    (hY : ConnectedHelly Y) {f : M → Y} (hf : Continuous f) :
    ENNReal.ofReal (2 * Real.pi / 3) ≤ fibreWidth f := by
  obtain ⟨θ, θ', h, hd⟩ := exists_far_pair_of_connectedHelly hY (hf.comp F.isometry_ι.continuous)
  calc ENNReal.ofReal (2 * Real.pi / 3) ≤ ENNReal.ofReal (dist θ θ') :=
        ENNReal.ofReal_le_ofReal hd
    _ = edist (F.ι θ) (F.ι θ') := by rw [F.isometry_ι.edist_eq, edist_dist]
    _ ≤ fibreWidth f := edist_le_fibreWidth h

theorem two_pi_div_three_le_widthInto_of_connectedHelly (F : IsometricFilling M)
    (hY : ConnectedHelly Y) : ENNReal.ofReal (2 * Real.pi / 3) ≤ widthInto M Y :=
  le_widthInto fun f => two_pi_div_three_le_fibreWidth_of_connectedHelly F hY f.continuous

/-! ### `ℝ` is connected-Helly -/

/-- The median of three reals lies between any two of them. -/
theorem median_mem_uIcc (a b c : ℝ) :
    max (min a b) (min (max a b) c) ∈ uIcc a b ∧
      max (min a b) (min (max a b) c) ∈ uIcc b c ∧
      max (min a b) (min (max a b) c) ∈ uIcc c a := by
  simp only [mem_uIcc]
  refine ⟨?_, ?_, ?_⟩ <;>
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h1, h2, h3] <;>
    first
    | (left; constructor <;> simp_all)
    | (right; constructor <;> simp_all)

theorem mem_of_mem_uIcc {s : Set ℝ} (hs : IsPreconnected s) {u v m : ℝ} (hu : u ∈ s)
    (hv : v ∈ s) (hm : m ∈ uIcc u v) : m ∈ s := by
  rcases mem_uIcc.1 hm with h | h
  · exact IsPreconnected.Icc_subset hs hu hv h
  · exact IsPreconnected.Icc_subset hs hv hu h

theorem connectedHelly_real : ConnectedHelly ℝ := by
  intro A B C hA hB hC ⟨a, haA, haB⟩ ⟨b, hbB, hbC⟩ ⟨c, hcC, hcA⟩
  obtain ⟨m1, m2, m3⟩ := median_mem_uIcc a b c
  refine ⟨max (min a b) (min (max a b) c), ⟨?_, ?_⟩, ?_⟩
  · exact mem_of_mem_uIcc hA hcA haA m3
  · exact mem_of_mem_uIcc hB haB hbB m1
  · exact mem_of_mem_uIcc hC hbC hcC m2

/-! ### The circle is not connected-Helly -/

/-- **The circle fails the Helly property**: the three closed thirds pairwise meet but have no
common point. This is why cycle-graph targets escape the tree bound. -/
theorem not_connectedHelly_circle : ¬ ConnectedHelly Circle2Pi := by
  intro hH
  have hπ := Real.pi_pos
  set c : ℝ → Circle2Pi := fun t => (t : Circle2Pi) with hcdef
  have hc : Continuous c := AddCircle.continuous_mk' _
  have hpc : ∀ a b : ℝ, IsPreconnected (c '' Icc a b) := fun a b =>
    isPreconnected_Icc.image c hc.continuousOn
  have h2π : c (2 * Real.pi) = c 0 := by
    simp only [hcdef, AddCircle.coe_period, AddCircle.coe_zero]
  obtain ⟨θ, ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩, ⟨z, hz, hzx⟩⟩ :=
    hH (c '' Icc 0 (2 * Real.pi / 3)) (c '' Icc (2 * Real.pi / 3) (4 * Real.pi / 3))
      (c '' Icc (4 * Real.pi / 3) (2 * Real.pi)) (hpc _ _) (hpc _ _) (hpc _ _)
      ⟨c (2 * Real.pi / 3), mem_image_of_mem c ⟨by linarith, le_rfl⟩,
        mem_image_of_mem c ⟨le_rfl, by linarith⟩⟩
      ⟨c (4 * Real.pi / 3), mem_image_of_mem c ⟨by linarith, le_rfl⟩,
        mem_image_of_mem c ⟨le_rfl, by linarith⟩⟩
      ⟨c 0, h2π ▸ mem_image_of_mem c ⟨by linarith, le_rfl⟩,
        mem_image_of_mem c ⟨le_rfl, by linarith⟩⟩
  have e1 : (x : Circle2Pi) = y := hyx.symm
  have e2 : (y : Circle2Pi) = z := hyx.trans hzx.symm
  have e3 : (z : Circle2Pi) = x := hzx
  rcases two_pi_div_three_le_max_dist hx hy hz with h | h | h
  · rw [e1, dist_self] at h; linarith
  · rw [e2, dist_self] at h; linarith
  · rw [e3, dist_self] at h; linarith

end UrysohnTree

end

end
