/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnTree
public import GromovFillingArea.UrysohnStarPod

/-!
# The `N`-pod is connected-Helly

`connectedHelly_pod`: three pairwise intersecting preconnected subsets of `Pod N` share a point.
So `UrysohnTree` applies to the branching tree `Pod N` as well as to `ℝ`, which recovers the
star bound of `UrysohnStarPod` by the Helly route.

Proof: pick `a ∈ A ∩ B`, `b ∈ B ∩ C`, `d ∈ C ∩ A`.
* If some leg `L` carries two of them, the point on `L` at the median `L`-coordinate lies in all
  three sets. Each coordinate image is an interval, and a positive `L`-coordinate determines
  the point.
* Otherwise each set contains points on two different legs (or the centre), so it contains the
  centre, since the leg label is locally constant off the centre.
-/

open Set UrysohnStarPod UrysohnTree

@[expose] public section

noncomputable section

namespace UrysohnTreePod

variable {N : ℕ}

theorem continuous_coord (L : Fin N) : Continuous fun v : Pod N => v.1 L :=
  (continuous_apply L).comp continuous_subtype_val

/-- A positive `L`-coordinate determines the point of the pod. -/
theorem eq_of_coord_eq {v w : Pod N} {L : Fin N} (hv : 0 < v.1 L) (h : v.1 L = w.1 L) :
    v = w := by
  have hw : 0 < w.1 L := h ▸ hv
  refine Subtype.ext (funext fun j => ?_)
  by_cases hj : j = L
  · subst hj; exact h
  · rw [coord_eq_zero hv.ne' hj, coord_eq_zero hw.ne' hj]

/-- Coordinates of a preconnected set fill intervals. -/
theorem exists_coord_eq {X : Set (Pod N)} (hX : IsPreconnected X) {u w : Pod N} (hu : u ∈ X)
    (hw : w ∈ X) (L : Fin N) {μ : ℝ} (hμ : μ ∈ uIcc (u.1 L) (w.1 L)) :
    ∃ v ∈ X, v.1 L = μ := by
  have hI := hX.image _ (continuous_coord L).continuousOn
  obtain ⟨v, hv, rfl⟩ := mem_of_mem_uIcc hI (mem_image_of_mem _ hu) (mem_image_of_mem _ hw) hμ
  exact ⟨v, hv, rfl⟩

/-- A preconnected set meeting two different legs contains the centre. -/
theorem centre_mem {X : Set (Pod N)} (hX : IsPreconnected X) {u w : Pod N} (hu : u ∈ X)
    (hw : w ∈ X) {L L' : Fin N} (hL : 0 < u.1 L) (hL' : 0 < w.1 L') (hne : L ≠ L') :
    centre N ∈ X := by
  by_contra hc
  have hXc : X ⊆ {centre N}ᶜ := fun x hx h => hc (h ▸ hx)
  have := hX.constant (f := leg) (continuousOn_leg.mono hXc) hu hw
  rw [leg_eq hL.ne', leg_eq hL'.ne'] at this
  exact hne (Fin.ext this)

/-- If no leg carries two of `u, w`, a preconnected set through both contains the centre. -/
theorem centre_mem_of_no_common_leg {X : Set (Pod N)} (hX : IsPreconnected X) {u w : Pod N}
    (hu : u ∈ X) (hw : w ∈ X) (h : ∀ L, ¬(0 < u.1 L ∧ 0 < w.1 L)) : centre N ∈ X := by
  by_cases hu0 : u = centre N
  · exact hu0 ▸ hu
  by_cases hw0 : w = centre N
  · exact hw0 ▸ hw
  obtain ⟨L, hL⟩ := exists_ne_zero_of_ne_centre hu0
  obtain ⟨L', hL'⟩ := exists_ne_zero_of_ne_centre hw0
  have hL : 0 < u.1 L := lt_of_le_of_ne (u.2.1 L) (Ne.symm hL)
  have hL' : 0 < w.1 L' := lt_of_le_of_ne (w.2.1 L') (Ne.symm hL')
  refine centre_mem hX hu hw hL hL' fun he => h L ⟨hL, he ▸ hL'⟩

/-- The median of three reals, two of which are positive, is positive. -/
theorem median_pos {x y z : ℝ}
    (h : (0 < x ∧ 0 < y) ∨ (0 < y ∧ 0 < z) ∨ (0 < z ∧ 0 < x)) :
    0 < max (min x y) (min (max x y) z) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact lt_max_of_lt_left (lt_min h1 h2)
  · exact lt_max_of_lt_right (lt_min (lt_max_of_lt_right h1) h2)
  · exact lt_max_of_lt_right (lt_min (lt_max_of_lt_left h2) h1)

/-- **The `N`-pod is connected-Helly.** -/
theorem connectedHelly_pod : ConnectedHelly (Pod N) := by
  intro A B C hA hB hC ⟨a, haA, haB⟩ ⟨b, hbB, hbC⟩ ⟨d, hdC, hdA⟩
  by_cases hleg : ∃ L, (0 < a.1 L ∧ 0 < b.1 L) ∨ (0 < b.1 L ∧ 0 < d.1 L) ∨
      (0 < d.1 L ∧ 0 < a.1 L)
  · obtain ⟨L, hL⟩ := hleg
    obtain ⟨m1, m2, m3⟩ := median_mem_uIcc (a.1 L) (b.1 L) (d.1 L)
    have hμ := median_pos hL
    obtain ⟨vB, hvB, eB⟩ := exists_coord_eq hB haB hbB L m1
    obtain ⟨vC, hvC, eC⟩ := exists_coord_eq hC hbC hdC L m2
    obtain ⟨vA, hvA, eA⟩ := exists_coord_eq hA hdA haA L m3
    have hAB : vA = vB := eq_of_coord_eq (eA ▸ hμ) (eA.trans eB.symm)
    have hAC : vA = vC := eq_of_coord_eq (eA ▸ hμ) (eA.trans eC.symm)
    exact ⟨vA, ⟨hvA, hAB ▸ hvB⟩, hAC ▸ hvC⟩
  · push Not at hleg
    refine ⟨centre N, ⟨?_, ?_⟩, ?_⟩
    · exact centre_mem_of_no_common_leg hA hdA haA fun L h => not_lt.2 ((hleg L).2.2 h.1) h.2
    · exact centre_mem_of_no_common_leg hB haB hbB fun L h => not_lt.2 ((hleg L).1 h.1) h.2
    · exact centre_mem_of_no_common_leg hC hbC hdC fun L h => not_lt.2 ((hleg L).2.1 h.1) h.2

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The pod bound via the Helly route. -/
theorem two_pi_div_three_le_widthInto_pod' (F : IsometricFilling M) (N : ℕ) :
    ENNReal.ofReal (2 * Real.pi / 3) ≤ UrysohnWidth.widthInto M (Pod N) :=
  two_pi_div_three_le_widthInto_of_connectedHelly F connectedHelly_pod

end UrysohnTreePod

end

end
