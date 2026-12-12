/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnTree

/-!
# Helly is preserved by one-point unions (towards all finite trees)

`HellyOn S`: three pairwise intersecting preconnected subsets of `S` share a point.

* `hellyOn_of_injOn`: a set that injects continuously into `ℝ` (e.g. a segment) is Helly.
* `hellyOn_union`: **wedge lemma.** Let `S = Y₁ ∪ Y₂` with `Y₁, Y₂` closed, `Y₁ ∩ Y₂ = {p}`, and
  retractions `rᵢ`, continuous on `S`, with `rᵢ = id` on `Yᵢ` and `rᵢ = p` on the other
  piece. If `Y₁` and `Y₂` are Helly, so is `S`.
* `connectedHelly_of_hellyOn_univ`: `HellyOn univ ↔ ConnectedHelly`.

Every finite tree is an iterated one-point union of segments, so `UrysohnTree` applies to every
finite tree once the retractions are supplied for a concrete model. That induction over a
concrete tree model is not carried out here.
-/

open Set UrysohnTree

@[expose] public section

noncomputable section

namespace UrysohnTreeWedge

variable {Y : Type*} [TopologicalSpace Y]

/-- Helly property for preconnected subsets of `S`. -/
def HellyOn (S : Set Y) : Prop :=
  ∀ A B C : Set Y, A ⊆ S → B ⊆ S → C ⊆ S → IsPreconnected A → IsPreconnected B →
    IsPreconnected C → (A ∩ B).Nonempty → (B ∩ C).Nonempty → (C ∩ A).Nonempty →
    (A ∩ B ∩ C).Nonempty

theorem connectedHelly_iff_hellyOn_univ : ConnectedHelly Y ↔ HellyOn (univ : Set Y) :=
  ⟨fun h A B C _ _ _ => h A B C, fun h A B C => h A B C (subset_univ _) (subset_univ _)
    (subset_univ _)⟩

/-- **Segments are Helly**: a set injecting continuously into `ℝ`. -/
theorem hellyOn_of_injOn {S : Set Y} {h : Y → ℝ} (hc : ContinuousOn h S) (hi : InjOn h S) :
    HellyOn S := by
  intro A B C hA hB hC pA pB pC hAB hBC hCA
  obtain ⟨t, ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩, ⟨c, hc', hca⟩⟩ :=
    connectedHelly_real _ _ _ (pA.image h (hc.mono hA)) (pB.image h (hc.mono hB))
      (pC.image h (hc.mono hC)) ((hAB.image h).mono (image_inter_subset h A B))
      ((hBC.image h).mono (image_inter_subset h B C))
      ((hCA.image h).mono (image_inter_subset h C A))
  have e1 : b = a := hi (hB hb) (hA ha) hba
  have e2 : c = a := hi (hC hc') (hA ha) hca
  exact ⟨a, ⟨ha, e1 ▸ hb⟩, e2 ▸ hc'⟩

/-- A preconnected set meeting both closed pieces passes through the wedge point. -/
theorem mem_of_meets_both {Y₁ Y₂ : Set Y} {p : Y} (h₁ : IsClosed Y₁) (h₂ : IsClosed Y₂)
    (hp : Y₁ ∩ Y₂ ⊆ {p}) {A : Set Y} (hA : A ⊆ Y₁ ∪ Y₂) (pA : IsPreconnected A)
    (m₁ : (A ∩ Y₁).Nonempty) (m₂ : (A ∩ Y₂).Nonempty) : p ∈ A := by
  obtain ⟨x, hxA, hx⟩ := isPreconnected_closed_iff.1 pA Y₁ Y₂ h₁ h₂ hA m₁ m₂
  rw [mem_singleton_iff.1 (hp hx)] at hxA
  exact hxA

/-- **Wedge lemma.** -/
theorem hellyOn_union {Y₁ Y₂ : Set Y} {p : Y} (h₁ : IsClosed Y₁) (h₂ : IsClosed Y₂)
    (hp : Y₁ ∩ Y₂ ⊆ {p}) (hp₁ : p ∈ Y₁) (hp₂ : p ∈ Y₂) {r₁ r₂ : Y → Y}
    (hr₁ : ContinuousOn r₁ (Y₁ ∪ Y₂)) (hr₂ : ContinuousOn r₂ (Y₁ ∪ Y₂))
    (hr₁₁ : ∀ y ∈ Y₁, r₁ y = y) (hr₁₂ : ∀ y ∈ Y₂, r₁ y = p)
    (hr₂₂ : ∀ y ∈ Y₂, r₂ y = y) (hr₂₁ : ∀ y ∈ Y₁, r₂ y = p)
    (H₁ : HellyOn Y₁) (H₂ : HellyOn Y₂) : HellyOn (Y₁ ∪ Y₂) := by
  intro A B C hA hB hC pA pB pC hAB hBC hCA
  -- the retractions land in their pieces
  have im₁ : ∀ X : Set Y, X ⊆ Y₁ ∪ Y₂ → r₁ '' X ⊆ Y₁ := by
    rintro X hX _ ⟨x, hx, rfl⟩
    rcases hX hx with h | h
    · rw [hr₁₁ x h]; exact h
    · rw [hr₁₂ x h]; exact hp₁
  have im₂ : ∀ X : Set Y, X ⊆ Y₁ ∪ Y₂ → r₂ '' X ⊆ Y₂ := by
    rintro X hX _ ⟨x, hx, rfl⟩
    rcases hX hx with h | h
    · rw [hr₂₁ x h]; exact hp₂
    · rw [hr₂₂ x h]; exact h
  have img : ∀ (r : Y → Y), ContinuousOn r (Y₁ ∪ Y₂) → ∀ X : Set Y, X ⊆ Y₁ ∪ Y₂ →
      IsPreconnected X → IsPreconnected (r '' X) := fun r hr X hX pX => pX.image r (hr.mono hX)
  have meet : ∀ (r : Y → Y) (X X' : Set Y), (X ∩ X').Nonempty → (r '' X ∩ r '' X').Nonempty :=
    fun r X X' h => (h.image r).mono (image_inter_subset r X X')
  obtain ⟨q₁, ⟨hqA, hqB⟩, hqC⟩ := H₁ _ _ _ (im₁ A hA) (im₁ B hB) (im₁ C hC)
    (img r₁ hr₁ A hA pA) (img r₁ hr₁ B hB pB) (img r₁ hr₁ C hC pC)
    (meet r₁ A B hAB) (meet r₁ B C hBC) (meet r₁ C A hCA)
  obtain ⟨q₂, ⟨hqA', hqB'⟩, hqC'⟩ := H₂ _ _ _ (im₂ A hA) (im₂ B hB) (im₂ C hC)
    (img r₂ hr₂ A hA pA) (img r₂ hr₂ B hB pB) (img r₂ hr₂ C hC pC)
    (meet r₂ A B hAB) (meet r₂ B C hBC) (meet r₂ C A hCA)
  -- a point of `r₁ '' X` other than `p` lies in `X`
  have back₁ : ∀ X : Set Y, X ⊆ Y₁ ∪ Y₂ → ∀ q ∈ r₁ '' X, q ≠ p → q ∈ X := by
    rintro X hX _ ⟨x, hx, rfl⟩ hne
    rcases hX hx with h | h
    · rw [hr₁₁ x h]; exact hx
    · exact absurd (hr₁₂ x h) hne
  have back₂ : ∀ X : Set Y, X ⊆ Y₁ ∪ Y₂ → ∀ q ∈ r₂ '' X, q ≠ p → q ∈ X := by
    rintro X hX _ ⟨x, hx, rfl⟩ hne
    rcases hX hx with h | h
    · exact absurd (hr₂₁ x h) hne
    · rw [hr₂₂ x h]; exact hx
  by_cases hq₁ : q₁ = p
  · by_cases hq₂ : q₂ = p
    · -- both are `p`: each set meets both pieces or contains `p`
      subst hq₁
      have hpX : ∀ X : Set Y, X ⊆ Y₁ ∪ Y₂ → IsPreconnected X → q₁ ∈ r₁ '' X →
          q₂ ∈ r₂ '' X → q₁ ∈ X := by
        rintro X hX pX ⟨x, hx, hx1⟩ ⟨x', hx', hx2⟩
        rw [hq₂] at hx2
        by_cases hxY : x ∈ Y₁
        · rw [hr₁₁ x hxY] at hx1; exact hx1 ▸ hx
        by_cases hxY' : x' ∈ Y₂
        · rw [hr₂₂ x' hxY'] at hx2; exact hx2 ▸ hx'
        have hx2' : x ∈ Y₂ := (hX hx).resolve_left hxY
        have hx1' : x' ∈ Y₁ := (hX hx').resolve_right hxY'
        exact mem_of_meets_both h₁ h₂ hp hX pX ⟨x', hx', hx1'⟩ ⟨x, hx, hx2'⟩
      exact ⟨q₁, ⟨hpX A hA pA hqA hqA', hpX B hB pB hqB hqB'⟩, hpX C hC pC hqC hqC'⟩
    · exact ⟨q₂, ⟨back₂ A hA q₂ hqA' hq₂, back₂ B hB q₂ hqB' hq₂⟩, back₂ C hC q₂ hqC' hq₂⟩
  · exact ⟨q₁, ⟨back₁ A hA q₁ hqA hq₁, back₁ B hB q₁ hqB hq₁⟩, back₁ C hC q₁ hqC hq₁⟩

end UrysohnTreeWedge

end

end
