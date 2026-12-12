/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnTreeWedge
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Segment

/-!
# Every finite tree is connected-Helly; filling width `≥ 2π/3` for all tree targets

A **tree set** in a real inner product space `E` (`IsTreeSet`) is built from a point by
repeatedly attaching a segment `[p, v]` (`p ≠ v`) at a point `p` of the current set, meeting it
only at `p`. Every finite tree, embedded with straight edges, is a tree set.

* `hellyOn_segment`: segments are Helly (they inject into `ℝ` by `x ↦ ⟪x - p, v - p⟫`).
* `IsTreeSet.isClosed_and_hellyOn`: tree sets are closed and Helly. The proof is induction
  with the wedge lemma `UrysohnTreeWedge.hellyOn_union`, using the retractions that collapse
  the new segment, or the old tree, to the attaching point.
* `connectedHelly_of_isTreeSet`: the subtype of a tree set is connected-Helly.
* `two_pi_div_three_le_fibreWidth_treeSet`: **every continuous map from an isometric filling to
  a finite tree has a fibre of diameter `≥ 2π/3`**.
-/

open Set UrysohnWidth UrysohnTree UrysohnTreeWedge
open scoped ENNReal

@[expose] public section

noncomputable section

namespace UrysohnTreeSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite trees with straight edges, built by attaching segments at single points. -/
inductive IsTreeSet : Set E → Prop
  | point (x : E) : IsTreeSet {x}
  | attach {T : Set E} {p v : E} : IsTreeSet T → p ∈ T → p ≠ v →
      T ∩ segment ℝ p v ⊆ {p} → IsTreeSet (T ∪ segment ℝ p v)

theorem isClosed_segment' (p v : E) : IsClosed (segment ℝ p v) := by
  rw [segment_eq_image']
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- **Segments are Helly.** -/
theorem hellyOn_segment {p v : E} (hpv : p ≠ v) : HellyOn (segment ℝ p v) := by
  refine hellyOn_of_injOn (h := fun x => inner ℝ (x - p) (v - p)) (by fun_prop) ?_
  rw [segment_eq_image']
  rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩ hst
  simp only [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real] at hst
  have hne : inner ℝ (v - p) (v - p) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hpv.symm))
  have : s = t := mul_right_cancel₀ hne hst
  rw [this]

omit [InnerProductSpace ℝ E] in
theorem hellyOn_singleton (x : E) : HellyOn ({x} : Set E) := by
  intro A B C hA hB hC _ _ _ hAB _ hCA
  obtain ⟨a, haA, haB⟩ := hAB
  obtain ⟨c, hcC, -⟩ := hCA
  have ha : a = x := hA haA
  have hc : c = x := hC hcC
  subst ha
  exact ⟨a, ⟨haA, haB⟩, hc ▸ hcC⟩

/-- **Tree sets are closed and Helly.** -/
theorem IsTreeSet.isClosed_and_hellyOn {T : Set E} (hT : IsTreeSet T) :
    IsClosed T ∧ HellyOn T := by
  classical
  induction hT with
  | point x => exact ⟨isClosed_singleton, hellyOn_singleton x⟩
  | @attach T p v _ hp hpv hmeet ih =>
    obtain ⟨hTc, hTH⟩ := ih
    have hSc := isClosed_segment' p v
    have hpS : p ∈ segment ℝ p v := left_mem_segment ℝ p v
    have key : ∀ y ∈ T, y ∈ segment ℝ p v → y = p := fun y hy hy' => hmeet ⟨hy, hy'⟩
    refine ⟨hTc.union hSc, ?_⟩
    refine hellyOn_union (r₁ := fun x => if x ∈ segment ℝ p v then p else x)
      (r₂ := fun x => if x ∈ T then p else x) hTc hSc hmeet hp hpS ?_ ?_ ?_ ?_ ?_ ?_ hTH
      (hellyOn_segment hpv)
    · refine ContinuousOn.union_of_isClosed ?_ ?_ hTc hSc
      · refine continuousOn_id.congr fun y hy => ?_
        by_cases h : y ∈ segment ℝ p v
        · simp only [h, ↓reduceIte, id]; exact (key y hy h).symm
        · simp only [h, ↓reduceIte, id]
      · exact (continuousOn_const (c := p)).congr fun y hy => by simp only [hy, ↓reduceIte]
    · refine ContinuousOn.union_of_isClosed ?_ ?_ hTc hSc
      · exact (continuousOn_const (c := p)).congr fun y hy => by simp only [hy, ↓reduceIte]
      · refine continuousOn_id.congr fun y hy => ?_
        by_cases h : y ∈ T
        · simp only [h, ↓reduceIte, id]; exact (key y h hy).symm
        · simp only [h, ↓reduceIte, id]
    · intro y hy
      by_cases h : y ∈ segment ℝ p v
      · simp only [h, ↓reduceIte]; exact (key y hy h).symm
      · simp only [h, ↓reduceIte]
    · intro y hy; simp only [hy, ↓reduceIte]
    · intro y hy
      by_cases h : y ∈ T
      · simp only [h, ↓reduceIte]; exact (key y h hy).symm
      · simp only [h, ↓reduceIte]
    · intro y hy; simp only [hy, ↓reduceIte]

/-- Helly on a set gives connected-Helly for its subtype. -/
theorem connectedHelly_subtype {Y : Type*} [TopologicalSpace Y] {S : Set Y} (hS : HellyOn S) :
    ConnectedHelly S := by
  intro A B C hA hB hC hAB hBC hCA
  have hv : Continuous (Subtype.val : S → Y) := continuous_subtype_val
  obtain ⟨y, ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩, ⟨c, hc, hca⟩⟩ :=
    hS _ _ _ (image_subset_iff.2 fun x _ => x.2) (image_subset_iff.2 fun x _ => x.2)
      (image_subset_iff.2 fun x _ => x.2) (hA.image _ hv.continuousOn)
      (hB.image _ hv.continuousOn) (hC.image _ hv.continuousOn)
      ((hAB.image _).mono (image_inter_subset _ A B))
      ((hBC.image _).mono (image_inter_subset _ B C))
      ((hCA.image _).mono (image_inter_subset _ C A))
  have e1 : b = a := Subtype.ext hba
  have e2 : c = a := Subtype.ext hca
  exact ⟨a, ⟨ha, e1 ▸ hb⟩, e2 ▸ hc⟩

theorem connectedHelly_of_isTreeSet {T : Set E} (hT : IsTreeSet T) : ConnectedHelly T :=
  connectedHelly_subtype hT.isClosed_and_hellyOn.2

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Every map from a filling to a finite tree has a fibre of diameter `≥ 2π/3`.** -/
theorem two_pi_div_three_le_fibreWidth_treeSet (F : IsometricFilling M) {T : Set E}
    (hT : IsTreeSet T) {f : M → T} (hf : Continuous f) :
    ENNReal.ofReal (2 * Real.pi / 3) ≤ fibreWidth f :=
  two_pi_div_three_le_fibreWidth_of_connectedHelly F (connectedHelly_of_isTreeSet hT) hf

theorem two_pi_div_three_le_widthInto_treeSet (F : IsometricFilling M) {T : Set E}
    (hT : IsTreeSet T) : ENNReal.ofReal (2 * Real.pi / 3) ≤ widthInto M T :=
  two_pi_div_three_le_widthInto_of_connectedHelly F (connectedHelly_of_isTreeSet hT)

end UrysohnTreeSet

end

end
