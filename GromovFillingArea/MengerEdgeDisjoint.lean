/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

/-!
# Menger's theorem, edge version (unit-capacity max-flow = min-cut)

Mathlib (v4.36) has no Menger or max-flow/min-cut theorem. We prove the edge-disjoint form
for finite **directed multigraphs** `src tgt : E → V` (an undirected graph is the special
case with both orientations of each edge), between a source set `S` and a sink set `T`.

A *unit flow* is a set of edges `F : Finset E` (the edges carrying one unit), conserved at
every vertex outside `S ∪ T`; its value is the net outflow of `S`. An *`S`–`T` cut* is a vertex
set `X ⊇ S` disjoint from `T`; its size is the number of edges leaving `X`.

* `value_le_outCut`: every unit flow is at most every cut (weak duality).
* `menger_edge`: if every `S`–`T` cut has at least `k` edges, there is a unit flow of value
  at least `k` (strong duality, the content of Menger's theorem).
* `menger_maxflow_mincut`: max flow = min cut.

A unit flow of value `k` is the union of `k` edge-disjoint `S`–`T` paths plus cycles; the path
decomposition itself is not formalized here, so the theorems are stated for flows.

The proof is augmenting paths without lists: `reach F S k` are the vertices reachable from `S`
in at most `k` residual steps, and `augment` builds, for each such `v`, a new unit flow that
moves one unit from some `s₀ ∈ S` to `v` and changes only edges inside `reach F S k`. Because a
residual step `u → v` with `v ∉ reach k` uses an edge not yet touched, layers never conflict.
-/

open Finset

@[expose] public section

noncomputable section
namespace MengerEdgeDisjoint

variable {V E : Type*} [DecidableEq V]
  (src tgt : E → V)

/-- The contribution of edge `e` to the net outflow at `x`. -/
def w (e : E) (x : V) : ℤ := (if x = src e then 1 else 0) - (if x = tgt e then 1 else 0)

/-- Net outflow at `x` of the unit flow `F`. -/
def netOut (F : Finset E) (x : V) : ℤ := ∑ e ∈ F, w src tgt e x

/-- `F` is a unit `S`–`T` flow: conservation at every vertex outside `S ∪ T`. -/
def IsFlow (S T : Finset V) (F : Finset E) : Prop := ∀ x, x ∉ S → x ∉ T → netOut src tgt F x = 0

/-- The value of a flow: net outflow of the source set. -/
def value (S : Finset V) (F : Finset E) : ℤ := ∑ x ∈ S, netOut src tgt F x

/-- The number of edges leaving `X`. -/
def outCut [Fintype E] (X : Finset V) : ℕ := #{e | src e ∈ X ∧ tgt e ∉ X}

/-- A residual step: a forward edge not in `F`, or a backward edge in `F`. -/
def resid (F : Finset E) (u v : V) : Prop :=
  ∃ e, (e ∉ F ∧ src e = u ∧ tgt e = v) ∨ (e ∈ F ∧ tgt e = u ∧ src e = v)

instance [Fintype E] [DecidableEq E] (F : Finset E) : DecidableRel (resid src tgt F) :=
  fun _ _ => by
  unfold resid; infer_instance

/-- Vertices reachable from `S` in at most `k` residual steps. -/
def reach [Fintype V] [Fintype E] [DecidableEq E] (F : Finset E) (S : Finset V) : ℕ → Finset V
  | 0 => S
  | k + 1 =>
    reach F S k ∪ univ.filter (fun v => ∃ u ∈ reach F S k, resid src tgt F u v)

theorem reach_mono [Fintype V] [Fintype E] [DecidableEq E] (F : Finset E) (S : Finset V) (k : ℕ) :
    reach src tgt F S k ⊆ reach src tgt F S (k + 1) := subset_union_left

theorem netOut_insert [DecidableEq E] {F : Finset E} {e : E} (he : e ∉ F) (x : V) :
    netOut src tgt (insert e F) x = netOut src tgt F x + w src tgt e x := by
  rw [netOut, sum_insert he, add_comm]; rfl

theorem netOut_erase [DecidableEq E] {F : Finset E} {e : E} (he : e ∈ F) (x : V) :
    netOut src tgt (F.erase e) x = netOut src tgt F x - w src tgt e x := by
  rw [netOut, netOut, ← add_sum_erase F _ he]; ring

/-- The indicator `[x = a]` in `ℤ`. -/
def ind (a x : V) : ℤ := if x = a then 1 else 0

/-- **Augmentation by layers.** For every `v` reachable in `k` residual steps there is a unit
flow sending one more unit from some `s₀ ∈ S` to `v`, agreeing with `F` on every edge with an
endpoint outside `reach k`. -/
theorem augment [Fintype V] [Fintype E] [DecidableEq E] (F : Finset E) (S : Finset V) :
    ∀ k, ∀ v ∈ reach src tgt F S k, ∃ s₀ ∈ S, ∃ G : Finset E,
      (∀ x, netOut src tgt G x = netOut src tgt F x + ind s₀ x - ind v x) ∧
      ∀ e, (src e ∉ reach src tgt F S k ∨ tgt e ∉ reach src tgt F S k) → (e ∈ G ↔ e ∈ F) := by
  classical
  intro k
  induction k with
  | zero =>
    intro v hv
    exact ⟨v, hv, F, fun x => by ring, fun _ _ => Iff.rfl⟩
  | succ k ih =>
    intro v hv
    have hout : ∀ e, (src e ∉ reach src tgt F S (k + 1) ∨ tgt e ∉ reach src tgt F S (k + 1)) →
        (src e ∉ reach src tgt F S k ∨ tgt e ∉ reach src tgt F S k) := fun e h =>
      h.imp (fun h' h'' => h' (reach_mono src tgt F S k h''))
        (fun h' h'' => h' (reach_mono src tgt F S k h''))
    by_cases hvk : v ∈ reach src tgt F S k
    · obtain ⟨s₀, hs₀, G, hG, hGe⟩ := ih v hvk
      exact ⟨s₀, hs₀, G, hG, fun e he => hGe e (hout e he)⟩
    have hv' : ∃ u ∈ reach src tgt F S k, resid src tgt F u v := by
      simp only [reach, mem_union, hvk, false_or, mem_filter, mem_univ, true_and] at hv
      exact hv
    obtain ⟨u, hu, e, he⟩ := hv'
    obtain ⟨s₀, hs₀, G, hG, hGe⟩ := ih u hu
    have hu1 : u ∈ reach src tgt F S (k + 1) := reach_mono src tgt F S k hu
    have hv1 : v ∈ reach src tgt F S (k + 1) := hv
    rcases he with ⟨heF, hs, ht⟩ | ⟨heF, ht, hs⟩
    · have heG : e ∉ G := fun h => heF ((hGe e (Or.inr (by rw [ht]; exact hvk))).1 h)
      refine ⟨s₀, hs₀, insert e G, fun x => ?_, fun e' he' => ?_⟩
      · rw [netOut_insert src tgt heG, hG, w, hs, ht, ind, ind, ind]; ring
      · have hne : e' ≠ e := by
          rintro rfl
          rcases he' with h | h
          · exact h (hs ▸ hu1)
          · exact h (ht ▸ hv1)
        rw [mem_insert, or_iff_right hne]
        exact hGe e' (hout e' he')
    · have heG : e ∈ G := (hGe e (Or.inl (by rw [hs]; exact hvk))).2 heF
      refine ⟨s₀, hs₀, G.erase e, fun x => ?_, fun e' he' => ?_⟩
      · rw [netOut_erase src tgt heG, hG, w, hs, ht, ind, ind, ind]; ring
      · have hne : e' ≠ e := by
          rintro rfl
          rcases he' with h | h
          · exact h (hs ▸ hv1)
          · exact h (ht ▸ hu1)
        rw [mem_erase, and_iff_right hne]
        exact hGe e' (hout e' he')

/-- Summing net outflows over a vertex set `X` counts each edge by whether it leaves or
enters `X`. -/
theorem sum_netOut (F : Finset E) (X : Finset V) :
    ∑ x ∈ X, netOut src tgt F x =
      ∑ e ∈ F, ((if src e ∈ X then 1 else 0) - (if tgt e ∈ X then 1 else 0) : ℤ) := by
  simp only [netOut]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [w, sum_sub_distrib, sum_ite_eq']

/-- On a cut, the value is the net outflow of the cut. -/
theorem value_eq_sum_cut {S T : Finset V} {F : Finset E} (hF : IsFlow src tgt S T F)
    {X : Finset V} (hSX : S ⊆ X) (hXT : Disjoint X T) :
    value src tgt S F = ∑ x ∈ X, netOut src tgt F x := by
  refine sum_subset hSX fun x hxX hxS => hF x hxS (disjoint_left.1 hXT hxX)

/-- **Weak duality.** Every unit flow is at most every cut. -/
theorem value_le_outCut [Fintype E] {S T : Finset V} {F : Finset E}
    (hF : IsFlow src tgt S T F) {X : Finset V} (hSX : S ⊆ X) (hXT : Disjoint X T) :
    value src tgt S F ≤ outCut src tgt X := by
  rw [value_eq_sum_cut src tgt hF hSX hXT, sum_netOut, outCut]
  calc ∑ e ∈ F, ((if src e ∈ X then 1 else 0) - (if tgt e ∈ X then 1 else 0) : ℤ)
      ≤ ∑ e ∈ F, (if src e ∈ X ∧ tgt e ∉ X then 1 else 0 : ℤ) :=
        sum_le_sum fun e _ => by split_ifs <;> simp_all
    _ ≤ ∑ e, (if src e ∈ X ∧ tgt e ∉ X then 1 else 0 : ℤ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ F) fun _ _ _ => by split_ifs <;> simp
    _ = _ := by rw [← sum_filter, sum_const, nsmul_one]

/-- **Menger's theorem (edge version, unit-capacity max-flow ≥ min-cut).** If the source set
`S` and sink set `T` are disjoint and every `S`–`T` cut has at least `k` edges, there is a unit
`S`–`T` flow of value at least `k`. -/
theorem menger_edge [Finite V] [Fintype E] {S T : Finset V} (hST : Disjoint S T) (k : ℕ)
    (hcut : ∀ X : Finset V, S ⊆ X → Disjoint X T → k ≤ outCut src tgt X) :
    ∃ F : Finset E, IsFlow src tgt S T F ∧ (k : ℤ) ≤ value src tgt S F := by
  classical
  have := Fintype.ofFinite V
  have hne : ({F | IsFlow src tgt S T F} : Finset (Finset E)).Nonempty :=
    ⟨∅, by simp only [mem_filter, mem_univ, true_and]; intro x _ _; simp [netOut]⟩
  obtain ⟨F, hFmem, hFmax⟩ := exists_max_image _ (value src tgt S) hne
  have hF : IsFlow src tgt S T F := by simpa using hFmem
  refine ⟨F, hF, ?_⟩
  by_contra hlt
  push Not at hlt
  set R : Finset V := {v | ∃ j, v ∈ reach src tgt F S j} with hR
  have hSR : S ⊆ R := fun v hv => by simp only [hR, mem_filter, mem_univ, true_and]; exact ⟨0, hv⟩
  have hclosed : ∀ u v, u ∈ R → resid src tgt F u v → v ∈ R := by
    intro u v hu huv
    simp only [hR, mem_filter, mem_univ, true_and] at hu ⊢
    obtain ⟨j, hj⟩ := hu
    refine ⟨j + 1, ?_⟩
    simp only [reach, mem_union, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨u, hj, huv⟩
  by_cases hRT : Disjoint R T
  · -- No augmenting path: the reachable set is a saturated cut.
    have hk := hcut R hSR hRT
    have hval : value src tgt S F = outCut src tgt R := by
      rw [value_eq_sum_cut src tgt hF hSR hRT, sum_netOut, outCut, natCast_card_filter]
      have h1 : ∀ e ∈ F, ((if src e ∈ R then 1 else 0) - (if tgt e ∈ R then 1 else 0) : ℤ) =
          if src e ∈ R ∧ tgt e ∉ R then 1 else 0 := by
        intro e he
        by_cases ht : tgt e ∈ R
        · have hs : src e ∈ R := hclosed _ _ ht ⟨e, Or.inr ⟨he, rfl, rfl⟩⟩
          simp [hs, ht]
        · split_ifs <;> simp_all
      rw [sum_congr rfl h1]
      refine sum_subset (subset_univ F) fun e _ heF => ?_
      by_contra hc
      have hc' : src e ∈ R ∧ tgt e ∉ R := by by_contra h; simp [h] at hc
      exact hc'.2 (hclosed _ _ hc'.1 ⟨e, Or.inl ⟨heF, rfl, rfl⟩⟩)
    omega
  · -- An augmenting path reaches `T`: the flow was not maximal.
    obtain ⟨t, htR, htT⟩ := not_disjoint_iff.1 hRT
    simp only [hR, mem_filter, mem_univ, true_and] at htR
    obtain ⟨j, hj⟩ := htR
    obtain ⟨s₀, hs₀, G, hG, -⟩ := augment src tgt F S j t hj
    have htS : t ∉ S := fun h => disjoint_left.1 hST h htT
    have hGflow : IsFlow src tgt S T G := by
      intro x hxS hxT
      have h1 : x ≠ s₀ := fun h => hxS (h ▸ hs₀)
      have h2 : x ≠ t := fun h => hxT (h ▸ htT)
      simp [hG, hF x hxS hxT, ind, h1, h2]
    have hGval : value src tgt S G = value src tgt S F + 1 := by
      simp only [value, hG, sum_sub_distrib, sum_add_distrib, ind, sum_ite_eq', hs₀, htS,
        ite_true, ite_false]
      ring
    have := hFmax G (by simpa using hGflow)
    omega

/-- **Max-flow = min-cut** for unit capacities: some cut and some unit flow have equal size. -/
theorem menger_maxflow_mincut [Finite V] [Fintype E] {S T : Finset V} (hST : Disjoint S T) :
    ∃ X : Finset V, S ⊆ X ∧ Disjoint X T ∧ ∃ F : Finset E, IsFlow src tgt S T F ∧
      value src tgt S F = outCut src tgt X ∧
      ∀ Y : Finset V, S ⊆ Y → Disjoint Y T → outCut src tgt X ≤ outCut src tgt Y := by
  classical
  have := Fintype.ofFinite V
  have hne : ({X | S ⊆ X ∧ Disjoint X T} : Finset (Finset V)).Nonempty := ⟨S, by simp [hST]⟩
  obtain ⟨X, hXmem, hXmin⟩ := exists_min_image _ (outCut src tgt) hne
  simp only [mem_filter, mem_univ, true_and] at hXmem
  obtain ⟨F, hF, hk⟩ := menger_edge src tgt hST (outCut src tgt X) fun Y hSY hYT =>
    hXmin Y (by simp [hSY, hYT])
  exact ⟨X, hXmem.1, hXmem.2, F, hF, le_antisymm (value_le_outCut src tgt hF hXmem.1 hXmem.2) hk,
    fun Y hSY hYT => hXmin Y (by simp [hSY, hYT])⟩

end MengerEdgeDisjoint
