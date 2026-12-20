/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Discrete Besicovitch crossing count by double counting

Combinatorial attack: a filling disk is discretised into cells. Split the boundary circle
into four arcs; `n` "horizontal" cell-paths join arcs 1 and 3, `n` "vertical" ones join
arcs 2 and 4. Topology (Jordan) forces each horizontal path to meet each vertical one;
that is taken as a hypothesis `hcross`.

* `crossing_card_floor`: if every cell carries at most one horizontal label and one
  vertical label, then the cells number at least `n * m`.
* `crossing_weighted_floor`: a weighted version: with cell areas `≥ a`, area `≥ n m a`.
* `crossing_multiplicity_floor`: if each cell lies on at most `k` horizontal and `l`
  vertical paths, then `n m ≤ k l · #cells` (double counting incidences).

The crossing property and cell-area bounds are inputs; no filling-area conclusion
is proved here.
-/

@[expose] public section

namespace GromovFillingArea.Combinatorics

open Finset

/-- Distinct label pairs force distinct crossing cells: `n m ≤ #cells`. -/
theorem crossing_card_floor {C : Type*} (S : Finset C) (n m : ℕ)
    (H : C → ℕ) (V : C → ℕ) (c : ℕ → ℕ → C)
    (hcross : ∀ i < n, ∀ j < m, c i j ∈ S ∧ H (c i j) = i ∧ V (c i j) = j) :
    n * m ≤ S.card := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => c p.1 p.2) ↑(range n ×ˢ range m) := by
    rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq he
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
    have h1 := hcross i hp.1 j hp.2
    have h2 := hcross i' hq.1 j' hq.2
    simp only at he
    rw [he] at h1
    exact Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2)
  have := card_le_card_of_injOn (fun p : ℕ × ℕ => c p.1 p.2)
    (fun p hp => by
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, mem_coe,
        mem_product, mem_range] at hp ⊢
      exact (hcross p.1 hp.1 p.2 hp.2).1) hinj
  simpa [card_product] using this

/-- Weighted crossing floor: cells of area `≥ a ≥ 0` give total area `≥ n m a`. -/
theorem crossing_weighted_floor {C : Type*} (S : Finset C) (n m : ℕ)
    (H V : C → ℕ) (c : ℕ → ℕ → C) (area : C → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (harea : ∀ x ∈ S, a ≤ area x)
    (hcross : ∀ i < n, ∀ j < m, c i j ∈ S ∧ H (c i j) = i ∧ V (c i j) = j) :
    (n * m : ℝ) * a ≤ ∑ x ∈ S, area x := by
  have hc : ((n * m : ℕ) : ℝ) ≤ S.card := by
    exact_mod_cast crossing_card_floor S n m H V c hcross
  calc (n * m : ℝ) * a ≤ (S.card : ℝ) * a := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha
    _ = ∑ _x ∈ S, a := by simp [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, area x := sum_le_sum harea

/-- Incidence double counting: if each cell hosts at most `k * l` crossing pairs, and every
pair `(i, j)` has a crossing cell, then `n m ≤ k l · #cells`. -/
theorem crossing_multiplicity_floor {C : Type*} (S : Finset C) (n m kl : ℕ)
    (cross : ℕ → ℕ → C → Prop) [∀ i j x, Decidable (cross i j x)]
    (hcover : ∀ i < n, ∀ j < m, ∃ x ∈ S, cross i j x)
    (hmult : ∀ x ∈ S, ((range n ×ˢ range m).filter (fun p => cross p.1 p.2 x)).card ≤ kl) :
    n * m ≤ kl * S.card := by
  classical
  have h1 : n * m ≤ ∑ p ∈ range n ×ˢ range m, (S.filter (cross p.1 p.2)).card := by
    have : ∀ p ∈ range n ×ˢ range m, 1 ≤ (S.filter (cross p.1 p.2)).card := by
      intro p hp
      simp only [mem_product, mem_range] at hp
      obtain ⟨x, hx, hc⟩ := hcover p.1 hp.1 p.2 hp.2
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hc⟩⟩
    simpa [card_product] using card_nsmul_le_sum _ _ 1 this
  have h2 : ∑ p ∈ range n ×ˢ range m, (S.filter (cross p.1 p.2)).card
      = ∑ x ∈ S, ((range n ×ˢ range m).filter (fun p => cross p.1 p.2 x)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  have h3 : ∑ x ∈ S, ((range n ×ˢ range m).filter (fun p => cross p.1 p.2 x)).card
      ≤ ∑ _x ∈ S, kl := sum_le_sum hmult
  rw [sum_const, smul_eq_mul] at h3
  rw [Nat.mul_comm kl]; omega

end GromovFillingArea.Combinatorics
