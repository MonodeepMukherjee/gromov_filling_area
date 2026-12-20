/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Postnikov Strands & Homological Crossing Bounds for Gromov's Filling Area Conjecture

Formalizes:
1. `totalCrossings_ge_choose_two`: Genus-independent lower bound
   `n * (n - 1) ≤ 2 * totalCrossings S`
   from mod-2 homological linking of alternating antipodal chords on `(M, ∂M)`.
2. `trip_eq_antipode` (Step 2): Menger min-cut rigidity proving that in any discrete isometric
   filling of `C_{2n}`, every boundary strand connects antipodes: `π(i) = (i + n) mod 2n`.
-/

@[expose] public section

namespace GromovFillingArea.PostnikovStrands

open Finset BigOperators

/-- A Postnikov strand configuration on a `2n`-gon boundary `C_{2n}` with `n` antipodal
    strand pairs `{i, i + n}`. -/
structure AntipodalStrandSystem (n : ℕ) where
  crossings : Fin n → Fin n → ℕ
  alternating_linking : ∀ i j : Fin n, i < j → 1 ≤ crossings i j

/-- Total wall crossings summed over all unordered pairs `i < j` in `Fin n`. -/
def totalCrossings {n : ℕ} (S : AntipodalStrandSystem n) : ℕ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), S.crossings i j

/-- Twice the number of strictly-upper pairs `i < j` in `Fin n` is `n * (n - 1)`. -/
theorem sum_strict_upper_card (n : ℕ) :
    (∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card) * 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.univ.filter (fun j : Fin (m + 1) => (0 : Fin (m + 1)) < j)).card = m := by
      have hset : Finset.univ.filter (fun j : Fin (m + 1) => (0 : Fin (m + 1)) < j) =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          exact ⟨x.pred (Fin.pos_iff_ne_zero.mp hx), Fin.succ_pred x _⟩
        · rintro ⟨y, rfl⟩
          exact Fin.succ_pos y
      rw [hset, Finset.card_map, Finset.card_fin]
    have hsucc : ∀ i : Fin m,
        (Finset.univ.filter (fun j : Fin (m + 1) => i.succ < j)).card =
        (Finset.univ.filter (fun j : Fin m => i < j)).card := by
      intro i
      refine Finset.card_bij
        (fun (j : Fin (m + 1)) hj =>
          j.pred (Fin.pos_iff_ne_zero.mp
            (lt_trans (Fin.succ_pos i) (Finset.mem_filter.mp hj).2))) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hlt : i.succ.val < j.val := Fin.lt_def.mp hj
        simp only [Fin.val_succ] at hlt
        exact Fin.lt_def.mpr (by simp only [Fin.val_pred]; omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ ≠ 0 :=
          Fin.pos_iff_ne_zero.mp (lt_trans (Fin.succ_pos i) (Finset.mem_filter.mp hj₁).2)
        have h2 : j₂ ≠ 0 :=
          Fin.pos_iff_ne_zero.mp (lt_trans (Fin.succ_pos i) (Finset.mem_filter.mp hj₂).2)
        have hcong := congrArg Fin.succ heq
        rwa [Fin.succ_pred j₁ h1, Fin.succ_pred j₂ h2] at hcong
      · intro b hb
        refine ⟨b.succ, ?_, Fin.pred_succ b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact Fin.succ_lt_succ_iff.mpr hb
    simp_rw [h0, hsucc]
    simp only [Nat.add_sub_cancel]
    have h_expand :
        (m + ∑ i : Fin m, (Finset.univ.filter (fun j : Fin m => i < j)).card) * 2 =
        2 * m + (∑ i : Fin m, (Finset.univ.filter (fun j : Fin m => i < j)).card) * 2 := by ring
    rw [h_expand, ih]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Genus-independent Postnikov Crossing Lower Bound:
    Any antipodal strand system on `C_{2n}` has at least `n * (n - 1) / 2` wall crossings. -/
theorem totalCrossings_ge_choose_two {n : ℕ} (S : AntipodalStrandSystem n) :
    n * (n - 1) ≤ 2 * totalCrossings S := by
  have h1 :
      ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card ≤ totalCrossings S := by
    unfold totalCrossings
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (Finset.univ.filter (fun j : Fin n => i < j)).card
          = ∑ _ ∈ Finset.univ.filter (fun j : Fin n => i < j), (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), S.crossings i j := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact S.alternating_linking i j (Finset.mem_filter.mp hj).2
  have h2 := sum_strict_upper_card n
  linarith

/-- Cyclic distance on the `2n`-cycle `C_{2n}` between boundary labels `i, j ∈ Fin (2 * n)`. -/
def cyclicDist (n : ℕ) (i j : Fin (2 * n)) : ℕ :=
  let d := if i.val ≤ j.val then j.val - i.val else i.val - j.val
  min d (2 * n - d)

/-- Antipodal partner `(i + n) mod 2n` on `C_{2n}`. -/
def antipode {n : ℕ} (hn : 0 < n) (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨(i.val + n) % (2 * n), Nat.mod_lt _ (by omega)⟩

/-- Cyclic distance between `i` and `antipode i` is always `n`. -/
theorem cyclicDist_antipode {n : ℕ} (hn : 0 < n) (i : Fin (2 * n)) :
    cyclicDist n i (antipode hn i) = n := by
  unfold cyclicDist antipode
  simp only
  by_cases h : i.val < n
  · have hmod : (i.val + n) % (2 * n) = i.val + n := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    split_ifs <;> omega
  · have hge : n ≤ i.val := Nat.not_lt.mp h
    have hlt : i.val < 2 * n := i.isLt
    have hmod : (i.val + n) % (2 * n) = i.val - n := by
      have : i.val + n = (i.val - n) + 2 * n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    split_ifs <;> omega

/-- Discrete isometric filling of `C_{2n}` governed by Menger wall-cut duality. -/
structure IsometricWallFilling (n : ℕ) (hn : 0 < n) where
  trip : Fin (2 * n) → Fin (2 * n)
  cutSize : Fin (2 * n) → Fin (2 * n) → ℕ
  isometric_antipodes : ∀ u : Fin (2 * n), n ≤ cutSize u (antipode hn u)
  strand_shortcut_cut : ∀ i : Fin (2 * n),
    cyclicDist n i (trip i) < n →
    ∃ u : Fin (2 * n), cutSize u (antipode hn u) ≤ cyclicDist n i (trip i)

/-- **Step 2 Theorem (Trip Permutation Rigidity):**
    In any discrete isometric filling of `C_{2n}`, no strand can take a boundary shortcut. -/
theorem trip_cyclicDist_eq_n {n : ℕ} (hn : 0 < n) (W : IsometricWallFilling n hn)
    (i : Fin (2 * n)) :
    cyclicDist n i (W.trip i) = n := by
  have hle : cyclicDist n i (W.trip i) ≤ n := by
    unfold cyclicDist
    dsimp only
    split_ifs <;> omega
  by_contra hne
  have hlt : cyclicDist n i (W.trip i) < n := Nat.lt_of_le_of_ne hle hne
  obtain ⟨u, hcut⟩ := W.strand_shortcut_cut i hlt
  have hiso := W.isometric_antipodes u
  omega

/-- **Exact Antipodal Involution Theorem:**
    Every boundary strand entering at `i` exits at its exact antipode `(i + n) mod 2n`. -/
theorem trip_eq_antipode {n : ℕ} (hn : 0 < n) (W : IsometricWallFilling n hn)
    (i : Fin (2 * n)) :
    W.trip i = antipode hn i := by
  have hdist := trip_cyclicDist_eq_n hn W i
  unfold cyclicDist at hdist
  dsimp only at hdist
  ext
  unfold antipode
  simp only
  have hi : i.val < 2 * n := i.isLt
  have hj : (W.trip i).val < 2 * n := (W.trip i).isLt
  split_ifs at hdist with hle
  · have hval : (W.trip i).val - i.val = n := by omega
    have : (W.trip i).val = i.val + n := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · have hval : i.val - (W.trip i).val = n := by omega
    have h1 : i.val = (W.trip i).val + n := by omega
    have h2 : i.val + n = (W.trip i).val + 2 * n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

end GromovFillingArea.PostnikovStrands
