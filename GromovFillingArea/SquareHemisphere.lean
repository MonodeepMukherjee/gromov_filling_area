/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.SharpSquareCount
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The square-celled hemisphere

`hemisphere n` is an even oriented square-celled filling of the cycle `C_{2n}` without shortcuts
with exactly `n (n - 1) / 2` squares, for every `n`. It shows that the bound of
`SharpSquareCount.card_ge` is sharp and that the definition of a filling is not vacuous.

It is the classical tiling of the `2n`-gon by rhombi. The vertices are the intervals `[i, j)` with
`0 ≤ i ≤ j ≤ n`, as finite sets, and the square for `i < j` has the corners `[i, j)`, `[i, j + 1)`,
`[i + 1, j + 1)`, `[i + 1, j)`. All of this lives in the graph of finite sets of natural numbers,
where two sets are adjacent when they differ in one element. Distances in that graph are at least
the size of the symmetric difference, so there are no shortcuts.
-/

open Finset
open scoped symmDiff

@[expose] public section

noncomputable section

namespace SquareHemisphere

/-! ### The graph of finite sets -/

/-- Two finite sets are adjacent when they differ in exactly one element. -/
def cube : SimpleGraph (Finset ℕ) where
  Adj s t := (s ∆ t).card = 1
  symm := ⟨fun s t h => by rwa [symmDiff_comm]⟩
  loopless := ⟨fun s h => by simp at h⟩

theorem cube_adj {s t : Finset ℕ} : cube.Adj s t ↔ (s ∆ t).card = 1 := Iff.rfl

theorem reachable_empty (s : Finset ℕ) : cube.Reachable s ∅ := by
  induction s using Finset.induction_on with
  | empty => exact SimpleGraph.Reachable.refl _
  | insert a s ha ih =>
    refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
    have : insert a s ∆ s = {a} := by
      ext x
      simp only [mem_symmDiff, mem_insert, mem_singleton]
      by_cases hx : x = a
      · subst hx; simp [ha]
      · simp [hx]
    rw [cube_adj, this, card_singleton]

theorem cube_connected : cube.Connected :=
  ⟨fun s t => (reachable_empty s).trans (reachable_empty t).symm⟩

theorem card_symmDiff_le_length {s t : Finset ℕ} (p : cube.Walk s t) :
    (s ∆ t).card ≤ p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rename_i u v w
    have h1 : (u ∆ w).card ≤ (u ∆ v ∪ v ∆ w).card := card_le_card (symmDiff_triangle u v w)
    have h2 := card_union_le (u ∆ v) (v ∆ w)
    have h3 : (u ∆ v).card = 1 := h
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem card_symmDiff_le_dist (s t : Finset ℕ) : (s ∆ t).card ≤ cube.dist s t := by
  obtain ⟨p, hp⟩ := cube_connected.exists_walk_length_eq_dist s t
  rw [← hp]
  exact card_symmDiff_le_length p

/-- The parity of the number of elements is a proper colouring. -/
def parity : cube.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun s => decide (s.card % 2 = 0)) fun {s t} h => by
    have h1 : (s ∆ t).card = 1 := h
    have h2 : (s ∆ t).card = (s \ t).card + (t \ s).card := by
      rw [symmDiff_def]
      exact card_union_of_disjoint disjoint_sdiff_sdiff
    have h3 := card_sdiff_add_card_inter s t
    have h4 := card_sdiff_add_card_inter t s
    rw [inter_comm] at h4
    simp only [ne_eq, decide_eq_decide]
    omega

/-! ### The boundary -/

/-- Boundary vertices: `[0, r)` for `r ≤ n`, then `[r - n, n)`, with `r = k mod 2n`. -/
def rim (n k : ℕ) : Finset ℕ :=
  if k % (2 * n) ≤ n then Ico 0 (k % (2 * n)) else Ico (k % (2 * n) - n) n

theorem card_symmDiff_Ico {a b c d : ℕ} (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) :
    (Ico a b ∆ Ico c d).card = (c - a) + (d - b) := by
  have : Ico a b ∆ Ico c d = Ico a c ∪ Ico b d := by
    ext x
    simp only [mem_symmDiff, mem_union, mem_Ico]
    omega
  rw [this, card_union_of_disjoint, Nat.card_Ico, Nat.card_Ico]
  rw [disjoint_left]
  intro x
  simp only [mem_Ico]
  omega

theorem card_symmDiff_Ico_of_le {a b c d : ℕ} (h : b ≤ c) :
    (Ico a b ∆ Ico c d).card = (b - a) + (d - c) := by
  have hd : Disjoint (Ico a b) (Ico c d) := by
    rw [disjoint_left]
    intro x
    simp only [mem_Ico]
    omega
  rw [hd.symmDiff_eq_sup]
  exact (card_union_of_disjoint hd).trans (by rw [Nat.card_Ico, Nat.card_Ico])

theorem card_symmDiff_rim {n d : ℕ} (hn : 1 ≤ n) (j : ℕ) (hd : d ≤ n) :
    (rim n j ∆ rim n (j + d)).card = d := by
  have h1 : j % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
  have h2 : (j + d) % (2 * n) = j % (2 * n) + d ∨
      (j + d) % (2 * n) + 2 * n = j % (2 * n) + d := by
    rw [← Nat.mod_add_mod]
    rcases lt_or_ge (j % (2 * n) + d) (2 * n) with h | h
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · right
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
  have h3 : (j + d) % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
  unfold rim
  generalize j % (2 * n) = r at *
  generalize (j + d) % (2 * n) = q at *
  split_ifs with a b b
  · rcases h2 with h | h
    · rw [card_symmDiff_Ico le_rfl (by omega) (by omega)]; omega
    · rw [symmDiff_comm, card_symmDiff_Ico le_rfl (by omega) (by omega)]; omega
  · rw [card_symmDiff_Ico (by omega) (by omega) (by omega)]; omega
  · rw [symmDiff_comm, card_symmDiff_Ico_of_le (by omega)]; omega
  · rw [card_symmDiff_Ico (by omega) (by omega) (by omega)]; omega

theorem dist_rim {n d : ℕ} (hn : 1 ≤ n) (j : ℕ) (hd : d ≤ n) :
    cube.dist (rim n j) (rim n (j + d)) = d := by
  refine le_antisymm ?_ ?_
  · clear hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : cube.dist (rim n (j + d)) (rim n (j + d + 1)) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.2 (card_symmDiff_rim hn (j + d) hn)
      have := cube_connected.dist_triangle (u := rim n j) (v := rim n (j + d))
        (w := rim n (j + d + 1))
      rw [← add_assoc]
      omega
  · calc d = (rim n j ∆ rim n (j + d)).card := (card_symmDiff_rim hn j hd).symm
      _ ≤ _ := card_symmDiff_le_dist _ _

/-! ### The squares -/

/-- Corners of the square with lower end `i` and upper end `j`. -/
def corner (i j : ℕ) : Fin 4 → Finset ℕ :=
  ![Ico i j, Ico i (j + 1), Ico (i + 1) (j + 1), Ico (i + 1) j]

theorem corner_adj {i j : ℕ} (h : i < j) (k : Fin 4) :
    cube.Adj (corner i j k) (corner i j (k + 1)) := by
  rw [cube_adj]
  fin_cases k
  · change (Ico i j ∆ Ico i (j + 1)).card = 1
    rw [card_symmDiff_Ico le_rfl (by omega) (by omega)]; omega
  · change (Ico i (j + 1) ∆ Ico (i + 1) (j + 1)).card = 1
    rw [card_symmDiff_Ico (by omega) (by omega) le_rfl]; omega
  · change (Ico (i + 1) (j + 1) ∆ Ico (i + 1) j).card = 1
    rw [symmDiff_comm, card_symmDiff_Ico le_rfl (by omega) (by omega)]; omega
  · change (Ico (i + 1) j ∆ Ico i j).card = 1
    rw [symmDiff_comm, card_symmDiff_Ico (by omega) (by omega) le_rfl]; omega

theorem sum_triangle (w : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, ∑ i ∈ range j, (w i (j + 1) - w i j) =
      ∑ i ∈ range n, w i n - ∑ i ∈ range n, w i (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_sub_distrib, sum_range_succ (fun i => w i (n + 1)),
      sum_range_succ (fun i => w i (i + 1))]
    ring

/-- The squares add up to the boundary cycle. -/
theorem coherent (n : ℕ) (g : Finset ℕ → Finset ℕ → ℝ) (hg : ∀ p q, g q p = -g p q) :
    ∑ j ∈ range n, ∑ i ∈ range j,
        (g (Ico i j) (Ico i (j + 1)) + g (Ico i (j + 1)) (Ico (i + 1) (j + 1)) +
          g (Ico (i + 1) (j + 1)) (Ico (i + 1) j) + g (Ico (i + 1) j) (Ico i j)) =
      ∑ k ∈ range (2 * n), g (rim n k) (rim n (k + 1)) := by
  have e1 : ∀ i j, g (Ico i j) (Ico i (j + 1)) + g (Ico i (j + 1)) (Ico (i + 1) (j + 1)) +
      g (Ico (i + 1) (j + 1)) (Ico (i + 1) j) + g (Ico (i + 1) j) (Ico i j) =
      (g (Ico i j) (Ico i (j + 1)) - g (Ico (i + 1) j) (Ico (i + 1) (j + 1))) +
      (g (Ico i (j + 1)) (Ico (i + 1) (j + 1)) - g (Ico i j) (Ico (i + 1) j)) := by
    intro i j
    rw [hg (Ico (i + 1) j) (Ico (i + 1) (j + 1)), hg (Ico i j) (Ico (i + 1) j)]
    ring
  simp only [e1, sum_add_distrib]
  rw [sum_triangle (fun i j => g (Ico i j) (Ico (i + 1) j))]
  have e2 : ∀ j, ∑ i ∈ range j,
      (g (Ico i j) (Ico i (j + 1)) - g (Ico (i + 1) j) (Ico (i + 1) (j + 1))) =
      g (Ico 0 j) (Ico 0 (j + 1)) - g ∅ (Ico j (j + 1)) := by
    intro j
    rw [sum_range_sub' (fun i => g (Ico i j) (Ico i (j + 1))), Ico_self]
  have e3 : ∀ i, g (Ico i (i + 1)) (Ico (i + 1) (i + 1)) = -g ∅ (Ico i (i + 1)) := by
    intro i
    rw [Ico_self, hg]
  simp only [e2, e3, sum_sub_distrib, sum_neg_distrib]
  have hr : ∀ k ∈ range n, g (rim n k) (rim n (k + 1)) = g (Ico 0 k) (Ico 0 (k + 1)) := by
    intro k hk
    have hk := mem_range.1 hk
    have a : k % (2 * n) = k := Nat.mod_eq_of_lt (by omega)
    have b : (k + 1) % (2 * n) = k + 1 := Nat.mod_eq_of_lt (by omega)
    rw [rim, rim, a, b, ite_eq_left (by omega), ite_eq_left (by omega)]
  have hs : ∀ k ∈ range n,
      g (rim n (n + k)) (rim n (n + k + 1)) = g (Ico k n) (Ico (k + 1) n) := by
    intro k hk
    have hk := mem_range.1 hk
    have a : rim n (n + k) = Ico k n := by
      rw [rim, Nat.mod_eq_of_lt (by omega)]
      split_ifs with h
      · obtain rfl : k = 0 := by omega
        rfl
      · congr 1; omega
    have b : rim n (n + k + 1) = Ico (k + 1) n := by
      rcases Nat.lt_or_ge (k + 1) n with h | h
      · rw [rim, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
        congr 1; omega
      · have : n + k + 1 = 2 * n := by omega
        rw [rim, this, Nat.mod_self, ite_eq_left (by omega), Ico_self, Ico_eq_empty (by omega)]
    rw [a, b]
  rw [two_mul, sum_range_add, sum_congr rfl hr, sum_congr rfl hs]
  ring

/-! ### The filling -/

/-- The square-celled hemisphere filling `C_{2n}`. -/
def hemisphere (n : ℕ) (hn : 1 ≤ n) : OrientedSquareFilling n where
  V := Finset ℕ
  graph := cube
  connected := cube_connected
  Cell := Σ j : Fin n, Fin j.val
  corner f := corner f.2 f.1
  adj f i := corner_adj f.2.isLt i
  bdry := rim n
  periodic k := by simp [rim]
  coherent g hg := by
    rw [← coherent n g hg, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  isometric j d hd := dist_rim hn j hd

theorem hemisphere_even (n : ℕ) (hn : 1 ≤ n) : (hemisphere n hn).graph.Colorable 2 :=
  (parity.colorable).mono (by simp)

theorem card_hemisphere (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (hemisphere n hn).Cell = n * (n - 1) / 2 := by
  change Fintype.card (Σ j : Fin n, Fin j.val) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => j), sum_range_id]

/-- **The discrete filling area of the cycle `C_{2n}` is `n (n - 1) / 2` for `n ≤ 7`**, over even
oriented square-celled surfaces of every genus. -/
theorem isLeast_card {n : ℕ} (h1 : 1 ≤ n) (h7 : n ≤ 7) :
    IsLeast {c | ∃ F : OrientedSquareFilling n, F.graph.Colorable 2 ∧ Fintype.card F.Cell = c}
      (n * (n - 1) / 2) := by
  refine ⟨⟨hemisphere n h1, hemisphere_even n h1, card_hemisphere n h1⟩, ?_⟩
  rintro c ⟨F, hF, rfl⟩
  exact SharpSquareCount.card_ge h7 F hF

end SquareHemisphere

end

end
