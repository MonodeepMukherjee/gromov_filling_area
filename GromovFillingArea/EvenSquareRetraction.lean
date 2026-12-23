/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.OrientedSquareFilling
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Even square-celled fillings retract onto the hull of the cycle

A square-celled surface is even when its edge graph is bipartite. Every even filling of the cycle
`C_{2n}` maps to the bipartite injective hull of the cycle, by a map that sends edges to edges and
fixes the boundary. Cossarini (arXiv:2009.02415, section 14.1) deduces this from the general theory
of injective hulls. Here the map is explicit.

For a vertex `v` with distances `d p` to the boundary vertices, take the half differences
`(d p - d (p + n) + n) / 2` for `p < n`, and round each one to the parity of `d 0 + p`, towards
`n / 2`. The result is a height function: consecutive values differ by exactly `1`, also from
`p = n - 1` to the antipode of `0`.

* `height_step`, `height_top`: the heights of a vertex form a point of the hull;
* `height_adj`: heights of adjacent vertices differ by exactly `1` everywhere;
* `height_bdry`: on the boundary the heights are the distances along the cycle.
-/

open Finset

@[expose] public section

noncomputable section

namespace OrientedSquareFilling

/-! ### Rounding to a parity -/

/-- Round `g` to the parity of `t`, towards `n / 2`. -/
def parityRound (n g t : ℤ) : ℤ :=
  if (g - t) % 2 = 0 then g else if 2 * g ≤ n then g + 1 else g - 1

theorem parityRound_eq {n g t : ℤ} (h : (g - t) % 2 = 0) : parityRound n g t = g :=
  ite_eq_left h

/-- Rounded half differences still change by exactly `1` when all three inputs do. -/
theorem parityRound_adj {n a b t a' b' t' : ℤ} (ha : a' = a + 1 ∨ a' = a - 1)
    (hb : b' = b + 1 ∨ b' = b - 1) (ht : t' = t + 1 ∨ t' = t - 1) (hab : (a + b - n) % 2 = 0) :
    parityRound n ((a' - b' + n) / 2) t' = parityRound n ((a - b + n) / 2) t + 1 ∨
      parityRound n ((a' - b' + n) / 2) t' = parityRound n ((a - b + n) / 2) t - 1 := by
  unfold parityRound
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases ht with rfl | rfl <;>
    split_ifs <;> omega

/-- Rounding commutes with the reflection `g ↦ n - g` up to a change by exactly `1`. -/
theorem parityRound_wrap {n a b t a' b' : ℤ} (ha : a' = b + 1 ∨ a' = b - 1)
    (hb : b' = a + 1 ∨ b' = a - 1) (hab : (a + b - n) % 2 = 0) :
    n - parityRound n ((a - b + n) / 2) t =
        parityRound n ((a' - b' + n) / 2) (t + (n - 1)) + 1 ∨
      n - parityRound n ((a - b + n) / 2) t =
        parityRound n ((a' - b' + n) / 2) (t + (n - 1)) - 1 := by
  unfold parityRound
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> split_ifs <;> omega

/-! ### Heights from a distance profile -/

/-- The height function of a distance profile `d` along the cycle. -/
def heightOf (n : ℕ) (d : ℕ → ℤ) (p : ℕ) : ℤ :=
  if p < n then parityRound n ((d p - d (p + n) + n) / 2) (d 0 + p)
  else n - parityRound n ((d 0 - d n + n) / 2) (d 0)

/-- Unit steps fix the parity of a profile. -/
theorem parity_of_steps {d : ℕ → ℤ} (h : ∀ p, d (p + 1) = d p + 1 ∨ d (p + 1) = d p - 1) (p : ℕ) :
    (d p - d 0 - p) % 2 = 0 := by
  induction p with
  | zero => simp
  | succ p ih => rcases h p with e | e <;> rw [e] <;> push_cast <;> omega

variable {n : ℕ} {d e : ℕ → ℤ}

theorem heightOf_step (h : ∀ p, d (p + 1) = d p + 1 ∨ d (p + 1) = d p - 1)
    (hper : d (2 * n) = d 0) {p : ℕ} (hp : p < n) :
    heightOf n d (p + 1) = heightOf n d p + 1 ∨ heightOf n d (p + 1) = heightOf n d p - 1 := by
  have h1 := parity_of_steps h p
  have h2 := parity_of_steps h (p + n)
  push_cast at h2
  by_cases hq : p + 1 < n
  · simp only [heightOf, hp, hq, ite_true]
    have e : p + 1 + n = p + n + 1 := by omega
    rw [e]
    exact parityRound_adj (h p) (h (p + n)) (Or.inl (by push_cast; ring)) (by omega)
  · obtain rfl : n = p + 1 := by omega
    simp only [heightOf, hp, hq, ite_true, ite_false]
    have e1 := h p
    have e2 := h (p + (p + 1))
    have e3 : p + (p + 1) + 1 = 2 * (p + 1) := by ring
    rw [e3, hper] at e2
    have h3 := parity_of_steps h (p + 1)
    have := parityRound_wrap (n := ((p + 1 : ℕ) : ℤ)) (a := d 0) (b := d (p + 1)) (t := d 0)
      (a' := d p) (b' := d (p + (p + 1))) (by omega) (by omega) (by omega)
    simpa using this

theorem heightOf_top (hn : 1 ≤ n) : heightOf n d n = n - heightOf n d 0 := by
  have : 0 < n := hn
  simp [heightOf, this]

theorem heightOf_adj (h : ∀ p, d (p + 1) = d p + 1 ∨ d (p + 1) = d p - 1)
    (hde : ∀ p, e p = d p + 1 ∨ e p = d p - 1) (p : ℕ) :
    heightOf n e p = heightOf n d p + 1 ∨ heightOf n e p = heightOf n d p - 1 := by
  by_cases hp : p < n
  · have h1 := parity_of_steps h p
    have h2 := parity_of_steps h (p + n)
    push_cast at h2
    simp only [heightOf, hp, ite_true]
    exact parityRound_adj (hde p) (hde (p + n)) (by have := hde 0; omega) (by omega)
  · have h2 := parity_of_steps h n
    simp only [heightOf, hp, ite_false]
    have := parityRound_adj (n := n) (hde 0) (hde n) (hde 0) (by omega)
    omega

/-! ### Distances in a bipartite filling -/

variable (F : OrientedSquareFilling n)

/-- Distance profile of a vertex along the boundary. -/
def profile (v : F.V) (p : ℕ) : ℤ := F.graph.dist v (F.bdry p)

/-- In a bipartite filling, distances change by exactly `1` along an edge. -/
theorem dist_adj (c : F.graph.Coloring Bool) {u v : F.V} (h : F.graph.Adj u v) (x : F.V) :
    (F.graph.dist v x : ℤ) = F.graph.dist u x + 1 ∨
      (F.graph.dist v x : ℤ) = F.graph.dist u x - 1 := by
  have h1 := F.abs_dist_sub_le h x
  have h2 : |(F.graph.dist u x : ℤ) - F.graph.dist v x| ≤ 1 := by exact_mod_cast h1
  rw [abs_le] at h2
  obtain ⟨p, hp⟩ := F.connected.exists_walk_length_eq_dist u x
  obtain ⟨q, hq⟩ := F.connected.exists_walk_length_eq_dist v x
  have ep := c.even_length_iff_congr p
  have eq := c.even_length_iff_congr q
  have hne := c.valid h
  rw [hp] at ep
  rw [hq] at eq
  have : ¬ (Even (F.graph.dist u x) ↔ Even (F.graph.dist v x)) := by
    rw [ep, eq]
    revert hne
    cases c u <;> cases c v <;> cases c x <;> simp
  rw [Nat.even_iff, Nat.even_iff] at this
  omega

theorem profile_step (hn : 1 ≤ n) (c : F.graph.Coloring Bool) (v : F.V) (p : ℕ) :
    F.profile v (p + 1) = F.profile v p + 1 ∨ F.profile v (p + 1) = F.profile v p - 1 := by
  have h : F.graph.Adj (F.bdry p) (F.bdry (p + 1)) :=
    SimpleGraph.dist_eq_one_iff_adj.1 (F.isometric p 1 hn)
  have := F.dist_adj c h v
  simpa only [profile, SimpleGraph.dist_comm (v := v)] using this

theorem profile_period (v : F.V) : F.profile v (2 * n) = F.profile v 0 := by
  have := F.periodic 0
  rw [zero_add] at this
  rw [profile, profile, this]

/-! ### The retraction -/

/-- The height function of a vertex: its image in the hull of the cycle. -/
def height (v : F.V) : ℕ → ℤ := heightOf n (F.profile v)

theorem height_step (hn : 1 ≤ n) (c : F.graph.Coloring Bool) (v : F.V) {p : ℕ} (hp : p < n) :
    F.height v (p + 1) = F.height v p + 1 ∨ F.height v (p + 1) = F.height v p - 1 :=
  heightOf_step (F.profile_step hn c v) (F.profile_period v) hp

theorem height_top (hn : 1 ≤ n) (v : F.V) : F.height v n = n - F.height v 0 := heightOf_top hn

theorem height_adj (hn : 1 ≤ n) (c : F.graph.Coloring Bool) {u v : F.V} (h : F.graph.Adj u v)
    (p : ℕ) : F.height v p = F.height u p + 1 ∨ F.height v p = F.height u p - 1 :=
  heightOf_adj (F.profile_step hn c u) (fun q => F.dist_adj c h (F.bdry q)) p

/-- Distances along the boundary, for indices up to `2 n`. -/
theorem profile_bdry {k p : ℕ} (hk : k ≤ 2 * n) (hp : p ≤ 2 * n) :
    F.profile (F.bdry k) p =
      if p ≤ k then (if k ≤ p + n then (k : ℤ) - p else p + 2 * n - k)
      else if p ≤ k + n then (p : ℤ) - k else k + 2 * n - p := by
  unfold profile
  split_ifs with h1 h2 h3
  · exact_mod_cast F.dist_bdry_of_le h1 h2
  · exact_mod_cast F.dist_bdry_wrap (by omega) (by omega)
  · exact_mod_cast F.dist_bdry_of_ge (by omega) h3
  · rw [SimpleGraph.dist_comm]
    exact_mod_cast F.dist_bdry_wrap (by omega) (by omega)

/-- On the boundary the height function is the distance along the cycle. -/
theorem height_bdry {k p : ℕ} (hk : k ≤ 2 * n) (hp : p ≤ n) :
    F.height (F.bdry k) p =
      if p ≤ k then (if k ≤ p + n then (k : ℤ) - p else p + 2 * n - k) else (p : ℤ) - k := by
  set X : ℤ := if p ≤ k then (if k ≤ p + n then (k : ℤ) - p else p + 2 * n - k) else (p : ℤ) - k
    with hX
  have h0 : F.profile (F.bdry k) 0 = if k ≤ n then (k : ℤ) else 2 * n - k := by
    rw [F.profile_bdry hk (by omega)]
    split_ifs <;> omega
  have h1 : F.profile (F.bdry k) p = X := by
    rw [F.profile_bdry hk (by omega), hX]
    split_ifs <;> omega
  have h2 : F.profile (F.bdry k) (p + n) = n - X := by
    rw [F.profile_bdry hk (by omega), hX]
    push_cast
    split_ifs <;> omega
  by_cases hpn : p < n
  · have e : (X - (n - X) + n) / 2 = X := by omega
    simp only [height, heightOf, hpn, ite_true, h1, h2, e]
    refine parityRound_eq ?_
    rw [h0, hX]
    split_ifs <;> omega
  · obtain rfl : p = n := by omega
    have h3 : F.profile (F.bdry k) 0 = p - X := by
      rw [h0, hX]
      split_ifs <;> omega
    have e : (p - X - X + p) / 2 = p - X := by omega
    simp only [height, heightOf, lt_irrefl, ite_false, h1, h3, e]
    rw [parityRound_eq (by omega)]
    ring

end OrientedSquareFilling

end

end
