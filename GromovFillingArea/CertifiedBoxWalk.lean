/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedLP
public import GromovFillingArea.CertifiedBoxLP

/-!
# Lockstep row walks for fast kernel box enumeration

In `GromovFillingArea.CertifiedZustBoxes*` every leaf of the box enumeration evaluates
`n(n-1)/2` table lookups `nth (nthL (Gm k) a) b`, each an `O(N)` list walk; for `n = 6`, mesh
`1/4` the kernel did not finish in an hour.  The generated `CertifiedZustFast*` modules instead
fetch, once per parent node, the rows `G (n-1-j) a_j ·` (`j < n-1`) and walk them in lockstep
while the last coordinate runs through `0, 1, …, N-1`, so a leaf costs `O(n)` additions.

* `sumNth rows b = ∑_(r ∈ rows) nth r b`;
* `walkAll m rows b f` checks `f (b + c) (sumNth rows c)` for `c < m` by repeated `tails`;
* `walkAll_spec`: soundness of the walk.
-/

@[expose] public section

namespace CertifiedBoxWalk

open CertifiedLP

/-- Head of a list, `0` if empty. -/
def hd0 : List ℕ → ℕ
  | [] => 0
  | x :: _ => x

/-- Tail of a list. -/
def tl : List ℕ → List ℕ
  | [] => []
  | _ :: l => l

/-- Sum of the heads of a list of rows. -/
def sumHeads : List (List ℕ) → ℕ
  | [] => 0
  | r :: rs => Nat.add (hd0 r) (sumHeads rs)

/-- Tails of all rows. -/
def tails : List (List ℕ) → List (List ℕ)
  | [] => []
  | r :: rs => tl r :: tails rs

/-- Column sum `∑_(r ∈ rows) nth r b`. -/
def sumNth : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | r :: rs, b => Nat.add (nth r b) (sumNth rs b)

/-- Check `f (b + c) (sumNth rows c)` for all `c < m`, walking the rows in lockstep. -/
def walkAll : ℕ → List (List ℕ) → ℕ → (ℕ → ℕ → Bool) → Bool
  | 0, _, _, _ => true
  | m + 1, rows, b, f => f b (sumHeads rows) && walkAll m (tails rows) (b + 1) f

theorem nth_tl (r : List ℕ) (b : ℕ) : nth (tl r) b = nth r (b + 1) := by
  cases r with
  | nil => rfl
  | cons x l => rfl

theorem sumHeads_eq (rows : List (List ℕ)) : sumHeads rows = sumNth rows 0 := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [sumHeads, sumNth, ih]
    cases r <;> rfl

theorem sumNth_tails (rows : List (List ℕ)) (b : ℕ) :
    sumNth (tails rows) b = sumNth rows (b + 1) := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp only [tails, sumNth, ih, nth_tl]

theorem walkAll_spec {m : ℕ} {rows : List (List ℕ)} {b : ℕ} {f : ℕ → ℕ → Bool}
    (h : walkAll m rows b f = true) : ∀ c, c < m → f (b + c) (sumNth rows c) = true := by
  induction m generalizing rows b with
  | zero => intro c hc; omega
  | succ m ih =>
    simp only [walkAll, Bool.and_eq_true] at h
    intro c hc
    rcases c with _ | c
    · simpa [sumHeads_eq] using h.1
    · have := ih h.2 c (by omega)
      rw [sumNth_tails] at this
      rw [show b + (c + 1) = b + 1 + c by omega]
      exact this

/-- `walkAll` from `0`: every `c < m` passes. -/
theorem walkAll_spec0 {m : ℕ} {rows : List (List ℕ)} {f : ℕ → ℕ → Bool}
    (h : walkAll m rows 0 f = true) {c : ℕ} (hc : c < m) : f c (sumNth rows c) = true := by
  simpa using walkAll_spec h c hc

/-- Converse of `CertifiedBoxLP.allBelow_spec`: assemble a bounded check from its slices
(used to split one large kernel `decide` into one declaration per first coordinate). -/
theorem allBelow_of_forall {n : ℕ} {p : ℕ → Bool} (h : ∀ m, m < n → p m = true) :
    CertifiedBoxLP.allBelow n p = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [CertifiedBoxLP.allBelow, Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n), ih fun m hm => h m (Nat.lt_succ_of_lt hm)⟩

end CertifiedBoxWalk
