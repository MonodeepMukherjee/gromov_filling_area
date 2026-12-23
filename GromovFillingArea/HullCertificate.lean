/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.EvenSquareRetraction
public import Batteries.Data.Nat.Lemmas

/-!
# A checker for lower bounds on the number of squares

A point of the hull of `C_{2n}` is a height function with unit steps. It is stored as a number
`a < 2 ^ n`: bit `i` says whether the height goes up from `i` to `i + 1`. A certificate consists of

* `w a b`, an edge function shifted by `s`, so that `w a b + w b a = 2 s`;
* `m a c`, an upper bound for `w a b + w b c` over all common neighbours `b` of `a` and `c`, with
  `m a c + m c a ≤ D + 4 s`.

Then the edge function is at most `D` around every square of the hull. `check` tests these
conditions, and `flux_le_of_check` proves that a certificate which passes gives
`(flux along the cycle) ≤ D * (number of squares)` for every even oriented square-celled filling of
the cycle, in every genus.
-/

open Finset

@[expose] public section

noncomputable section

namespace HullCertificate

/-! ### Codes -/

/-- Number of set bits of `a` below position `i`. -/
def ups (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ups a i + (a.testBit i).toNat

/-- Adjacency in the hull: heights differ by exactly `1` at each of the `n` positions. -/
def adjB (n a b : ℕ) : Bool :=
  (List.range n).all fun i =>
    Nat.beq (ups b n + 2 * ups a i + 1) (ups a n + 2 * ups b i) ||
      Nat.beq (ups b n + 2 * ups a i) (ups a n + 2 * ups b i + 1)

/-- Bit `i` of the code of a height function records whether it goes up from `i` to `i + 1`. -/
def code (n : ℕ) (f : ℕ → ℤ) : ℕ := Nat.ofBits fun i : Fin n => decide (f i < f (i + 1))

/-- Code of the boundary vertex `k ≤ 2 n`. -/
def cyc (n k : ℕ) : ℕ :=
  Nat.ofBits fun i : Fin n => if k ≤ n then decide (k ≤ i.val) else decide (i.val < k - n)

variable {n : ℕ} {f g : ℕ → ℤ}

theorem code_lt : code n f < 2 ^ n := Nat.ofBits_lt_two_pow _

/-- A height function is determined by its code. -/
theorem height_eq (hf : ∀ i < n, f (i + 1) = f i + 1 ∨ f (i + 1) = f i - 1) {i : ℕ}
    (hi : i ≤ n) : f i = f 0 + 2 * ups (code n f) i - i := by
  induction i with
  | zero => simp [ups]
  | succ i ih =>
    have h := ih (by omega)
    have hb : (code n f).testBit i = decide (f i < f (i + 1)) :=
      Nat.testBit_ofBits_lt _ i (by omega)
    rw [ups, hb]
    push_cast
    rcases hf i (by omega) with e | e
    · have : f i < f (i + 1) := by omega
      simp only [this, decide_true, Bool.toNat_true]
      push_cast
      omega
    · have : ¬ f i < f (i + 1) := by omega
      simp only [this, decide_false, Bool.toNat_false]
      push_cast
      omega

/-- Height functions at distance `1` have adjacent codes. -/
theorem adjB_code (hf : ∀ i < n, f (i + 1) = f i + 1 ∨ f (i + 1) = f i - 1)
    (hg : ∀ i < n, g (i + 1) = g i + 1 ∨ g (i + 1) = g i - 1)
    (hf' : f n = n - f 0) (hg' : g n = n - g 0) (h : ∀ i, g i = f i + 1 ∨ g i = f i - 1) :
    adjB n (code n f) (code n g) = true := by
  rw [adjB, List.all_eq_true]
  intro i hi
  have hi : i < n := List.mem_range.1 hi
  have a1 := height_eq hf hi.le
  have a2 := height_eq hg hi.le
  have b1 := height_eq hf le_rfl
  have b2 := height_eq hg le_rfl
  have hc := h i
  rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq]
  omega

/-! ### The checker -/

/-- All conditions on a certificate `(s, D, w, m)`, as a computation. -/
def check (n s D : ℕ) (w m : ℕ → ℕ → ℕ) : Bool :=
  ((List.range (2 ^ n)).all fun a => (List.range (2 ^ n)).all fun b =>
    Nat.beq (w a b + w b a) (2 * s) && Nat.ble (m a b + m b a) (D + 4 * s)) &&
  (List.range (2 ^ n)).all fun b => ((List.range (2 ^ n)).filter (adjB n b)).all fun a =>
    ((List.range (2 ^ n)).filter (adjB n b)).all fun c => Nat.ble (w a b + w b c) (m a c)

theorem check_iff {n s D : ℕ} {w m : ℕ → ℕ → ℕ} (h : check n s D w m = true) :
    (∀ a < 2 ^ n, ∀ b < 2 ^ n, w a b + w b a = 2 * s ∧ m a b + m b a ≤ D + 4 * s) ∧
      ∀ b < 2 ^ n, ∀ a < 2 ^ n, adjB n b a = true → ∀ c < 2 ^ n, adjB n b c = true →
        w a b + w b c ≤ m a c := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_filter,
    Nat.beq_eq, Nat.ble_eq, and_imp] at h
  exact h

/-- The edge function is at most `D` around every square of the hull. -/
theorem square_le {n s D : ℕ} {w m : ℕ → ℕ → ℕ} (h : check n s D w m = true) {a b c d : ℕ}
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hc : c < 2 ^ n) (hd : d < 2 ^ n)
    (hba : adjB n b a = true) (hbc : adjB n b c = true) (hdc : adjB n d c = true)
    (hda : adjB n d a = true) : w a b + w b c + w c d + w d a ≤ D + 4 * s := by
  obtain ⟨h1, h2⟩ := check_iff h
  have e1 := h2 b hb a ha hba c hc hbc
  have e2 := h2 d hd c hc hdc a ha hda
  have e3 := (h1 a ha c hc).2
  omega

/-! ### Soundness -/

variable (F : OrientedSquareFilling n)

/-- The code of a vertex of a filling: its image in the hull. -/
def vcode (v : F.V) : ℕ := code n (F.height v)

theorem vcode_adj (hn : 1 ≤ n) (c : F.graph.Coloring Bool) {u v : F.V} (h : F.graph.Adj u v) :
    adjB n (vcode F u) (vcode F v) = true :=
  adjB_code (fun _ hi => F.height_step hn c u hi) (fun _ hi => F.height_step hn c v hi)
    (F.height_top hn u) (F.height_top hn v) (F.height_adj hn c h)

theorem vcode_bdry {k : ℕ} (hk : k ≤ 2 * n) : vcode F (F.bdry k) = cyc n k := by
  rw [vcode, code, cyc]
  congr 1
  funext i
  have hi := i.isLt
  rw [F.height_bdry hk (by omega), F.height_bdry hk (by omega)]
  push_cast
  by_cases h : k ≤ n
  · rw [ite_eq_left h, decide_eq_decide]
    split_ifs <;> omega
  · rw [ite_eq_right h, decide_eq_decide]
    split_ifs <;> omega

/-- **Soundness of the checker.** A certificate that passes bounds its flux along the cycle by `D`
times the number of squares of any even oriented square-celled filling. -/
theorem flux_le_of_check {s D : ℕ} {w m : ℕ → ℕ → ℕ} (hn : 1 ≤ n)
    (h : check n s D w m = true) (hF : F.graph.Colorable 2) :
    ∑ k ∈ range (2 * n), ((w (cyc n k) (cyc n (k + 1)) : ℤ) - s) ≤
      D * Fintype.card F.Cell := by
  have c : F.graph.Coloring Bool := hF.toColoring (by simp)
  have hanti : ∀ p q : F.V, ((w (vcode F q) (vcode F p) : ℝ) - s) =
      -((w (vcode F p) (vcode F q) : ℝ) - s) := by
    intro p q
    have := ((check_iff h).1 _ (code_lt (f := F.height p)) _ (code_lt (f := F.height q))).1
    have e : (w (vcode F p) (vcode F q) : ℝ) + w (vcode F q) (vcode F p) = 2 * s := by
      exact_mod_cast this
    linarith
  have key := F.coherent (fun p q => (w (vcode F p) (vcode F q) : ℝ) - s) hanti
  have hle : ∀ f : F.Cell,
      ((w (vcode F (F.corner f 0)) (vcode F (F.corner f 1)) : ℝ) - s +
        ((w (vcode F (F.corner f 1)) (vcode F (F.corner f 2)) : ℝ) - s) +
        ((w (vcode F (F.corner f 2)) (vcode F (F.corner f 3)) : ℝ) - s) +
        ((w (vcode F (F.corner f 3)) (vcode F (F.corner f 0)) : ℝ) - s)) ≤ D := by
    intro f
    have a := fun i => vcode_adj F hn c (F.adj f i)
    have b := fun i => vcode_adj F hn c (F.adj f i).symm
    have := square_le h (code_lt (f := F.height (F.corner f 0)))
      (code_lt (f := F.height (F.corner f 1))) (code_lt (f := F.height (F.corner f 2)))
      (code_lt (f := F.height (F.corner f 3))) (b 0) (a 1) (b 2) (a 3)
    have e : (w (vcode F (F.corner f 0)) (vcode F (F.corner f 1)) : ℝ) +
        w (vcode F (F.corner f 1)) (vcode F (F.corner f 2)) +
        w (vcode F (F.corner f 2)) (vcode F (F.corner f 3)) +
        w (vcode F (F.corner f 3)) (vcode F (F.corner f 0)) ≤ D + 4 * s := by
      exact_mod_cast this
    linarith
  have hsum := sum_le_sum fun f (_ : f ∈ (univ : Finset F.Cell)) => hle f
  rw [key, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hb : ∑ k ∈ range (2 * n), ((w (vcode F (F.bdry k)) (vcode F (F.bdry (k + 1))) : ℝ) - s) =
      ∑ k ∈ range (2 * n), ((w (cyc n k) (cyc n (k + 1)) : ℝ) - s) := by
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    rw [vcode_bdry F (by omega), vcode_bdry F (by omega)]
  rw [hb] at hsum
  have : ((∑ k ∈ range (2 * n), ((w (cyc n k) (cyc n (k + 1)) : ℤ) - s) : ℤ) : ℝ) ≤
      ((D * Fintype.card F.Cell : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

end HullCertificate

end

end
