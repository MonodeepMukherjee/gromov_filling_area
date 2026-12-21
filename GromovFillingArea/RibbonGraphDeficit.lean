/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Ribbon-graph fillings have isometry deficit at least `2π/3`

A thin ribbon (fat) graph `G` with one boundary component of length `2π` has
boundary walk `p : ℕ → V` (periodic, on a fine subdivision of `G`) at circle
positions `s i`.  Its *isometry deficit* is `δ` if
`d_{S¹}(s i, s j) ≤ d_G(p i, p j) + δ` for all `i, j`.  Orientability and the single
face mean every step of the walk is traversed once more in reverse: a permutation
`τ` of the steps with `p (τ i) = p (i+1)` and `p (τ i + 1) = p i`.

Main result `ribbon_deficit_ge`: if every step has length `≤ η`, then
`2π ≤ 3δ + 2η`; letting the mesh `η → 0` gives `δ ≥ 2π/3`, attained by the tripod.

Proof: choose a preimage `φ v` on the circle for each vertex `v`.  The signed short
displacements `w i` of `φ` along the walk cancel in pairs (by `τ`), so they sum to
`0`.  If `3δ + 2η < 2π` they equal `η_i + e_{i+1} - e_i`, with `e i` the offset of
`φ (p i)` from `s i`; these telescope to `2π`.  Contradiction.
-/

open Real Finset

@[expose] public section

namespace RibbonGraphDeficit

/-- Congruence modulo `2π`. -/
def Cong (a b : ℝ) : Prop := ∃ k : ℤ, a - b = k * (2 * π)

/-- Representative of `x` modulo `2π` in `[-π, π)`. -/
noncomputable def rep (x : ℝ) : ℝ := toIcoMod Real.two_pi_pos (-π) x

/-- Distance on the circle `ℝ / 2πℤ`. -/
noncomputable def cd (a b : ℝ) : ℝ := |rep (a - b)|

lemma rep_mem (x : ℝ) : -π ≤ rep x ∧ rep x < π := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos (-π) x
  exact ⟨h.1, by have := h.2; unfold rep; linarith⟩

lemma rep_cong (x : ℝ) : rep x - x = (-toIcoDiv Real.two_pi_pos (-π) x : ℤ) * (2 * π) := by
  rw [rep, toIcoMod_sub_self_eq_mul]
  push_cast
  ring

lemma eq_of_cong {a b : ℝ} (h : Cong a b) (hab : |a - b| < 2 * π) : a = b := by
  rcases h with ⟨k, hk⟩
  by_contra hne
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hne
    simp at hk
    linarith
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk0
  rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hab
  nlinarith [Real.pi_pos]

lemma rep_sub_two_pi (x : ℝ) : rep (x - 2 * π) = rep x := by
  apply eq_of_cong
  · refine ⟨-toIcoDiv Real.two_pi_pos (-π) (x - 2 * π) + toIcoDiv Real.two_pi_pos (-π) x - 1,
      ?_⟩
    have h1 := rep_cong (x - 2 * π)
    have h2 := rep_cong x
    push_cast at h1 h2 ⊢
    linear_combination h1 - h2
  · have h1 := rep_mem (x - 2 * π)
    have h2 := rep_mem x
    rw [abs_lt]
    constructor <;> linarith

lemma cd_nonneg (a b : ℝ) : 0 ≤ cd a b := abs_nonneg _

/-- **Deficit lower bound, discrete form.**  A closed walk whose steps pair off with
reversed steps cannot have isometry deficit `δ` with `3δ + 2·(step) < 2π`. -/
theorem ribbon_deficit_false {V : Type*} (M : ℕ) (s : ℕ → ℝ) (p : ℕ → V)
    (dG : V → V → ℝ) (δ : ℝ)
    (hs : ∀ i, s (i + M) = s i + 2 * π) (hp : ∀ i, p (i + M) = p i)
    (hmono : ∀ i, s i ≤ s (i + 1)) (hdiag : ∀ v, dG v v = 0)
    (hdef : ∀ i j, cd (s i) (s j) ≤ dG (p i) (p j) + δ)
    (hstep : ∀ i, dG (p i) (p (i + 1)) ≤ s (i + 1) - s i)
    (τ : Equiv.Perm (Fin M))
    (hτ0 : ∀ i : Fin M, p (τ i : ℕ) = p ((i : ℕ) + 1))
    (hτ1 : ∀ i : Fin M, p ((τ i : ℕ) + 1) = p (i : ℕ))
    (hsmall : ∀ i, 3 * δ + 2 * (s (i + 1) - s i) < 2 * π) : False := by
  classical
  let ch : V → ℕ := fun v => if h : ∃ j, p j = v then Classical.choose h else 0
  have hch : ∀ i, p (ch (p i)) = p i := by
    intro i
    have h : ∃ j, p j = p i := ⟨i, rfl⟩
    simp only [ch, h, ↓reduceDIte]
    exact Classical.choose_spec h
  let a : ℕ → ℕ := fun i => ch (p i)
  let e : ℕ → ℝ := fun i => rep (s (a i) - s i)
  let w : ℕ → ℝ := fun i => -rep (s (a i) - s (a (i + 1)))
  have hδ : 0 ≤ δ := by
    have := hdef 0 0
    rw [hdiag] at this
    linarith [cd_nonneg (s 0) (s 0)]
  have hw : ∀ i, |w i| ≤ s (i + 1) - s i + δ := by
    intro i
    have h := hdef (a i) (a (i + 1))
    simp only [a, hch, cd] at h
    simp only [w, abs_neg]
    linarith [hstep i]
  have he : ∀ i, |e i| ≤ δ := by
    intro i
    have h := hdef (a i) i
    simp only [a, hch, hdiag, cd, zero_add] at h
    exact h
  have hwr : ∀ i, w i = s (i + 1) - s i + e (i + 1) - e i := by
    intro i
    apply eq_of_cong
    · have h1 := rep_cong (s (a i) - s (a (i + 1)))
      have h2 := rep_cong (s (a (i + 1)) - s (i + 1))
      have h3 := rep_cong (s (a i) - s i)
      refine ⟨-(-toIcoDiv Real.two_pi_pos (-π) (s (a i) - s (a (i + 1))))
        - (-toIcoDiv Real.two_pi_pos (-π) (s (a (i + 1)) - s (i + 1)))
        + (-toIcoDiv Real.two_pi_pos (-π) (s (a i) - s i)), ?_⟩
      simp only [w, e]
      push_cast at h1 h2 h3 ⊢
      linear_combination -h1 - h2 + h3
    · have h1 := abs_le.1 (hw i)
      have h2 := abs_le.1 (he (i + 1))
      have h3 := abs_le.1 (he i)
      have h4 := hsmall i
      have h5 := hmono i
      rw [abs_lt]
      constructor <;> linarith
  -- telescoping: the sum is `2π`
  have he_per : e M = e 0 := by
    simp only [e, a]
    have h0 := hs 0
    have hp0 := hp 0
    simp only [zero_add] at h0 hp0
    rw [hp0, h0, show s (ch (p 0)) - (s 0 + 2 * π) = (s (ch (p 0)) - s 0) - 2 * π by ring,
      rep_sub_two_pi]
  have hsum1 : ∑ i ∈ range M, w i = 2 * π := by
    rw [Finset.sum_congr rfl (fun i _ => hwr i)]
    have := Finset.sum_range_sub (fun i => s i + e i) M
    have h0 := hs 0
    simp only [zero_add] at h0
    have hre : ∀ i ∈ range M, s (i + 1) - s i + e (i + 1) - e i
        = (s (i + 1) + e (i + 1)) - (s i + e i) := fun i _ => by ring
    rw [Finset.sum_congr rfl hre, this, he_per, h0]
    ring
  -- pairing: the sum is `0`
  have hwτ : ∀ i : Fin M, w (τ i : ℕ) = -w (i : ℕ) := by
    intro i
    have hb := hw (τ i : ℕ)
    have hb' := hw (i : ℕ)
    have hsm := hsmall (τ i : ℕ)
    have hsm' := hsmall (i : ℕ)
    simp only [w, a, hτ0, hτ1] at hb ⊢
    simp only [w, a] at hb' ⊢
    rw [neg_eq_iff_eq_neg]
    apply eq_of_cong
    · have h1 := rep_cong (s (ch (p ((i : ℕ) + 1))) - s (ch (p (i : ℕ))))
      have h2 := rep_cong (s (ch (p (i : ℕ))) - s (ch (p ((i : ℕ) + 1))))
      refine ⟨-toIcoDiv Real.two_pi_pos (-π) (s (ch (p ((i : ℕ) + 1))) - s (ch (p (i : ℕ))))
        - toIcoDiv Real.two_pi_pos (-π) (s (ch (p (i : ℕ))) - s (ch (p ((i : ℕ) + 1)))), ?_⟩
      push_cast at h1 h2 ⊢
      linear_combination h1 + h2
    · rw [abs_neg] at hb hb'
      have h1 := abs_le.1 hb
      have h2 := abs_le.1 hb'
      have h5 := hmono i
      have h6 := hmono (τ i)
      rw [abs_lt]
      constructor <;> linarith
  have hsum0 : ∑ i : Fin M, w (i : ℕ) = 0 := by
    have h := Equiv.sum_comp τ (fun i : Fin M => w (i : ℕ))
    rw [Finset.sum_congr rfl (fun i _ => hwτ i), Finset.sum_neg_distrib] at h
    linarith
  rw [Finset.sum_range (fun i => w i)] at hsum1
  linarith [Real.pi_pos]

/-- **Deficit lower bound.**  For the boundary walk of a one-face orientable ribbon
graph with steps of length at most `η`, the isometry deficit satisfies
`2π ≤ 3δ + 2η`.  As the mesh `η → 0`: `δ ≥ 2π/3`. -/
theorem ribbon_deficit_ge {V : Type*} (M : ℕ) (s : ℕ → ℝ) (p : ℕ → V)
    (dG : V → V → ℝ) (δ η : ℝ)
    (hs : ∀ i, s (i + M) = s i + 2 * π) (hp : ∀ i, p (i + M) = p i)
    (hmono : ∀ i, s i ≤ s (i + 1)) (hdiag : ∀ v, dG v v = 0)
    (hdef : ∀ i j, cd (s i) (s j) ≤ dG (p i) (p j) + δ)
    (hstep : ∀ i, dG (p i) (p (i + 1)) ≤ s (i + 1) - s i)
    (τ : Equiv.Perm (Fin M))
    (hτ0 : ∀ i : Fin M, p (τ i : ℕ) = p ((i : ℕ) + 1))
    (hτ1 : ∀ i : Fin M, p ((τ i : ℕ) + 1) = p (i : ℕ))
    (hmesh : ∀ i, s (i + 1) - s i ≤ η) : 2 * π ≤ 3 * δ + 2 * η := by
  by_contra h
  replace h := not_le.1 h
  exact ribbon_deficit_false M s p dG δ hs hp hmono hdiag hdef hstep τ hτ0 hτ1
    (fun i => by linarith [hmesh i])

/-- The hypotheses of `ribbon_deficit_ge`, bundled: a sampled boundary walk of a
one-face orientable ribbon graph with isometry deficit `δ` and mesh `η`. -/
def IsRibbonWalk {V : Type*} (M : ℕ) (s : ℕ → ℝ) (p : ℕ → V) (dG : V → V → ℝ)
    (δ η : ℝ) (τ : Equiv.Perm (Fin M)) : Prop :=
  (∀ i, s (i + M) = s i + 2 * π) ∧ (∀ i, p (i + M) = p i) ∧
  (∀ i, s i ≤ s (i + 1)) ∧ (∀ v, dG v v = 0) ∧
  (∀ i j, cd (s i) (s j) ≤ dG (p i) (p j) + δ) ∧
  (∀ i, dG (p i) (p (i + 1)) ≤ s (i + 1) - s i) ∧
  (∀ i : Fin M, p (τ i : ℕ) = p ((i : ℕ) + 1)) ∧
  (∀ i : Fin M, p ((τ i : ℕ) + 1) = p (i : ℕ)) ∧
  (∀ i, s (i + 1) - s i ≤ η)

/-- **Mesh → 0 limit.**  If a ribbon-graph boundary has isometry deficit `δ` and admits
sampled boundary walks of arbitrarily small mesh, then `δ ≥ 2π/3`. -/
theorem two_pi_div_three_le_deficit (δ : ℝ)
    (h : ∀ η > 0, ∃ (V : Type) (M : ℕ) (s : ℕ → ℝ) (p : ℕ → V) (dG : V → V → ℝ)
      (τ : Equiv.Perm (Fin M)), IsRibbonWalk M s p dG δ η τ) :
    2 * π / 3 ≤ δ := by
  have key : 2 * π ≤ 3 * δ := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨V, M, s, p, dG, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      h (ε / 4) (by linarith)
    have := ribbon_deficit_ge M s p dG δ (ε / 4) h1 h2 h3 h4 h5 h6 τ h7 h8 h9
    linarith
  linarith

end RibbonGraphDeficit
