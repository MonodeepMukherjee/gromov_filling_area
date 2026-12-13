/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Ivanov route, milestone 2: the inscribed-polygon bound `Σ det(ξᵢ, ξᵢ₊₁) ≤ 2π`

Step 8 of `plans/ivanov_disk_route.md` (Ivanov, Prop. 3.7, Euclidean case). Covectors
`ξᵢ = rᵢ (cos θᵢ, sin θᵢ)` with `0 ≤ rᵢ ≤ 1`, taken in cyclic order
(`θ₀ ≤ θ₁ ≤ ⋯ ≤ θₙ = θ₀ + 2π`), satisfy `Σᵢ det(ξᵢ, ξᵢ₊₁) ≤ 2π`, i.e. twice the area of
the polygon `ξ₀ … ξₙ₋₁` is at most twice the area `π` of the unit disk.

* `det_polar`: `det(r(cos a, sin a), s(cos b, sin b)) = r s sin(b - a)`.
* `mul_mul_sin_le`: one term is at most its angular gap.
* `sum_det_cyclic_le_two_pi`: the sharp pointwise bound.
-/

@[expose] public section

namespace IvanovPolygon

open Real Finset

/-- The `2 × 2` determinant of two plane vectors. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The covector of length `r` at angle `θ`. -/
noncomputable def polar (r θ : ℝ) : ℝ × ℝ := (r * cos θ, r * sin θ)

theorem det_polar (r s a b : ℝ) :
    det2 (polar r a) (polar s b) = r * s * sin (b - a) := by
  simp only [det2, polar, sin_sub]
  ring

/-- A single term `r s sin g` with `0 ≤ r, s ≤ 1` is at most the gap `g ≥ 0`. -/
theorem mul_mul_sin_le {r s g : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hg : 0 ≤ g) : r * s * sin g ≤ g := by
  have hrs0 : 0 ≤ r * s := mul_nonneg hr0 hs0
  have hrs1 : r * s ≤ 1 := by nlinarith
  rcases le_total 0 (sin g) with h | h
  · calc r * s * sin g ≤ 1 * sin g := mul_le_mul_of_nonneg_right hrs1 h
      _ = sin g := one_mul _
      _ ≤ g := sin_le hg
  · exact (mul_nonpos_of_nonneg_of_nonpos hrs0 h).trans hg

/-- **Inscribed-polygon bound.** Covectors of norm `≤ 1` in cyclic order around the circle
(`θ` nondecreasing on `0..n`, `θ n = θ 0 + 2π`) have `Σ det(ξᵢ, ξᵢ₊₁) ≤ 2π`. -/
theorem sum_det_cyclic_le_two_pi (n : ℕ) (r θ : ℕ → ℝ)
    (hr0 : ∀ i ≤ n, 0 ≤ r i) (hr1 : ∀ i ≤ n, r i ≤ 1)
    (hθ : ∀ i < n, θ i ≤ θ (i + 1)) (hwrap : θ n = θ 0 + 2 * π) :
    ∑ i ∈ range n, det2 (polar (r i) (θ i)) (polar (r (i + 1)) (θ (i + 1))) ≤ 2 * π := by
  have key : ∀ i ∈ range n,
      det2 (polar (r i) (θ i)) (polar (r (i + 1)) (θ (i + 1))) ≤ θ (i + 1) - θ i := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [det_polar]
    exact mul_mul_sin_le (hr0 i hi'.le) (hr1 i hi'.le) (hr0 _ hi') (hr1 _ hi')
      (sub_nonneg.2 (hθ i hi'))
  calc _ ≤ ∑ i ∈ range n, (θ (i + 1) - θ i) := sum_le_sum key
    _ = θ n - θ 0 := sum_range_sub θ n
    _ = 2 * π := by rw [hwrap]; ring

/-! ### M2b: cyclically ordered covectors (Ivanov, Def. 3.1(2) and Lemma 3.6)

Measure the unit covectors `wᵢ` by their counterclockwise angle `αᵢ ∈ [0, 2π]` from `w₀`
(so `α₀ = 0`, and the wrap `wₙ = w₀` has `αₙ = 0`). A triple `(w₀, wⱼ, wₖ)` of distinct
covectors is positively ordered iff `αⱼ < αₖ`, so Ivanov's cyclicity, applied to the
triples through index `0`, says: the nonzero `αᵢ` are nondecreasing in `i`. Coincident
covectors are allowed, including Ivanov's alternating case. The proof telescopes the
potential `Ψᵢ = h(maxⱼ≤ᵢ αⱼ) + sin αᵢ`, `h x = x - sin x`. -/

/-- `h x = x - sin x` is monotone. -/
theorem sub_sin_mono {x y : ℝ} (hxy : x ≤ y) : x - sin x ≤ y - sin y := by
  have h := lipschitzWith_sin.dist_le_mul y x
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  have := (le_abs_self (sin y - sin x)).trans h
  rw [abs_of_nonneg (sub_nonneg.2 hxy)] at this
  linarith

/-- Running maximum `maxⱼ≤ᵢ αⱼ`. -/
noncomputable def runMax (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => α 0
  | i + 1 => max (runMax α i) (α (i + 1))

theorem le_runMax (α : ℕ → ℝ) : ∀ i, ∀ j ≤ i, α j ≤ runMax α i
  | 0, j, hj => by rw [Nat.le_zero.1 hj]; exact le_refl _
  | i + 1, j, hj => by
    rcases Nat.lt_or_eq_of_le hj with h | h
    · exact (le_runMax α i j (Nat.lt_succ_iff.1 h)).trans (le_max_left _ _)
    · rw [h]; exact le_max_right _ _

theorem runMax_attained (α : ℕ → ℝ) : ∀ i, ∃ k ≤ i, runMax α i = α k
  | 0 => ⟨0, le_refl _, rfl⟩
  | i + 1 => by
    obtain ⟨k, hk, he⟩ := runMax_attained α i
    change ∃ k ≤ i + 1, max (runMax α i) (α (i + 1)) = α k
    rcases le_total (runMax α i) (α (i + 1)) with h | h
    · exact ⟨i + 1, le_refl _, max_eq_right h⟩
    · exact ⟨k, hk.trans (Nat.le_succ i), (max_eq_left h).trans he⟩

/-- A nonzero angle is the running maximum. -/
theorem eq_runMax {n : ℕ} {α : ℕ → ℝ} (h0 : ∀ i, 0 ≤ α i)
    (hord : ∀ j k, j < k → k < n → α j ≠ 0 → α k ≠ 0 → α j ≤ α k)
    {i : ℕ} (hi : i < n) (hne : α i ≠ 0) : α i = runMax α i := by
  refine le_antisymm (le_runMax α i i le_rfl) ?_
  obtain ⟨k, hk, he⟩ := runMax_attained α i
  rw [he]
  by_cases hk0 : α k = 0
  · rw [hk0]; exact h0 i
  rcases Nat.lt_or_eq_of_le hk with h | h
  · exact hord k i h hi hk0 hne
  · rw [h]

/-- **M2b.** Unit covectors at angles `θ₀ + αᵢ`, cyclically ordered in Ivanov's sense
(nonzero `αᵢ` nondecreasing), satisfy `Σᵢ sin(αᵢ₊₁ - αᵢ) ≤ 2π`. -/
theorem sum_sin_cyclic_le_two_pi (n : ℕ) (α : ℕ → ℝ) (h0 : ∀ i, 0 ≤ α i)
    (h2π : ∀ i, α i ≤ 2 * π) (hα0 : α 0 = 0) (hαn : α n = 0)
    (hord : ∀ j k, j < k → k < n → α j ≠ 0 → α k ≠ 0 → α j ≤ α k) :
    ∑ i ∈ range n, sin (α (i + 1) - α i) ≤ 2 * π := by
  set Ψ : ℕ → ℝ := fun i => (runMax α i - sin (runMax α i)) + sin (α i) with hΨ
  have step : ∀ i ∈ range n, sin (α (i + 1) - α i) ≤ Ψ (i + 1) - Ψ i := by
    intro i hi
    have hi' := mem_range.1 hi
    have hM : runMax α (i + 1) = max (runMax α i) (α (i + 1)) := rfl
    have hmono := sub_sin_mono (le_max_left (runMax α i) (α (i + 1)))
    simp only [hΨ, hM]
    by_cases ha : α i = 0 <;> by_cases hb : α (i + 1) = 0
    · rw [hb] at hmono; rw [ha, hb]; simp only [sub_zero, sin_zero]; linarith
    · have hb' : α (i + 1) = runMax α (i + 1) := by
        have : i + 1 < n := by
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi') with h | h
          · exact h
          · subst h; exact absurd hαn hb
        exact eq_runMax h0 hord this hb
      rw [hM] at hb'
      rw [← hb'] at hmono; rw [ha, ← hb', sub_zero, sin_zero]; linarith
    · rw [hb] at hmono ⊢; rw [zero_sub, sin_neg, sin_zero]; linarith
    · have ha' := eq_runMax h0 hord hi' ha
      have hb' : α (i + 1) = runMax α (i + 1) := by
        have : i + 1 < n := by
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi') with h | h
          · exact h
          · subst h; exact absurd hαn hb
        exact eq_runMax h0 hord this hb
      rw [hM] at hb'
      have hab : α i ≤ α (i + 1) := by
        rw [ha', hb']; exact le_max_left _ _
      rw [← hb', ← ha']
      have := sin_le (sub_nonneg.2 hab)
      linarith
  have hMn : runMax α n ≤ 2 * π := by
    obtain ⟨k, -, he⟩ := runMax_attained α n
    rw [he]; exact h2π k
  calc _ ≤ ∑ i ∈ range n, (Ψ (i + 1) - Ψ i) := sum_le_sum step
    _ = Ψ n - Ψ 0 := sum_range_sub Ψ n
    _ ≤ 2 * π := by
      have h2 := sub_sin_mono hMn
      simp only [hΨ, hαn, sin_zero, add_zero, runMax, hα0, sub_zero, sin_two_pi] at h2 ⊢
      linarith

/-- M2b in covector form: `Σ det(wᵢ, wᵢ₊₁) ≤ 2π` for `wᵢ = (cos(θ₀+αᵢ), sin(θ₀+αᵢ))`. -/
theorem sum_det_cyclic_unit_le_two_pi (n : ℕ) (θ₀ : ℝ) (α : ℕ → ℝ) (h0 : ∀ i, 0 ≤ α i)
    (h2π : ∀ i, α i ≤ 2 * π) (hα0 : α 0 = 0) (hαn : α n = 0)
    (hord : ∀ j k, j < k → k < n → α j ≠ 0 → α k ≠ 0 → α j ≤ α k) :
    ∑ i ∈ range n, det2 (polar 1 (θ₀ + α i)) (polar 1 (θ₀ + α (i + 1))) ≤ 2 * π := by
  simp only [det_polar, one_mul, add_sub_add_left_eq_sub]
  exact sum_sin_cyclic_le_two_pi n α h0 h2π hα0 hαn hord

end IvanovPolygon

end
