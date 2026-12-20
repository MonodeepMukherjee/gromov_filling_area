/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PlanarArcLog

/-!
# Boundary order forces direction order (Ivanov Lemma 2.3, the form used by `CyclicFamily`)

Disjoint injective arcs from the centre of the unit disk end at boundary points `e^{iθᵢ}` with
`θ₀ < θ₁ < ⋯ < θₙ₋₁ < θ₀ + 2π`. If their initial directions are `e^{iψᵢ}`, there are
representatives `ψ'ᵢ ≡ ψᵢ (mod 2π)` with `ψ'₀ ≤ ψ'₁ ≤ ⋯ ≤ ψ'ₙ₋₁ ≤ ψ'₀ + 2π`.

This is the contrapositive of `PlanarArcOrder.pair_order`, applied to logarithms normalised
so that `Im Lᵢ 1 = θᵢ`.
-/

open Set Filter Topology Complex Real

@[expose] public section

noncomputable section

namespace PlanarDirOrder

/-- A logarithm normalised at the end point. -/
theorem exists_log_end {θ ψ : ℝ} (γ : ℝ → ℂ) (hc : ContinuousOn γ (Ioc 0 1))
    (h0 : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ≠ 0)
    (hdir : Tendsto (fun t => γ t / (‖γ t‖ : ℂ)) (𝓝[>] 0) (𝓝 (exp (ψ * I))))
    (hend : γ 1 = exp (θ * I)) :
    ∃ L : ℝ → ℂ, ∃ ψ' : ℝ, ContinuousOn L (Ioc 0 1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, exp (L t) = γ t) ∧
      Tendsto (fun t => (L t).im) (𝓝[>] 0) (𝓝 ψ') ∧ (L 1).im = θ ∧
      exp (ψ' * I) = exp (ψ * I) := by
  obtain ⟨L, hLc, hLe, hLi⟩ := PlanarArcLog.exists_log γ hc h0 hdir
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((hLe 1 ⟨one_pos, le_rfl⟩).trans hend)
  refine ⟨fun t => L t - k * (2 * π * I), ψ - 2 * π * k, hLc.sub continuousOn_const,
    fun t ht => ?_, ?_, ?_, ?_⟩
  · rw [Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one, hLe t ht]
  · have : (fun t => (L t - k * (2 * π * I)).im) = fun t => (L t).im - 2 * π * k := by
      funext t; simp; ring
    rw [this]; exact hLi.sub_const _
  · simp only [sub_im, hk]; simp
  · push_cast
    rw [show ((ψ : ℂ) - 2 * π * k) * I = ψ * I - k * (2 * π * I) by ring,
      Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one]

/-- **Direction order from boundary order** at the centre of the unit disk. -/
theorem dir_order {n : ℕ} (γ : ℕ → ℝ → ℂ) (θ ψ : ℕ → ℝ)
    (hc : ∀ i < n, ContinuousOn (γ i) (Ioc 0 1))
    (h0 : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ≠ 0)
    (hdir : ∀ i < n,
      Tendsto (fun t => γ i t / (‖γ i t‖ : ℂ)) (𝓝[>] 0) (𝓝 (exp (ψ i * I))))
    (hγ0 : ∀ i < n, Tendsto (γ i) (𝓝[>] 0) (𝓝 0))
    (hin : ∀ i < n, ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ i t‖ < 1)
    (hend : ∀ i < n, γ i 1 = exp (θ i * I))
    (hinj : ∀ i < n, ∀ j < n, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      γ i s = γ j t → i = j ∧ s = t)
    (hθ : ∀ i j, i < j → j < n → θ i < θ j) (hθw : ∀ i < n, θ i < θ 0 + 2 * π) :
    ∃ ψ' : ℕ → ℝ, (∀ i < n, exp (ψ' i * I) = exp (ψ i * I)) ∧
      (∀ i j, i < j → j < n → ψ' i ≤ ψ' j) ∧ ∀ i < n, ψ' i ≤ ψ' 0 + 2 * π := by
  have H := fun i (hi : i < n) =>
    exists_log_end (γ i) (hc i hi) (h0 i hi) (hdir i hi) (hend i hi)
  let L : ℕ → ℝ → ℂ := fun i => if hi : i < n then (H i hi).choose else fun _ => 0
  let ψ' : ℕ → ℝ := fun i => if hi : i < n then (H i hi).choose_spec.choose else 0
  have spec : ∀ i (hi : i < n), ContinuousOn (L i) (Ioc 0 1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, exp (L i t) = γ i t) ∧
      Tendsto (fun t => (L i t).im) (𝓝[>] 0) (𝓝 (ψ' i)) ∧ (L i 1).im = θ i ∧
      exp (ψ' i * I) = exp (ψ i * I) := by
    intro i hi
    simp only [L, ψ', hi, dite_true]
    exact (H i hi).choose_spec.choose_spec
  have hbd : ∀ i < n, ‖γ i 1‖ = 1 := fun i hi => by
    rw [hend i hi, norm_exp_ofReal_mul_I]
  -- the pairwise statement, contrapositive of `pair_order`
  have hpair : ∀ a < n, ∀ b < n, ∀ k : ℤ, (a ≠ b ∨ k ≠ 0) →
      θ b + 2 * π * k ≤ θ a → ψ' b + 2 * π * k ≤ ψ' a := by
    intro a ha b hb k hne hθab
    by_contra hlt
    push Not at hlt
    have hm : ∀ m ∈ ({a, b} : Set ℕ), m < n := by
      intro m hm; rcases hm with rfl | rfl
      · exact ha
      · exact hb
    have := PlanarArcOrder.pair_order (γ := γ) (L := L) (ψ := ψ') k
      (fun m h => (spec m (hm m h)).1) (fun m h => (spec m (hm m h)).2.1)
      (fun m h => PlanarArcLog.re_tendsto_atBot (γ m) (L m) (h0 m (hm m h))
        (spec m (hm m h)).2.1 (hγ0 m (hm m h)))
      (fun m h => (spec m (hm m h)).2.2.1) (fun m h => hin m (hm m h))
      (fun m h => hbd m (hm m h)) (hinj a ha b hb) hne hlt
    rw [(spec a ha).2.2.2.1, (spec b hb).2.2.2.1] at this
    linarith
  refine ⟨ψ', fun i hi => (spec i hi).2.2.2.2, fun i j hij hj => ?_, fun i hi => ?_⟩
  · simpa using hpair j hj i (hij.trans hj) 0 (Or.inl hij.ne') (by simpa using
      (hθ i j hij hj).le)
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · linarith [Real.pi_pos]
    have := hpair 0 (Nat.zero_lt_of_lt hi) i hi (-1) (Or.inr (by norm_num))
      (by push_cast; linarith [hθw i hi])
    push_cast at this
    linarith

end PlanarDirOrder
