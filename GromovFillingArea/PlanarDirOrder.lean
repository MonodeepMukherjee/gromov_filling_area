/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PlanarArcLog

/-!
# Boundary order forces direction order (Ivanov Lemma 2.3, the form used by `CyclicFamily`)

Arcs from the centre of the unit disk end at boundary points `e^{iθᵢ}` with
`θ₀ < θ₁ < ⋯ < θₙ₋₁ < θ₀ + 2π`. If their initial directions are `e^{iψᵢ}`, and arcs with
different directions are disjoint, there are representatives `ψ'ᵢ ≡ ψᵢ (mod 2π)` with
`ψ'₀ ≤ ψ'₁ ≤ ⋯ ≤ ψ'ₙ₋₁ ≤ ψ'₀ + 2π`. Arcs with the same direction may meet or share a segment.

For two arcs with different directions this is the contrapositive of
`PlanarArcOrder.pair_order`, applied to logarithms normalised so that `Im Lᵢ 1 = θᵢ`. Two arcs
with the same direction are ordered by comparing both with an arc in another direction
(`order_of_dir_ne`).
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

/-- **Equal directions are ordered by comparison with a third.** Suppose `x a < x b < x a + 2π`
whenever `a < b` and the directions `e^{i x a}`, `e^{i x b}` differ. If moreover no direction is
shared by all, then `x a ≤ x b ≤ x a + 2π` for all `a < b`. -/
theorem order_of_dir_ne {n : ℕ} {x : ℕ → ℝ}
    (hlt : ∀ a b, a < b → b < n → exp (x a * I) ≠ exp (x b * I) →
      x a < x b ∧ x b < x a + 2 * π)
    (hother : ∀ a < n, ∃ c < n, exp (x c * I) ≠ exp (x a * I)) {a b : ℕ} (hab : a < b)
    (hb : b < n) : x a ≤ x b ∧ x b ≤ x a + 2 * π := by
  by_cases hdir : exp (x b * I) = exp (x a * I)
  swap
  · exact ⟨(hlt a b hab hb (Ne.symm hdir)).1.le, (hlt a b hab hb (Ne.symm hdir)).2.le⟩
  have ha := hab.trans hb
  obtain ⟨c, hc, hca⟩ := hother a ha
  have hcb : exp (x c * I) ≠ exp (x b * I) := hdir ▸ hca
  -- the difference is a multiple of `2π`
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hdir
  have hk' : x b = x a + 2 * π * k := by
    have := congrArg Complex.im hk
    simp at this
    linarith
  -- and it lies strictly between `-2π` and `4π`
  have hbd : -(2 * π) < x b - x a ∧ x b - x a < 4 * π := by
    rcases lt_trichotomy c a with h | rfl | h
    · obtain ⟨h1, h2⟩ := hlt c a h ha hca
      obtain ⟨h3, h4⟩ := hlt c b (h.trans hab) hb hcb
      constructor <;> linarith [Real.pi_pos]
    · exact absurd rfl hca
    · obtain ⟨h1, h2⟩ := hlt a c h hc hca.symm
      rcases lt_trichotomy c b with h' | rfl | h'
      · obtain ⟨h3, h4⟩ := hlt c b h' hb hcb
        constructor <;> linarith [Real.pi_pos]
      · exact absurd rfl hcb
      · obtain ⟨h3, h4⟩ := hlt b c h' hc hcb.symm
        constructor <;> linarith [Real.pi_pos]
  have h1 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos, hbd.1]
  have h2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos, hbd.2]
  have hk01 : k = 0 ∨ k = 1 := by
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (2 : ℤ) := by exact_mod_cast h2
    omega
  rcases hk01 with rfl | rfl <;> push_cast at hk' <;> constructor <;> linarith [Real.pi_pos]

/-- **Direction order from boundary order** at the centre of the unit disk. Only arcs with
different initial directions have to be disjoint. -/
theorem dir_order {n : ℕ} (γ : ℕ → ℝ → ℂ) (θ ψ : ℕ → ℝ)
    (hc : ∀ i < n, ContinuousOn (γ i) (Ioc 0 1))
    (h0 : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ≠ 0)
    (hdir : ∀ i < n,
      Tendsto (fun t => γ i t / (‖γ i t‖ : ℂ)) (𝓝[>] 0) (𝓝 (exp (ψ i * I))))
    (hγ0 : ∀ i < n, Tendsto (γ i) (𝓝[>] 0) (𝓝 0))
    (hin : ∀ i < n, ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ i t‖ < 1)
    (hend : ∀ i < n, γ i 1 = exp (θ i * I))
    (hdisj : ∀ i < n, ∀ j < n, exp (ψ i * I) ≠ exp (ψ j * I) →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, γ i s ≠ γ j t)
    (hθ : ∀ i j, i < j → j < n → θ i < θ j) (hθw : ∀ i < n, θ i < θ 0 + 2 * π) :
    ∃ ψ' : ℕ → ℝ, (∀ i < n, exp (ψ' i * I) = exp (ψ i * I)) ∧
      (∀ i j, i < j → j < n → ψ' i ≤ ψ' j) ∧ ∀ i < n, ψ' i ≤ ψ' 0 + 2 * π := by
  -- if all directions agree, one angle represents them all
  by_cases hall : ∀ i < n, exp (ψ i * I) = exp (ψ 0 * I)
  · exact ⟨fun _ => ψ 0, fun i hi => (hall i hi).symm, fun _ _ _ _ => le_rfl,
      fun _ _ => by linarith [Real.pi_pos]⟩
  push Not at hall
  obtain ⟨m, hm, hm0⟩ := hall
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
  -- two arcs with different directions, contrapositive of `pair_order`
  have hpair : ∀ a < n, ∀ b < n, ∀ k : ℤ, exp (ψ a * I) ≠ exp (ψ b * I) →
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
      (fun m h => hbd m (hm m h))
      (fun s hs t ht h => absurd h (hdisj a ha b hb hne s hs t ht))
      (Or.inl fun h => hne (by rw [h])) hlt
    rw [(spec a ha).2.2.2.1, (spec b hb).2.2.2.1] at this
    linarith
  -- so different directions are in strict order within one turn
  have hstrict : ∀ a b, a < b → b < n → exp (ψ' a * I) ≠ exp (ψ' b * I) →
      ψ' a < ψ' b ∧ ψ' b < ψ' a + 2 * π := by
    intro a b hab hb hne
    have ha := hab.trans hb
    have hne' : exp (ψ a * I) ≠ exp (ψ b * I) := by
      rwa [← (spec a ha).2.2.2.2, ← (spec b hb).2.2.2.2]
    have hθ0 : θ 0 ≤ θ a := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · exact le_rfl
      · exact (hθ 0 a h ha).le
    have h1 := hpair b hb a ha 0 hne'.symm (by simpa using (hθ a b hab hb).le)
    have h2 := hpair a ha b hb (-1) hne' (by push_cast; linarith [hθw b hb])
    push_cast at h1 h2
    refine ⟨lt_of_le_of_ne (by linarith) fun h => hne (by rw [h]),
      lt_of_le_of_ne (by linarith) fun h => hne ?_⟩
    rw [h]
    push_cast
    rw [add_mul, Complex.exp_add, exp_two_pi_mul_I, mul_one]
  -- and every direction differs from some other one
  have hother : ∀ a < n, ∃ c < n, exp (ψ' c * I) ≠ exp (ψ' a * I) := by
    intro a ha
    by_cases h : exp (ψ a * I) = exp (ψ 0 * I)
    · refine ⟨m, hm, ?_⟩
      rw [(spec m hm).2.2.2.2, (spec a ha).2.2.2.2, h]
      exact hm0
    · have hn := Nat.zero_lt_of_lt hm
      refine ⟨0, hn, ?_⟩
      rw [(spec 0 hn).2.2.2.2, (spec a ha).2.2.2.2]
      exact Ne.symm h
  refine ⟨ψ', fun i hi => (spec i hi).2.2.2.2,
    fun i j hij hj => (order_of_dir_ne hstrict hother hij hj).1, fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · linarith [Real.pi_pos]
  · exact (order_of_dir_ne hstrict hother hi0 hi).2

end PlanarDirOrder
