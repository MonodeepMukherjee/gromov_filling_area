/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PlanarStripOrder
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Disjoint arcs from the centre leave in boundary order (Ivanov Lemma 2.3, second half)

Arcs `γᵢ : (0,1] → ℂ` from the centre `0` of the unit disk to its boundary circle, pairwise
disjoint and injective, each with a continuous logarithm `Lᵢ` (`exp ∘ Lᵢ = γᵢ`) whose
imaginary part tends to the initial direction `ψᵢ` at the centre.

* `arc_order`: if the directions are in increasing order within one turn,
  `ψ₀ < ψ₁ < ⋯ < ψₙ₋₁ < ψ₀ + 2π`, then so are the lifted boundary angles
  `Im Lᵢ 1`. This is the cyclic-order statement of Ivanov's Lemma 2.3. It follows from
  `PlanarStripOrder.strip_order`, applied in log coordinates to consecutive arcs and to the
  last arc against the first one turned by `2π`, with no Jordan curve theorem.
-/

open Set Filter Topology Complex Real PlanarStripOrder

@[expose] public section

noncomputable section

namespace PlanarArcOrder

theorem exp_add_int_two_pi (w : ℂ) (k : ℤ) :
    exp (w + 2 * π * k * I) = exp w := by
  rw [Complex.exp_add, show (2 * π * k * I : ℂ) = k * (2 * π * I) by ring,
    exp_int_mul_two_pi_mul_I, mul_one]

theorem re_eq_log {L γ : ℂ} (h : exp L = γ) : L.re = Real.log ‖γ‖ := by
  rw [← h, Complex.norm_exp, Real.log_exp]

/-- **Two arcs.** Arc `j`, turned by `2πk`, stays above arc `i` if it starts above. -/
theorem pair_order {γ L : ℕ → ℝ → ℂ} {ψ : ℕ → ℝ} {i j : ℕ} (k : ℤ)
    (hc : ∀ m ∈ ({i, j} : Set ℕ), ContinuousOn (L m) (Ioc 0 1))
    (hexp : ∀ m ∈ ({i, j} : Set ℕ), ∀ t ∈ Ioc (0 : ℝ) 1, exp (L m t) = γ m t)
    (hre : ∀ m ∈ ({i, j} : Set ℕ), Tendsto (fun t => (L m t).re) (𝓝[>] 0) atBot)
    (him : ∀ m ∈ ({i, j} : Set ℕ), Tendsto (fun t => (L m t).im) (𝓝[>] 0) (𝓝 (ψ m)))
    (hin : ∀ m ∈ ({i, j} : Set ℕ), ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ m t‖ < 1)
    (hbd : ∀ m ∈ ({i, j} : Set ℕ), ‖γ m 1‖ = 1)
    (hinj : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, γ i s = γ j t → i = j ∧ s = t)
    (hne : i ≠ j ∨ k ≠ 0) (hψ : ψ i < ψ j + 2 * π * k) :
    (L i 1).im < (L j 1).im + 2 * π * k := by
  have hi : i ∈ ({i, j} : Set ℕ) := by simp
  have hj : j ∈ ({i, j} : Set ℕ) := by simp
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hneg : ∀ m ∈ ({i, j} : Set ℕ), ∀ t ∈ Ioo (0 : ℝ) 1, (L m t).re < 0 := by
    intro m hm t ht
    rw [re_eq_log (hexp m hm t ⟨ht.1, ht.2.le⟩)]
    exact Real.log_neg (norm_pos_iff.2 fun h0 => by
      have := hexp m hm t ⟨ht.1, ht.2.le⟩
      rw [h0] at this; exact Complex.exp_ne_zero _ this) (hin m hm t ht)
  have hend : ∀ m ∈ ({i, j} : Set ℕ), (L m 1).re = 0 := by
    intro m hm; rw [re_eq_log (hexp m hm 1 h1), hbd m hm, Real.log_one]
  set Γ₂ : ℝ → ℂ := fun t => L j t + 2 * π * k * I
  have hshift : ∀ t, (Γ₂ t).re = (L j t).re ∧ (Γ₂ t).im = (L j t).im + 2 * π * k := by
    intro t; simp [Γ₂]
  have := strip_order (ψ₁ := ψ i) (ψ₂ := ψ j + 2 * π * k) (L i) Γ₂ (hc i hi)
    ((hc j hj).add continuousOn_const) (hre i hi)
    (by simpa only [fun t => (hshift t).1] using hre j hj)
    (him i hi) (by simpa only [fun t => (hshift t).2] using (him j hj).add_const (2 * π * k))
    (hneg i hi) (fun t ht => (hshift t).1 ▸ hneg j hj t ht) (hend i hi)
    ((hshift 1).1 ▸ hend j hj)
    (fun s hs t ht heq => by
      have hγ : γ i s = γ j t := by
        rw [← hexp i hi s hs, ← hexp j hj t ht, heq, exp_add_int_two_pi]
      obtain ⟨rfl, rfl⟩ := hinj s hs t ht hγ
      have hk : (2 * π * k * I : ℂ) = 0 := by
        have := heq; simp only [Γ₂] at this; linear_combination -this
      have hk0 : k = 0 := by
        have : (2 * π * k : ℝ) = 0 := by
          have := congrArg Complex.im hk; simpa using this
        exact_mod_cast (mul_eq_zero.1 this).resolve_left (by positivity)
      exact hne.elim (fun h => h rfl) (fun h => h hk0))
    hψ
  simpa only [(hshift 1).2] using this

/-- **Cyclic order of disjoint arcs.** Directions increasing within one turn force the lifted
boundary angles to increase within one turn. -/
theorem arc_order {n : ℕ} (γ L : ℕ → ℝ → ℂ) (ψ : ℕ → ℝ)
    (hc : ∀ i < n, ContinuousOn (L i) (Ioc 0 1))
    (hexp : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, exp (L i t) = γ i t)
    (hre : ∀ i < n, Tendsto (fun t => (L i t).re) (𝓝[>] 0) atBot)
    (him : ∀ i < n, Tendsto (fun t => (L i t).im) (𝓝[>] 0) (𝓝 (ψ i)))
    (hin : ∀ i < n, ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ i t‖ < 1) (hbd : ∀ i < n, ‖γ i 1‖ = 1)
    (hinj : ∀ i < n, ∀ j < n, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      γ i s = γ j t → i = j ∧ s = t)
    (hψ : ∀ i j, i < j → j < n → ψ i < ψ j) (hwrap : ∀ i < n, ψ i < ψ 0 + 2 * π) :
    (∀ i j, i < j → j < n → (L i 1).im < (L j 1).im) ∧
      ∀ i < n, (L i 1).im < (L 0 1).im + 2 * π := by
  have hpair : ∀ i < n, ∀ j < n, ∀ k : ℤ, (i ≠ j ∨ k ≠ 0) → ψ i < ψ j + 2 * π * k →
      (L i 1).im < (L j 1).im + 2 * π * k := by
    intro i hi j hj k hne hlt
    have hm : ∀ m ∈ ({i, j} : Set ℕ), m < n := by
      intro m hm; rcases hm with rfl | rfl
      · exact hi
      · exact hj
    exact pair_order k (fun m h => hc m (hm m h)) (fun m h => hexp m (hm m h))
      (fun m h => hre m (hm m h)) (fun m h => him m (hm m h)) (fun m h => hin m (hm m h))
      (fun m h => hbd m (hm m h)) (hinj i hi j hj) hne hlt
  refine ⟨fun i j hij hj => ?_, fun i hi => ?_⟩
  · simpa using hpair i (hij.trans hj) j hj 0 (Or.inl hij.ne) (by simpa using hψ i j hij hj)
  · simpa using hpair i hi 0 (Nat.zero_lt_of_lt hi) 1 (Or.inr one_ne_zero)
      (by simpa using hwrap i hi)

end PlanarArcOrder
