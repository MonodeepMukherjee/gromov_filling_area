/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# A barrier for Tannakian / holonomy approaches to the filling area conjecture

This file records, as theorems, why a "fiber-functor holonomy" argument cannot by itself
prove `2π ≤ Area(M)` for isometric fillings of the circle of length `2π`.

* **Flat part.** A holonomy representation of a simply connected filling (a disk) is
  trivial: `holonomy_trivial_of_simplyConnected`. Hence the Tannakian group
  `Aut^⊗(ω)` of the category of flat local systems, which is the Zariski closure of the
  image of holonomy, is trivial (`holonomy_range_eq_bot`), and carries no area information.
* **Curved part.** For a connection with total Chern–Weil flux `2π k` and pointwise curvature
  bound `K`, the only consequence is `2π k ≤ K · A`. For every area `A > 0` some `K`
  satisfies it (`chernWeil_constraint_satisfiable`), so the flux inequality alone admits
  arbitrarily small areas (`chernWeil_bound_not_uniform`). A `2π` lower bound must therefore
  come from an independent bound `K ≤ k`, which is equivalent to the conclusion.
-/

@[expose] public section

noncomputable section

section Flat

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Holonomy of a flat bundle on a simply connected space is trivial. -/
theorem holonomy_trivial_of_simplyConnected (x : X)
    (ρ : FundamentalGroup X x →* LinearMap.GeneralLinearGroup R V)
    (γ : FundamentalGroup X x) : ρ γ = 1 := by
  rw [Subsingleton.elim γ 1, map_one]

/-- The holonomy group (whose Zariski closure is `Aut^⊗(ω)`) is trivial. -/
theorem holonomy_range_eq_bot (x : X)
    (ρ : FundamentalGroup X x →* LinearMap.GeneralLinearGroup R V) : ρ.range = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨γ, rfl⟩
  exact (holonomy_trivial_of_simplyConnected x ρ γ ▸ Subgroup.one_mem _)

end Flat

section Curved

/-- Every area `A > 0` is compatible with total flux `2π k` under some curvature bound. -/
theorem chernWeil_constraint_satisfiable (A : ℝ) (hA : 0 < A) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ 2 * Real.pi * k ≤ K * A := by
  refine ⟨(2 * Real.pi * k + 1) / A, by positivity, ?_⟩
  rw [div_mul_cancel₀ _ hA.ne']
  linarith

/-- The flux inequality gives no uniform positive lower bound on area. -/
theorem chernWeil_bound_not_uniform (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A K : ℝ, 0 < A ∧ A < ε ∧ 0 < K ∧ 2 * Real.pi * k ≤ K * A := by
  obtain ⟨K, hK, h⟩ := chernWeil_constraint_satisfiable (ε / 2) (by positivity) k
  exact ⟨ε / 2, K, by positivity, by linarith, hK, h⟩

/-- The `2π` bound from flux needs exactly the extra hypothesis `K ≤ k`. -/
theorem chernWeil_two_pi_of_curvature_le (A K : ℝ) (k : ℕ) (hK : 0 < K)
    (hk : K ≤ k) (hflux : 2 * Real.pi * k ≤ K * A) : 2 * Real.pi ≤ A := by
  have hkpos : (0 : ℝ) < k := hK.trans_le hk
  by_contra h
  push Not at h
  have : K * A < k * (2 * Real.pi) := by
    calc K * A ≤ k * A := by nlinarith [hflux, Real.pi_pos]
      _ < k * (2 * Real.pi) := mul_lt_mul_of_pos_left h hkpos
  linarith

end Curved
