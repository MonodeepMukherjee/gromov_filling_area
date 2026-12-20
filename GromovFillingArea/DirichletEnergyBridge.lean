module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# Dirichlet Energy Bridge for Gromov's Filling Area Conjecture

Formalizes the convex simplex lower bound connecting multi-coordinate `L^∞_n` Dirichlet
energies to the pointwise gradient envelope `∫_M max_i |∇u_i|^2`.
-/

@[expose] public section

namespace GromovFillingArea.DirichletEnergyBridge

open Finset BigOperators

/-- Convex combination bound on the `L^∞_n` gradient envelope:
    If `w i ≥ 0` with `∑ i ∈ I, w i = 1`, and each coordinate satisfies `e i ≤ m`,
    then the weighted Dirichlet energy `∑ i ∈ I, w i * e i` is bounded by the envelope `m`. -/
theorem simplex_weighted_energy_le_envelope {ι : Type*} (I : Finset ι) (w e : ι → ℝ) (m : ℝ)
    (hw_nonneg : ∀ i ∈ I, 0 ≤ w i)
    (hw_sum : ∑ i ∈ I, w i = 1)
    (he_le : ∀ i ∈ I, e i ≤ m) :
    ∑ i ∈ I, w i * e i ≤ m := by
  calc
    ∑ i ∈ I, w i * e i ≤ ∑ i ∈ I, w i * m :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (he_le i hi) (hw_nonneg i hi)
    _ = (∑ i ∈ I, w i) * m := by rw [← Finset.sum_mul]
    _ = m := by rw [hw_sum, one_mul]

/-- Uniform average corollary: `(1 / n) * ∑_{i=1}^n E(u_i) ≤ ∫_M max_i |∇u_i|^2`. -/
theorem avg_energy_le_envelope (n : ℕ) (hn : (0 : ℝ) < n) (sumE env : ℝ)
    (h : sumE ≤ n * env) :
    sumE / n ≤ env :=
  (div_le_iff₀ hn).mpr (by linarith [mul_comm (n : ℝ) env])

end GromovFillingArea.DirichletEnergyBridge
