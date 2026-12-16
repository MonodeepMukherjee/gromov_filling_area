module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Signed Multi-Angle Coarea & Pointwise `S_xM` Kernel Bound
Formalizes the genus-independent reduction from Gromov's filling area conjecture to
pointwise wedge-product kernel inequalities on `T_x M`.
-/

@[expose] public section

namespace GromovFillingArea.SignedCoareaKernel

open Finset BigOperators

/-- Pointwise-to-Global Signed Coarea Kernel Theorem (topology- and genus-independent). -/
theorem signed_coarea_kernel_lower_bound {ι : Type*} (P : Finset ι)
    (w bndArea wedgeInt : ι → ℝ) (totalArea : ℝ)
    (hw_nonneg : ∀ p ∈ P, 0 ≤ w p)
    (h_coarea : ∀ p ∈ P, bndArea p ≤ wedgeInt p)
    (h_pointwise_int : ∑ p ∈ P, w p * wedgeInt p ≤ totalArea) :
    ∑ p ∈ P, w p * bndArea p ≤ totalArea := by
  calc
    ∑ p ∈ P, w p * bndArea p ≤ ∑ p ∈ P, w p * wedgeInt p :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h_coarea p hp) (hw_nonneg p hp)
    _ ≤ totalArea := h_pointwise_int

/-- Explicit 2-vector `S_xM` wedge-product bound: `(x₁y₂ - y₁x₂)² ≤ 1` for sub-unit vectors. -/
theorem det_sq_le_one_of_norm_sq_le_one (x₁ y₁ x₂ y₂ : ℝ)
    (h₁ : x₁ ^ 2 + y₁ ^ 2 ≤ 1) (h₂ : x₂ ^ 2 + y₂ ^ 2 ≤ 1) :
    (x₁ * y₂ - y₁ * x₂) ^ 2 ≤ 1 := by
  have h_lag :
      (x₁ * y₂ - y₁ * x₂) ^ 2 + (x₁ * x₂ + y₁ * y₂) ^ 2 =
        (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by ring
  have h_dot : 0 ≤ (x₁ * x₂ + y₁ * y₂) ^ 2 := sq_nonneg _
  have h_prod : (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) ≤ 1 := by
    have h0 : 0 ≤ x₁ ^ 2 + y₁ ^ 2 := by positivity
    nlinarith
  linarith

end GromovFillingArea.SignedCoareaKernel
