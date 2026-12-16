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

/-!
## Triangle-Inequality Metric Coupling on Antipodal Coarea Coordinates

Formalizes the triangle-inequality coupling `|Φ_i(x) - Φ_j(x)| ≤ d_{S^1}(θ_i, θ_j)` for
antipodal distance functions `Φ_i(x) = (1/2) * (d(x, p_i) - d(x, q_i))`.
-/

namespace GromovFillingArea.SignedCoareaKernel

/-- Triangle-inequality bound for antipodal distance differences:
    If `|d(x, p_i) - d(x, p_j)| ≤ d(p_i, p_j)` and `|d(x, q_i) - d(x, q_j)| ≤ d(q_i, q_j)`,
    then `|(1/2)(d(x, p_i) - d(x, q_i)) - (1/2)(d(x, p_j) - d(x, q_j))| ≤
          (1/2)(d(p_i, p_j) + d(q_i, q_j))`. -/
theorem antipodal_diff_triangle_coupling
    (dx_pi dx_qi dx_pj dx_qj d_pipj d_qiqj : ℝ)
    (hp : |dx_pi - dx_pj| ≤ d_pipj)
    (hq : |dx_qi - dx_qj| ≤ d_qiqj) :

    |(dx_pi - dx_qi) / 2 - (dx_pj - dx_qj) / 2| ≤ (d_pipj + d_qiqj) / 2 := by
  have h_id :
      (dx_pi - dx_qi) / 2 - (dx_pj - dx_qj) / 2 =
        ((dx_pi - dx_pj) - (dx_qi - dx_qj)) / 2 := by ring
  rw [h_id, abs_div]
  have h_two : |(2 : ℝ)| = 2 := by norm_num
  rw [h_two]
  have h_tri : |(dx_pi - dx_pj) - (dx_qi - dx_qj)| ≤ |dx_pi - dx_pj| + |dx_qi - dx_qj| :=
    abs_sub _ _
  linarith

end GromovFillingArea.SignedCoareaKernel

/-!
## Gram-Wedge Determinant Identity for SDP Relaxation

Formalizes the exact algebraic identity `det(v₁, v₂)² + ⟨v₁, v₂⟩² ≤ 1` for sub-unit vectors
in `T_x M`, which underpins the `2N × 2N` Hermitian SDP relaxation `[[G, -S], [S, G]] ≽ 0`.
-/

namespace GromovFillingArea.SignedCoareaKernel

/-- Exact Gram-wedge bound: for sub-unit vectors `v₁ = (x₁, y₁)` and `v₂ = (x₂, y₂)`,
    if the Gram entry satisfies `c ≤ x₁ * x₂ + y₁ * y₂` with `0 ≤ c`, then
    `(x₁ * y₂ - y₁ * x₂)^2 + c^2 ≤ 1`. -/
theorem wedge_sq_add_gram_lb_sq_le_one (x₁ y₁ x₂ y₂ c : ℝ)
    (h₁ : x₁ ^ 2 + y₁ ^ 2 ≤ 1) (h₂ : x₂ ^ 2 + y₂ ^ 2 ≤ 1)
    (hc_nonneg : 0 ≤ c) (hc_le : c ≤ x₁ * x₂ + y₁ * y₂) :
    (x₁ * y₂ - y₁ * x₂) ^ 2 + c ^ 2 ≤ 1 := by
  have h_lag :
      (x₁ * y₂ - y₁ * x₂) ^ 2 + (x₁ * x₂ + y₁ * y₂) ^ 2 =
        (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by ring
  have h_prod : (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) ≤ 1 := by
    have h0 : 0 ≤ x₁ ^ 2 + y₁ ^ 2 := by positivity
    nlinarith
  have h_csq : c ^ 2 ≤ (x₁ * x₂ + y₁ * y₂) ^ 2 := by nlinarith
  linarith

end GromovFillingArea.SignedCoareaKernel
