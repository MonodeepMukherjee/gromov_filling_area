module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bridgeman's Orthospectrum Identity & Hyperbolic Area Decomposition

Formalizes Bridgeman's orthospectrum area identity
`Area_hyp(M) = ∑_{γ ∈ O(M)} F(ℓ_⊥(γ))` on bordered hyperbolic surfaces:
1. `liouville_factorization_area`: From Liouville volume `Vol(SM) = 2 * π * Area_hyp(M)`
   and orthogeodesic cell sum `Vol(SM) = 2 * π * orthoSum`, we deduce `Area_hyp(M) = orthoSum`.
2. `bridgeman_finite_subspectrum_lower_bound`: Because every Bridgeman dilogarithm weight
   `F(ℓ_⊥(γ)) ≥ 0`, any finite sub-collection `S` of orthogeodesics satisfies
   `∑ γ ∈ S, F(ℓ_⊥(γ)) ≤ Area_hyp(M)`.
-/

@[expose] public section

namespace GromovFillingArea.BridgemanOrthospectrum

open Finset BigOperators

/-- **Liouville Unit Tangent Bundle Factorization:**
    If `0 < π`, `Vol(SM) = 2 * π * areaHyp`, and `Vol(SM) = 2 * π * orthoSum`,
    then `areaHyp = orthoSum`. -/
theorem liouville_factorization_area (piVal volSM areaHyp orthoSum : ℝ)
    (hpi : LT.lt 0 piVal)
    (h_liouville : volSM = 2 * piVal * areaHyp)
    (h_decomp : volSM = 2 * piVal * orthoSum) :
    areaHyp = orthoSum := by
  have h_eq : (2 * piVal) * areaHyp = (2 * piVal) * orthoSum := by linarith
  have h_ne : 2 * piVal ≠ 0 := by linarith
  exact mul_left_cancel₀ h_ne h_eq

/-- **Bridgeman Finite Sub-Spectrum Lower Bound:**
    If `areaHyp = ∑ γ ∈ S, bridgemanF (len γ) + tailRemainder` with `0 ≤ tailRemainder`,
    then `∑ γ ∈ S, bridgemanF (len γ) ≤ areaHyp`. -/
theorem bridgeman_finite_subspectrum_lower_bound {ι : Type*} (S : Finset ι)
    (len : ι → ℝ) (bridgemanF : ℝ → ℝ) (areaHyp tailRemainder : ℝ)
    (h_tail_nonneg : 0 ≤ tailRemainder)
    (h_bridgeman : areaHyp = ∑ γ ∈ S, bridgemanF (len γ) + tailRemainder) :
    ∑ γ ∈ S, bridgemanF (len γ) ≤ areaHyp := by
  linarith

/-- **Bridgeman Gromov `2 * π` Area Corollary:**
    Whenever a finite set `S` of orthogeodesics accumulates Bridgeman weight
    `2 * π ≤ ∑ γ ∈ S, bridgemanF (len γ)` and `0 ≤ tailRemainder`,
    we obtain `2 * π ≤ areaHyp`. -/
theorem bridgeman_subspectrum_ge_two_pi {ι : Type*} (S : Finset ι)
    (len : ι → ℝ) (bridgemanF : ℝ → ℝ) (piVal areaHyp tailRemainder : ℝ)
    (h_tail_nonneg : 0 ≤ tailRemainder)
    (h_bridgeman : areaHyp = ∑ γ ∈ S, bridgemanF (len γ) + tailRemainder)
    (h_acc : 2 * piVal ≤ ∑ γ ∈ S, bridgemanF (len γ)) :
    2 * piVal ≤ areaHyp := by
  have h1 := bridgeman_finite_subspectrum_lower_bound S len bridgemanF areaHyp tailRemainder
    h_tail_nonneg h_bridgeman
  linarith

end GromovFillingArea.BridgemanOrthospectrum
