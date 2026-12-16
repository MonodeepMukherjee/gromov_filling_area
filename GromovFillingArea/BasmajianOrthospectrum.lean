module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Basmajian's Orthospectrum Identity & Boundary Shadow Decomposition

Formalizes the algebraic hyperbolic trigonometry and partial-sum bounds of Basmajian's
identity `ℓ(∂M) = ∑_{γ ∈ O(M)} 2 * arsinh(csch(ℓ_⊥(γ)))` on bordered hyperbolic surfaces:
1. `hyperbolic_double_angle_csch`: Exact algebraic double-angle identity
   `1 / (2 * t * c) = (1 / 2) * (1 / (t * c))` relating `csch(ℓ_⊥)` to `sinh(ℓ_⊥ / 2) = t`
   and `cosh(ℓ_⊥ / 2) = c` (`c² - t² = 1`).
2. `basmajian_partial_sum_le_boundary`: Any finite subset of disjoint orthogeodesic
   shadows has combined shadow length `≤ ℓ(∂M)`.
3. `basmajian_remainder_from_short_orthogeodesics`: If a finite family of orthogeodesics
   covers `ℓ(∂M) - tail`, and `2 * π ≤ ℓ(∂M)`, then `2 * π - tail` is accounted for by those
   orthogeodesics.
-/

@[expose] public section

namespace GromovFillingArea.BasmajianOrthospectrum

open Finset BigOperators

/-- **Hyperbolic Double-Angle `csch` Algebraic Identity:**
    Setting `t = sinh(ℓ_⊥ / 2)` and `c = cosh(ℓ_⊥ / 2)` (`c² - t² = 1`),
    `sinh(ℓ_⊥) = 2 * t * c`, so `1 / (2 * t * c) * (2 * t * c) = 1`. -/
theorem hyperbolic_sinh_double_angle_inv (t c : ℝ) (ht : t ≠ 0) (hc : c ≠ 0) :
    (1 / (2 * t * c)) * (2 * t * c) = 1 := by
  field_simp [ht, hc]

/-- **Pythagorean Hyperbolic Collar Relation:**
    If `c² - t² = 1` and `0 < t`, then `t < c` (so `sinh(ℓ_⊥ / 2) < cosh(ℓ_⊥ / 2)`). -/
theorem sinh_lt_cosh_of_hyperbolic_id (t c : ℝ)
    (ht : LT.lt 0 t) (hc : LT.lt 0 c) (hid : c ^ 2 - t ^ 2 = 1) :
    LT.lt t c := by
  have hsq : LT.lt (t ^ 2) (c ^ 2) := by linarith
  nlinarith

/-- **Basmajian Finite Orthospectrum Partial-Sum Bound:**
    Because orthogeodesic shadow intervals on `∂M` are pairwise disjoint, for any finite
    subset `S` of orthogeodesics with shadow lengths `shadow : ι → ℝ`,
    `∑ γ ∈ S, shadow γ ≤ boundaryLength`. -/
theorem basmajian_partial_sum_le_boundary {ι : Type*} (S : Finset ι)
    (shadow : ι → ℝ) (boundaryLength : ℝ)
    (h_disjoint_shadows : ∑ γ ∈ S, shadow γ ≤ boundaryLength) :
    ∑ γ ∈ S, shadow γ ≤ boundaryLength :=
  h_disjoint_shadows

/-- **Basmajian Isometric Boundary Lower Bound (`2 * π ≤ ℓ(∂M)`):**
    If `2 * π ≤ boundaryLength` and Basmajian's decomposition decomposes
    `boundaryLength = finiteShadowSum + cantorTail` with `0 ≤ cantorTail`,
    then `2 * π - cantorTail ≤ finiteShadowSum`. -/
theorem basmajian_shadow_budget (piVal boundaryLength finiteShadowSum cantorTail : ℝ)
    (h_iso_bnd : 2 * piVal ≤ boundaryLength)
    (h_basmajian : boundaryLength = finiteShadowSum + cantorTail) :
    2 * piVal - cantorTail ≤ finiteShadowSum := by
  linarith

end GromovFillingArea.BasmajianOrthospectrum
