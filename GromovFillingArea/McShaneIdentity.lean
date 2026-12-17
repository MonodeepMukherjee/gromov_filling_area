module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# McShane's Identity & Mirzakhani Bordered Hyperbolic Surface Identity

Formalizes the algebraic structure of McShane's identity (`∑ 1 / (1 + exp ℓ(γ)) = 1 / 2`),
Mirzakhani's bordered generalization (`∑ D(L₀, ℓ(γ), ℓ(γ)) = L₀`), and Markoff Vieta mutations.
-/

@[expose] public section

namespace GromovFillingArea.McShaneIdentity

open Finset BigOperators

/-- McShane summand weight `1 / (1 + exp(ℓ))` parameterized by `eL = exp(ℓ)`. -/
noncomputable def mcshaneWeight (eL : ℝ) : ℝ :=
  1 / (1 + eL)

/-- **Positivity & Boundedness of McShane Summands:**
    Whenever `eL` is positive, `mcshaneWeight eL` lies strictly between `0` and `1`. -/
theorem mcshaneWeight_pos_and_lt_one (eL : ℝ) (heL : LT.lt 0 eL) :
    LT.lt 0 (mcshaneWeight eL) ∧ LT.lt (mcshaneWeight eL) 1 := by
  unfold mcshaneWeight
  have hden : LT.lt 0 (1 + eL) := by linarith
  refine ⟨div_pos zero_lt_one hden, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- **McShane Finite Sub-Spectrum Bound:**
    If `1 / 2 = ∑ γ ∈ S, mcshaneWeight (eL γ) + tail` with `0 ≤ tail`,
    then `∑ γ ∈ S, mcshaneWeight (eL γ) ≤ 1 / 2`. -/
theorem mcshane_finite_subsum_le_half {ι : Type*} (S : Finset ι)
    (eL : ι → ℝ) (tail : ℝ)
    (h_tail : 0 ≤ tail)
    (h_mcshane : (1 / 2 : ℝ) = ∑ γ ∈ S, mcshaneWeight (eL γ) + tail) :
    ∑ γ ∈ S, mcshaneWeight (eL γ) ≤ 1 / 2 := by
  linarith

/-- **Mirzakhani Bordered Surface Boundary Budget (`2 * π ≤ L₀`):**
    On a hyperbolic surface with geodesic boundary length `L₀ ≥ 2 * π`, if Mirzakhani's
    identity decomposes `L₀ = ∑ γ ∈ S, gapTerm γ + tail`, then `2 * π - tail ≤ ∑ γ ∈ S, gapTerm γ`. -/
theorem mirzakhani_bordered_boundary_budget {ι : Type*} (S : Finset ι)
    (gapTerm : ι → ℝ) (piVal L0 tail : ℝ)
    (h_iso_bnd : 2 * piVal ≤ L0)
    (h_mirzakhani : L0 = ∑ γ ∈ S, gapTerm γ + tail) :
    2 * piVal - tail ≤ ∑ γ ∈ S, gapTerm γ := by
  linarith

/-- **Markoff Cubic Diophantine Identity:**
    For any Markoff triple `(a, b, c)` satisfying `a² + b² + c² = 3 * a * b * c`,
    the Vieta-mutated triple `(a, b, 3 * a * b - c)` also satisfies the Markoff equation. -/
theorem markoff_vieta_mutation (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) :
    a ^ 2 + b ^ 2 + (3 * a * b - c) ^ 2 = 3 * a * b * (3 * a * b - c) := by
  linarith [show (3 * a * b - c) ^ 2 = 9 * a ^ 2 * b ^ 2 - 6 * a * b * c + c ^ 2 by ring,
            show 3 * a * b * (3 * a * b - c) = 9 * a ^ 2 * b ^ 2 - 3 * a * b * c by ring]

end GromovFillingArea.McShaneIdentity
