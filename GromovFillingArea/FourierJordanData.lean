/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierJordanBridge
public import GromovFillingArea.FourierCurveWinding

/-!
# The Chen–Li–Zhong bound from two named hypotheses

`FourierJordanInput` (in `FourierJordanBound`) bundled all analytic and topological input into
one anonymous statement. Here the same theorem is derived from `FourierJordanData`, whose
fields are exactly the two facts not yet formalized, plus `0 ≤ Area`:

* `jacobian` (paper Prop. 2.4 integrated over `M`): for every orthogonal `U` the integrals
  `I n U j = ∫_M J₂ G_j` of the Jacobians of the mixed Fourier maps sum to at most `Area`.
* `coverage` (paper Lemma 3.4): `∫_M J₂ G_j ≥ Ω_j` when the boundary trace of `G_j` is that
  Jordan curve (mod-2 relative fundamental class + area formula). Here `Ω_j = ∫_ℂ |wind|` is
  the winding-number integral `curveArea` of the curve.

The former hypothesis `shoelace_le` (Lemma 3.3, last step) is now the theorem
`signedArea_le_curveArea` (Green's formula via the Cauchy transform of a disk).

Everything else, namely the boundary coefficients `ρ_n`, the orthogonal matrices `U_N` with row
domination (Lemmas 3.1–3.2), embeddedness and shoelace area of each row, the orthogonal mixing
identity, the partial sums and the limit `14 ζ(3) / π`, is proved in this library.
-/

@[expose] public section

noncomputable section

namespace FourierJordan

/-- The two facts that remain to be formalized for the `14 ζ(3) / π` bound. -/
structure FourierJordanData (Area : ℝ) where
  /-- Jacobian integrals `I n U j = ∫_M J₂ G_j` of the mixed Fourier maps. -/
  I : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → Fin (n + 1) → ℝ
  /-- The surface has nonnegative area. -/
  area_nonneg : 0 ≤ Area
  /-- Prop. 2.4: `∑ⱼ J₂ G_j ≤ 1` pointwise, so the integrals sum to at most the area. -/
  jacobian : ∀ (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
    U ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ → ∑ j, I n U j ≤ Area
  /-- Lemma 3.4: the mixed map covers the enclosed region, so its Jacobian integral dominates
  the winding-number area `curveArea`. -/
  coverage : ∀ (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
    U ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ → ∀ j : Fin (n + 1),
      0 < gap (mixCoeff (U j)) oddFreq (n + 1) →
        curveArea (mixCoeff (U j)) oddFreq (n + 1) ≤ I n U j

/-- The two named facts imply the anonymous input package. -/
theorem FourierJordanData.toInput {Area : ℝ} (D : FourierJordanData Area) :
    FourierJordanInput Area := by
  refine ⟨fun N => ?_⟩
  cases N with
  | zero =>
    exact ⟨1, fun _ => 0, one_mem _, by simpa using D.area_nonneg, fun j => j.elim0⟩
  | succ n =>
    obtain ⟨U, hU, hrows⟩ := exists_dominated_rows n
    refine ⟨U, D.I n U, hU, D.jacobian n U hU, fun j => ?_⟩
    obtain ⟨hgap, harea⟩ := hrows j
    have h1 := signedArea_le_curveArea (mixCoeff (U j)) oddFreq (n + 1)
    have h2 := D.coverage n U hU j hgap
    rw [← harea]
    exact h1.trans h2

/-- **Chen–Li–Zhong, Theorem 1.1, from the two named facts.** -/
theorem area_ge_fourier_constant_of_data {Area : ℝ} (D : FourierJordanData Area) :
    14 * (riemannZeta 3).re / Real.pi ≤ Area :=
  area_ge_fourier_constant D.toInput

end FourierJordan

end

end
