/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ThreeAnchorRectangle

/-!
# Rectifiable Isometric Fillings

An `IsometricFilling` is an arbitrary compact metric space, and for arbitrary sets coordinate
projections cannot beat `π²/2` (REPORT §4.2). This module adds the 2-rectifiable structure that
the `16π²/27` route needs, in the form of an **area-formula hypothesis** for `1`-Lipschitz maps
`f : M → (Fin 3 → ℝ)` into the sup-norm space `ℓ^∞_3`.

## The density `4 / λ(B_P)`

Let `P ⊂ ℝ³` be a 2-plane through `0` with normal `n`, and let `B_P = P ∩ [-1,1]³` be the unit
ball of the sup norm restricted to `P`. By the isodiametric inequality in the normed plane
`(P, ‖·‖_∞)` (Busemann: `E - E ⊆ diam E · B_P` plus Brunn–Minkowski), every `E ⊆ P` satisfies
`λ_P(E) ≤ λ_P(B_P) · (diam E)² / 4`, where `λ_P` is Euclidean area on `P`. Hence Mathlib's
unnormalized `μH[2]` satisfies `μH[2] ≥ (4 / λ_P(B_P)) · λ_P` on `P`. For the coordinate plane
the density is `4 / 4 = 1`, matching `hausdorffMeasure_pi_real`.

`cubeSectionArea n` is `λ_P(B_P)`, computed by projecting `B_P` orthogonally onto the coordinate
plane on which `|n_k|` is largest: the projection is `centralStrip (n_i/n_k) (n_j/n_k)`, and
for a unit normal the projection shrinks area by the factor `|n_k|`
(`mem_centralStrip_iff_exists_section` identifies the projection).

## The hypothesis

`RectifiableIsometricFilling.area_formula` asks that every `1`-Lipschitz `f : M → ℓ^∞_3` have a
surface measure `ν` and a unit normal field `n` on `S = range f` such that

* (density) `∫⁻_S 4 / λ(B_{n(x)}) dν ≤ μH[2](S)`, the lower half of Kirchheim's area formula
  for `μH[2]` on rectifiable sets, with the density above;
* (projection) `λ(π_{k+1,k+2} S) ≤ ∫⁻_S |n_k| dν` for each `k : Fin 3`, the Euclidean area
  formula for the coordinate-plane projection, whose Jacobian on the tangent plane is `|n_k|`.

For a compact Riemannian surface both hold with `ν` the Euclidean area measure of the
rectifiable set `S` and `n` its approximate unit normal. **This module assumes them; it does not
prove them.** Steps (c)–(d) of `plans/sixteen_pi_sq_27.md` are what would discharge the field.

This is the structure for step (b) of the rectifiable `16π²/27` route.
-/

open MeasureTheory Set

@[expose] public section

noncomputable section

namespace RectifiableFilling

/-- The square `[-1,1]²` cut by the strip `|a u + b v| ≤ 1`. For `|a|, |b| ≤ 1` this is the
orthogonal projection of a central section of the cube `[-1,1]³` onto a coordinate plane. -/
def centralStrip (a b : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (-1 : ℝ) 1 ∧ z.2 ∈ Icc (-1 : ℝ) 1 ∧ |a * z.1 + b * z.2| ≤ 1}

/-- Area of the cube section with normal `(r, p, q)` (in the order dominant, then the other two),
via its projection onto the coordinate plane orthogonal to the `r` axis. -/
def projSectionArea (p q r : ℝ) : ℝ :=
  (volume (centralStrip (p / r) (q / r))).toReal / |r|

/-- `λ(B_P)`: the Euclidean area of the central section `P ∩ [-1,1]³` of the plane `P` with unit
normal `n`, projected onto the coordinate plane on which `|n_k|` is largest. -/
def cubeSectionArea (n : Fin 3 → ℝ) : ℝ :=
  if |n 1| ≤ |n 0| ∧ |n 2| ≤ |n 0| then projSectionArea (n 1) (n 2) (n 0)
  else if |n 2| ≤ |n 1| then projSectionArea (n 0) (n 2) (n 1)
  else projSectionArea (n 0) (n 1) (n 2)

/-- The planar sup-norm Hausdorff density `4 / λ(B_P)` of the plane with normal `n`. -/
def supDensity (n : Fin 3 → ℝ) : ℝ := 4 / cubeSectionArea n

/-- The projection onto `(x₁, x₂)` of the cube section `{x ∈ [-1,1]³ : n₀x₀ + n₁x₁ + n₂x₂ = 0}`
is `centralStrip (n₁/n₀) (n₂/n₀)`. This identifies `projSectionArea` geometrically. -/
theorem mem_centralStrip_iff_exists_section {n : Fin 3 → ℝ} (h0 : n 0 ≠ 0) (z : ℝ × ℝ) :
    z ∈ centralStrip (n 1 / n 0) (n 2 / n 0) ↔
      ∃ x : Fin 3 → ℝ, (∀ i, x i ∈ Icc (-1 : ℝ) 1) ∧
        n 0 * x 0 + n 1 * x 1 + n 2 * x 2 = 0 ∧ (x 1, x 2) = z := by
  obtain ⟨u, v⟩ := z
  have key : n 1 / n 0 * u + n 2 / n 0 * v = (n 1 * u + n 2 * v) / n 0 := by
    field_simp
  constructor
  · rintro ⟨hu, hv, hs⟩
    refine ⟨![-(n 1 * u + n 2 * v) / n 0, u, v], ?_, ?_, rfl⟩
    · intro i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, mem_Icc, ← abs_le]
        rw [neg_div, abs_neg, ← key]
        exact hs
      · exact hu
      · exact hv
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      field_simp
      ring
  · rintro ⟨x, hx, hsum, hxz⟩
    simp only [Prod.mk.injEq] at hxz
    obtain ⟨rfl, rfl⟩ := hxz
    refine ⟨hx 1, hx 2, ?_⟩
    rw [key, show n 1 * x 1 + n 2 * x 2 = -(n 0 * x 0) by linarith, neg_div,
      mul_div_cancel_left₀ _ h0, abs_neg]
    exact abs_le.2 (hx 0)

end RectifiableFilling

open RectifiableFilling in
/-- A **rectifiable isometric filling**: an isometric filling whose `1`-Lipschitz images in
`ℓ^∞_3` satisfy the area formula with the planar sup-norm density `4 / λ(B_P)` (see the module
docstring). The field is an assumption, true for compact Riemannian surfaces. -/
structure RectifiableIsometricFilling (M : Type*) [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] extends IsometricFilling M where
  area_formula : ∀ f : M → (Fin 3 → ℝ), LipschitzWith 1 f →
    ∃ (ν : Measure (Fin 3 → ℝ)) (n : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      (∀ y ∈ range f, n y 0 ^ 2 + n y 1 ^ 2 + n y 2 ^ 2 = 1) ∧
      (∫⁻ y in range f, ENNReal.ofReal (supDensity (n y)) ∂ν ≤
        Measure.hausdorffMeasure 2 (range f)) ∧
      ∀ k : Fin 3, volume (ThreeAnchor.pairProj (k + 1) (k + 2) '' range f) ≤
        ∫⁻ y in range f, ENNReal.ofReal |n y k| ∂ν

end

end
