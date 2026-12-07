/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ZetaBound
public import GromovFillingArea.StokesCalibration

/-!
# Oriented PL fillings and the discrete Stokes identity

An `OrientedPLFilling M` is an `IsometricFilling M` with a finite family of oriented
triangles whose directed edges cancel in pairs except along the boundary polygon
(coherence, stated against antisymmetric edge functions). For vertex coordinates
`xi xj : M → ℝ` the signed area of a straight triangle is the sum of its three edge fluxes
`(xi p + xi q) / 2 * (xj q - xj p)`, and coherence gives the discrete Stokes identity
`∑_f sign f * area_f(xi, xj) = ∑_k flux(ι θ_k, ι θ_{k+1})`.

The comass inequality for the odd circulant weights `w_s = 4 / (π s)` is NOT proved here:
it enters `area_ge_boundaryFlux` as an explicit hypothesis.
-/

open MeasureTheory

@[expose] public section

noncomputable section

/-- Flux `∫ xi dxj` of a straight edge `p → q`. -/
def edgeFlux {M : Type*} (xi xj : M → ℝ) (p q : M) : ℝ :=
  (xi p + xi q) / 2 * (xj q - xj p)

theorem edgeFlux_antisymm {M : Type*} (xi xj : M → ℝ) (p q : M) :
    edgeFlux xi xj q p = -edgeFlux xi xj p q := by
  unfold edgeFlux; ring

/-- Signed area `∫ dxi ∧ dxj` of the straight triangle `a b c`. -/
def triArea {M : Type*} (xi xj : M → ℝ) (a b c : M) : ℝ :=
  ((xi b - xi a) * (xj c - xj a) - (xi c - xi a) * (xj b - xj a)) / 2

/-- Triangle area is the sum of its three edge fluxes (shoelace / Green). -/
theorem triArea_eq_edgeFlux {M : Type*} (xi xj : M → ℝ) (a b c : M) :
    triArea xi xj a b c =
      edgeFlux xi xj a b + edgeFlux xi xj b c + edgeFlux xi xj c a := by
  unfold triArea edgeFlux; ring

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- A finite oriented PL filling. `coherent` says interior edges cancel: every antisymmetric
edge function sums over oriented faces to its sum along the boundary polygon. -/
structure OrientedPLFilling (M : Type*) [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] extends IsometricFilling M where
  Face : Type
  [fintypeFace : Fintype Face]
  vert : Face → Fin 3 → M
  sign : Face → ℝ
  sign_sq : ∀ f, sign f ^ 2 = 1
  N : ℕ
  [neZeroN : NeZero N]
  bdry : ZMod N → Circle2Pi
  coherent : ∀ g : M → M → ℝ, (∀ p q, g q p = -g p q) →
    ∑ f, sign f * (g (vert f 0) (vert f 1) + g (vert f 1) (vert f 2) +
      g (vert f 2) (vert f 0)) = ∑ k : ZMod N, g (ι (bdry k)) (ι (bdry (k + 1)))

attribute [instance] OrientedPLFilling.fintypeFace OrientedPLFilling.neZeroN

namespace OrientedPLFilling

variable (F : OrientedPLFilling M)

/-- Signed area of face `f` for the coordinate pair `(xi, xj)`. -/
def faceArea (xi xj : M → ℝ) (f : F.Face) : ℝ :=
  triArea xi xj (F.vert f 0) (F.vert f 1) (F.vert f 2)

/-- Boundary polygon flux. -/
def boundaryFlux (xi xj : M → ℝ) : ℝ :=
  ∑ k : ZMod F.N, edgeFlux xi xj (F.ι (F.bdry k)) (F.ι (F.bdry (k + 1)))

/-- **Discrete Stokes identity.** -/
theorem discrete_stokes (xi xj : M → ℝ) :
    ∑ f, F.sign f * F.faceArea xi xj f = F.boundaryFlux xi xj := by
  have h := F.coherent (edgeFlux xi xj) (edgeFlux_antisymm xi xj)
  rw [boundaryFlux, ← h]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [faceArea, triArea_eq_edgeFlux]

/-- Discrete Stokes for a weighted family of coordinates `x : Fin n → M → ℝ`. -/
theorem discrete_stokes_weighted {n : ℕ} (x : Fin n → M → ℝ) (w : Fin n → Fin n → ℝ) :
    ∑ f, F.sign f * ∑ i, ∑ j, w i j * F.faceArea (x i) (x j) f =
      ∑ i, ∑ j, w i j * F.boundaryFlux (x i) (x j) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← F.discrete_stokes (x i) (x j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

/-- **Calibration area bound (conditional on comass).** If each oriented face's weighted
flux is at most its area `A f`, the boundary flux is a lower bound for `∑ A f`. -/
theorem area_ge_boundaryFlux {n : ℕ} (x : Fin n → M → ℝ) (w : Fin n → Fin n → ℝ)
    (A : F.Face → ℝ)
    (hcomass : ∀ f, F.sign f * ∑ i, ∑ j, w i j * F.faceArea (x i) (x j) f ≤ A f) :
    ∑ i, ∑ j, w i j * F.boundaryFlux (x i) (x j) ≤ ∑ f, A f := by
  rw [← F.discrete_stokes_weighted x w]
  exact Finset.sum_le_sum fun f _ => hcomass f

/-- Odd-separation circulant weights `w_s = 4 / (π s)` for odd `s`, else `0`. -/
def circulantWeight (s : ℕ) : ℝ :=
  if Odd s then 4 / (Real.pi * s) else 0

end OrientedPLFilling

end

end
