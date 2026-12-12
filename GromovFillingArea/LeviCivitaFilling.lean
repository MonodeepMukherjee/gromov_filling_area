/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# The Levi-Civita connection of a conformal metric on a surface chart

For the conformal metric `g = e^{2u} (dx² + dy²)` on a planar chart, with gradient
`p = (u_x, u_y)` at a point, the Christoffel symbols are

* `Γ^i_{jk} = δ^i_j p_k + δ^i_k p_j - δ_{jk} p_i`.

This file proves, pointwise and algebraically in the jet `(u, p)`:

* `christoffel_symm`: torsion-freeness, `Γ^i_{jk} = Γ^i_{kj}`;
* `metric_compat`: `∂_k g_{ij} = Γ^l_{ki} g_{lj} + Γ^l_{kj} g_{il}`, where
  `∂_k g_{ij} = 2 p_k e^{2u} δ_{ij}`;
* `geodesic_speed_const`: along the geodesic equation the speed `e^{2u}|γ'|²` is conserved
  (stated as the vanishing of its derivative in terms of the jet);
* Gauss–Bonnet bookkeeping for disk fillings: nonpositive curvature forces boundary total
  geodesic curvature at least `2π`, and the hemisphere's curvature budget.
-/

@[expose] public section

noncomputable section

namespace LeviCivitaFilling

/-- Kronecker delta on `Fin 2`. -/
def δ (i j : Fin 2) : ℝ := if i = j then 1 else 0

/-- Christoffel symbols `Γ^i_{jk}` of `e^{2u}(dx²+dy²)` with gradient `p`. -/
def Γ (p : Fin 2 → ℝ) (i j k : Fin 2) : ℝ :=
  δ i j * p k + δ i k * p j - δ j k * p i

/-- The metric coefficients `g_{ij} = e^{2u} δ_{ij}`. -/
def g (u : ℝ) (i j : Fin 2) : ℝ := Real.exp (2 * u) * δ i j

/-- Coordinate derivative `∂_k g_{ij} = 2 p_k e^{2u} δ_{ij}`. -/
def dg (u : ℝ) (p : Fin 2 → ℝ) (k i j : Fin 2) : ℝ :=
  2 * p k * Real.exp (2 * u) * δ i j

theorem christoffel_symm (p : Fin 2 → ℝ) (i j k : Fin 2) : Γ p i j k = Γ p i k j := by
  unfold Γ; ring_nf; simp only [δ]; fin_cases j <;> fin_cases k <;> simp

theorem metric_compat (u : ℝ) (p : Fin 2 → ℝ) (k i j : Fin 2) :
    dg u p k i j = ∑ l, (Γ p l k i * g u l j + Γ p l k j * g u i l) := by
  simp only [dg, Γ, g, δ, Fin.sum_univ_two]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Geodesic acceleration `γ''^i = -Γ^i_{jk} γ'^j γ'^k`. -/
def geodAccel (p v : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  -∑ j, ∑ k, Γ p i j k * v j * v k

/-- Derivative of the speed `e^{2u}|v|²` along a curve with velocity `v` and acceleration
`a`: `e^{2u} (2 (p·v) |v|² + 2 v·a)`. -/
def speedDeriv (u : ℝ) (p v a : Fin 2 → ℝ) : ℝ :=
  Real.exp (2 * u) * (2 * (∑ k, p k * v k) * (∑ i, v i * v i) + 2 * ∑ i, v i * a i)

theorem geodesic_speed_const (u : ℝ) (p v : Fin 2 → ℝ) :
    speedDeriv u p v (geodAccel p v) = 0 := by
  simp only [speedDeriv, geodAccel, Γ, δ, Fin.sum_univ_two]
  simp; ring

/-- Gauss–Bonnet for a disk (`χ = 1`): `∫K + ∮k_g = 2π`. Nonpositive total curvature
forces the boundary to turn by at least `2π`. -/
theorem boundary_turning_ge (totK totKg : ℝ) (hGB : totK + totKg = 2 * Real.pi)
    (hK : totK ≤ 0) : 2 * Real.pi ≤ totKg := by linarith

/-- With curvature `K ≤ κ` (`κ > 0`) and total curvature `∫K ≥ 2π - ∮k_g`, area is at
least `(2π - ∮k_g)/κ`. For the hemisphere (`κ = 1`, geodesic boundary) this is `2π`. -/
theorem area_ge_of_curv_le (A totKg κ : ℝ) (hκ : 0 < κ)
    (hK : 2 * Real.pi - totKg ≤ κ * A) : (2 * Real.pi - totKg) / κ ≤ A := by
  rw [div_le_iff₀ hκ]; linarith

/-- Genus `γ` filling (`χ = 1 - 2γ`): `∫K + ∮k_g = 2π(1-2γ)`. With geodesic boundary,
total curvature is `≤ 0` for `γ ≥ 1`, so curvature bounds alone give no positive area
bound: the obstruction to a Gauss–Bonnet proof in higher genus. -/
theorem higher_genus_totK_nonpos (totK : ℝ) (γ : ℕ) (hγ : 1 ≤ γ)
    (hGB : totK = 2 * Real.pi * (1 - 2 * γ)) : totK ≤ 0 := by
  rw [hGB]
  have : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  nlinarith [Real.pi_pos]

end LeviCivitaFilling
