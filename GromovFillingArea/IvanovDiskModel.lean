/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovCyclicAE
public import GromovFillingArea.IvanovSplice

/-!
# Riemannian disks as metric spaces (the model for the unconditional Ivanov bound)

`RiemannianDisk M` says that the metric space `M` is a closed disk with a continuous Riemannian
metric `g_z = ‖A z ·‖²` in the interior and boundary circle isometric to the circle of length
`2π`. It mentions no cyclic family, gradient or fan: these have to be proved.
-/

open Set Filter Topology Complex Real MeasureTheory Metric IvanovFrameOrder

@[expose] public section

noncomputable section

namespace IvanovDisk

/-- A disk with a continuous Riemannian metric, isometrically filling the circle. -/
structure RiemannianDisk (M : Type*) [MetricSpace M] where
  /-- The global chart, used on the closed unit disk. -/
  Φ : ℂ → M
  /-- A positive frame of the metric tensor, `g_z(u, u) = ‖A z u‖²`. -/
  A : ℂ → (ℂ →L[ℝ] ℂ)
  K : NNReal
  lip : LipschitzOnWith K Φ (closedBall 0 1)
  inj : InjOn Φ (closedBall 0 1)
  surj : SurjOn Φ (closedBall 0 1) univ
  posA : ∀ z ∈ ball (0 : ℂ) 1, IsPositive (A z)
  contA : ContinuousOn A (ball 0 1)
  /-- The distance is infinitesimally the norm `‖A z ·‖`. -/
  infinitesimal : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
    |dist (Φ w₁) (Φ w₂) - ‖A z (w₁ - w₂)‖| ≤ ε * ‖w₁ - w₂‖
  /-- Any two points are joined by a shortest path. -/
  geodesic : ∀ x y : M, ∃ γ : ℝ → M,
    IvanovSplice.IsUnitShortest γ (dist x y) ∧ γ 0 = x ∧ γ (dist x y) = y
  /-- The boundary circle is isometrically embedded. -/
  boundary : ∀ θ φ : ℝ, dist (Φ (exp (θ * I))) (Φ (exp (φ * I))) =
    IvanovPeriodic.cdist (θ - φ)

variable {M : Type*} [MetricSpace M] (D : RiemannianDisk M)

namespace RiemannianDisk

/-- The boundary point `e^{iθ}` in `M`. -/
def bpt (θ : ℝ) : M := D.Φ (exp (θ * I))

/-- Chart coordinate of a point of `M`, in the closed unit disk. -/
def coord : M → ℂ := Function.invFunOn D.Φ (closedBall 0 1)

/-- Radial retraction of the plane onto the closed unit disk. -/
def retr (z : ℂ) : ℂ := ((max 1 ‖z‖)⁻¹ : ℝ) • z

/-- `d(p, ·)` in the chart, extended to the plane by the radial retraction. -/
def distTo (p : M) (z : ℂ) : ℝ := dist (D.Φ (retr z)) p

/-- The distance functions to `n` equally spaced boundary points. -/
def fam (n i : ℕ) : ℂ → ℝ := D.distTo (D.bpt (i * (2 * π / n)))

/-- `v` is the direction at `z` of every shortest path to `p`, and minus the gradient of
`d(p, ·)` at `z` for the metric `‖A z ·‖²`. -/
structure HasDir (z : ℂ) (p : M) (v : ℂ) : Prop where
  unit : ‖D.A z v‖ = 1
  grad : ∀ u, fderiv ℝ (D.distTo p) z u =
    -((D.A z v).re * (D.A z u).re + (D.A z v).im * (D.A z u).im)
  path : ∀ γ : ℝ → M, IvanovSplice.IsUnitShortest γ (dist (D.Φ z) p) → γ 0 = D.Φ z →
    γ (dist (D.Φ z) p) = p → HasDerivWithinAt (fun t => D.coord (γ t)) v (Ici 0) 0

end RiemannianDisk

end IvanovDisk
