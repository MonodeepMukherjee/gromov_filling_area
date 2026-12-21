/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovDistanceGradient
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Gradients of distance functions in a frame (towards the `cyclic` field of `CyclicFamily`)

At a point `z` of a disk chart, a Riemannian metric is `g_z(u, u) = ‖A u‖²` for an invertible
frame `A`. Milestone M4a (`IvanovGradient`) is stated for the Euclidean norm. Reading `f` in
the frame (`f ∘ A⁻¹`) transfers it:

* `fderiv_eq_frame`: if `‖d_z f ∘ A⁻¹‖ ≤ 1` (dual `g`-norm at most one), and `f` decreases at
  unit speed along a curve leaving `z` with `g`-unit velocity `v` (as `d(p, ·)` does along a
  shortest path towards `p`), then `d_z f u = -⟪A v, A u⟫`.

The covector is thus `⟪w, A ·⟫` with `w = -A v` a Euclidean unit vector: the frame-covector
shape `IvanovPolarDisk.IsFrameCovector` asks for.
-/

open Set Filter Topology

@[expose] public section

namespace IvanovFrameGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Frame gradient.** -/
theorem fderiv_eq_frame (A : E ≃L[ℝ] E) {f : E → ℝ} {z v : E} {γ : ℝ → E}
    (hf : DifferentiableAt ℝ f z)
    (hnorm : ‖(fderiv ℝ f z).comp (A.symm : E →L[ℝ] E)‖ ≤ 1) (hv : ‖A v‖ = 1)
    (hγ0 : γ 0 = z) (hγ : HasDerivWithinAt γ v (Ici 0) 0)
    (hlin : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), f (γ t) = f z - t) (u : E) :
    fderiv ℝ f z u = -inner ℝ (A v) (A u) := by
  set h : E → ℝ := f ∘ A.symm
  have hAz : A.symm (A z) = z := A.symm_apply_apply z
  have hf' : HasFDerivAt f (fderiv ℝ f z) (A.symm (A z)) := by rw [hAz]; exact hf.hasFDerivAt
  have hh : HasFDerivAt h ((fderiv ℝ f z).comp (A.symm : E →L[ℝ] E)) (A z) :=
    hf'.comp (A z) A.symm.hasFDerivAt
  have hd : DifferentiableAt ℝ h (A z) := hh.differentiableAt
  have hfd := hh.fderiv
  have key := IvanovGradient.fderiv_eq_neg_innerSL_of_dec (f := h) (x := A z) (v := A v)
    (γ := fun t => A (γ t)) hd (by rw [hfd]; exact hnorm) hv (by simp [hγ0])
    ((A : E →L[ℝ] E).hasFDerivAt.comp_hasDerivWithinAt 0 hγ)
    (hlin.mono fun t ht => by simp [h, ht, hAz])
  have : fderiv ℝ f z u = fderiv ℝ h (A z) (A u) := by
    rw [hfd]; simp
  rw [this, key]
  simp

end IvanovFrameGradient
