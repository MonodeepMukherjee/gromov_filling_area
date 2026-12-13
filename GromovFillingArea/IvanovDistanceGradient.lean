/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Ivanov route, milestone M4a: gradients of distance functions (Lemma 2.6, Cor. 2.7)

Ivanov (arXiv:0910.2257), Riemannian case, at a point `x` with tangent space `E` carrying the
inner product `g_x`. If `f` is 1-Lipschitz (`‖d_x f‖ ≤ 1`), differentiable at `x`, and grows at
unit speed along a curve leaving `x` with unit velocity `v` (`f(γ t) = f x + t`), then
`d_x f = ⟪v, ·⟫`; in particular the direction `v` is uniquely determined by `d_x f`. For
`f = d(p, ·)` and `γ` a shortest path from `x` back towards `p` one has `f(γ t) = f x - t`, and
`d_x f = -⟪v, ·⟫` (`fderiv_eq_neg_innerSL_of_dec`). This is Ivanov's `d_x f = L(←xp)` with
`L` the Legendre map, which for a Riemannian metric is `v ↦ g_x(v, ·)`.

* `eq_innerSL_of_norm_le_one`: equality case of Cauchy–Schwarz for functionals.
* `fderiv_apply_eq_one`: the chain rule along the curve gives `d_x f v = 1`.
* `fderiv_eq_innerSL_of_inc`, `fderiv_eq_neg_innerSL_of_dec`: Lemma 2.6 (1), (2).
* `direction_unique`: two such unit directions coincide (uniqueness of `→xy` in Lemma 2.6).

Lemma 2.3 (directions to boundary points follow the boundary order) is topological and is
not done here.
-/

@[expose] public section

namespace IvanovGradient

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Equality in Cauchy–Schwarz.** A functional of norm `≤ 1` that takes the value `1` on a
unit vector `v` is `⟪v, ·⟫`. -/
theorem eq_innerSL_of_norm_le_one (L : StrongDual ℝ E) (hL : ‖L‖ ≤ 1) {v : E}
    (hv : ‖v‖ = 1) (h : L v = 1) : L = innerSL ℝ v := by
  set w := (InnerProductSpace.toDual ℝ E).symm L with hw
  have hwL : InnerProductSpace.toDual ℝ E w = L := by simp [hw]
  have hnw : ‖w‖ ≤ 1 := by
    rw [hw, LinearIsometryEquiv.norm_map]; exact hL
  have hwv : inner ℝ w v = 1 := by
    rw [hw, InnerProductSpace.toDual_symm_apply]; exact h
  have hsq : ‖w - v‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hwv, hv]
    nlinarith [norm_nonneg w]
  have hwv' : w = v := by
    have : ‖w - v‖ = 0 := by nlinarith [norm_nonneg (w - v)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  rw [← hwL, hwv']
  ext u
  simp [InnerProductSpace.toDual_apply_apply]

omit [CompleteSpace E] in
/-- Along a curve `γ` with `γ 0 = x`, right derivative `v` at `0`, and `f (γ t) = f x + s t`
for small `t ≥ 0`, the chain rule gives `d_x f v = s`. -/
theorem fderiv_apply_eq_of_curve {f : E → ℝ} {x v : E} {γ : ℝ → E} {s : ℝ}
    (hf : DifferentiableAt ℝ f x) (hγ0 : γ 0 = x) (hγ : HasDerivWithinAt γ v (Ici 0) 0)
    (hlin : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), f (γ t) = f x + s * t) : fderiv ℝ f x v = s := by
  have h1 : HasDerivWithinAt (f ∘ γ) (fderiv ℝ f x v) (Ici 0) 0 := by
    rw [← hγ0] at hf
    have := hf.hasFDerivAt.comp_hasDerivWithinAt (x := (0 : ℝ)) hγ
    rwa [hγ0] at this
  have h2 : HasDerivWithinAt (fun t => f x + s * t) s (Ici 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => s * t) s 0 := by
      simpa using HasDerivAt.const_mul s (hasDerivAt_id (0 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ => f x + s * t) s 0 := by
      simpa [add_comm] using (hasDerivAt_add_const_iff (f x)).2 h1
    exact HasDerivAt.hasDerivWithinAt h2
  have h3 : HasDerivWithinAt (f ∘ γ) s (Ici 0) 0 :=
    h2.congr_of_eventuallyEq (hlin.mono fun t ht => by simpa using ht)
      (by simp [hγ0])
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h1 h3

/-- **Ivanov Lemma 2.6 (1).** `‖d_x f‖ ≤ 1` and unit-speed growth along a unit direction `v`
force `d_x f = ⟪v, ·⟫`. -/
theorem fderiv_eq_innerSL_of_inc {f : E → ℝ} {x v : E} {γ : ℝ → E}
    (hf : DifferentiableAt ℝ f x) (hnorm : ‖fderiv ℝ f x‖ ≤ 1) (hv : ‖v‖ = 1)
    (hγ0 : γ 0 = x) (hγ : HasDerivWithinAt γ v (Ici 0) 0)
    (hlin : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), f (γ t) = f x + t) :
    fderiv ℝ f x = innerSL ℝ v :=
  eq_innerSL_of_norm_le_one _ hnorm hv
    (fderiv_apply_eq_of_curve hf hγ0 hγ (hlin.mono fun t ht => by simpa using ht))

/-- **Ivanov Lemma 2.6 (2) / Cor. 2.7.** If `f` decreases at unit speed along `v` (as
`d(p, ·)` does along a shortest path towards `p`), then `d_x f = -⟪v, ·⟫`. -/
theorem fderiv_eq_neg_innerSL_of_dec {f : E → ℝ} {x v : E} {γ : ℝ → E}
    (hf : DifferentiableAt ℝ f x) (hnorm : ‖fderiv ℝ f x‖ ≤ 1) (hv : ‖v‖ = 1)
    (hγ0 : γ 0 = x) (hγ : HasDerivWithinAt γ v (Ici 0) 0)
    (hlin : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), f (γ t) = f x - t) :
    fderiv ℝ f x = -innerSL ℝ v := by
  have hneg : DifferentiableAt ℝ (fun y => -f y) x := hf.neg
  have hfd : fderiv ℝ (fun y => -f y) x = -fderiv ℝ f x := fderiv_neg
  have := fderiv_eq_innerSL_of_inc hneg (by rw [hfd, norm_neg]; exact hnorm) hv hγ0 hγ
    (hlin.mono fun t ht => by simp only [ht]; ring)
  rw [hfd] at this
  rw [← this, neg_neg]

/-- **Uniqueness of the direction.** Two unit directions realizing unit-speed growth of the
same `f` at `x` coincide. -/
theorem direction_unique {f : E → ℝ} {x v w : E} {γ η : ℝ → E}
    (hf : DifferentiableAt ℝ f x) (hnorm : ‖fderiv ℝ f x‖ ≤ 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hγ0 : γ 0 = x) (hγ : HasDerivWithinAt γ v (Ici 0) 0)
    (hη0 : η 0 = x) (hη : HasDerivWithinAt η w (Ici 0) 0)
    (hγl : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), f (γ t) = f x + t)
    (hηl : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), f (η t) = f x + t) : v = w := by
  have e1 := fderiv_eq_innerSL_of_inc hf hnorm hv hγ0 hγ hγl
  have e2 := fderiv_eq_innerSL_of_inc hf hnorm hw hη0 hη hηl
  have h : innerSL ℝ v = innerSL ℝ w := e1.symm.trans e2
  have : inner ℝ v v = inner ℝ w v := by
    simpa using congrArg (fun L : StrongDual ℝ E => L v) h
  have hsq : ‖v - w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_comm] at *
    rw [real_inner_self_eq_norm_sq] at this
    rw [hv, hw, ← this, hv]; ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq))

omit [CompleteSpace E] in
/-- `‖d_x f‖ ≤ 1` for a function that is 1-Lipschitz on a neighbourhood of `x`. -/
theorem norm_fderiv_le_one {f : E → ℝ} {x : E} {s : Set E} (hs : s ∈ 𝓝 x)
    (hlip : LipschitzOnWith 1 f s) : ‖fderiv ℝ f x‖ ≤ 1 := by
  simpa using norm_fderiv_le_of_lipschitzOn ℝ hs hlip

end IvanovGradient

end
