/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Basic
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Covering by a boundary curve of degree one

`DiskCovering.disk_covered_of_no_retraction` needs the boundary curve, seen from the target
point, to be a homeomorphism onto a circle. That fails for self-intersecting curves, such as the
tilted projections of `γ₃` along the first orbit `(-5, 3, 3)`.

This module only asks that the boundary direction never points **opposite** to a reference
homeomorphism `e : Circle2Pi ≃ₜ S¹`:

* `mem_range_of_slit`: if `f : M → ℂ` is continuous and
  `(f (ι θ) - w) · conj (e θ) ∈ slitPlane` for every `θ`, then `w ∈ range f`.

**Proof.** If `w` is missed, `x ↦ (f x - w)/‖f x - w‖` maps `M` to `S¹`. On the boundary it is
`e θ · exp (i u θ)` with `u θ = arg ((f (ι θ) - w) · conj (e θ))`, continuous because the
argument stays in the slit plane. Tietze extends `u` to `U : M → ℝ`; then
`e⁻¹ ((f x - w)/‖f x - w‖ · exp (-i U x))` is a retraction onto the boundary, which
`no_boundary_retraction` forbids.
-/

open Metric Set Complex

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

namespace WindingCovering

theorem norm_coe_sphere (z : sphere (0 : ℂ) 1) : ‖(z : ℂ)‖ = 1 := by
  simp

/-- **Degree-one covering.** If the boundary direction `f (ι θ) - w` never points opposite to
`e θ`, then `w` is in the range of `f`. -/
theorem mem_range_of_slit (F : IsometricFilling M) (f : M → ℂ) (hf : Continuous f) (w : ℂ)
    (e : Circle2Pi ≃ₜ sphere (0 : ℂ) 1)
    (hslit : ∀ θ, (f (F.ι θ) - w) * (starRingEnd ℂ) (e θ : ℂ) ∈ slitPlane) :
    w ∈ range f := by
  by_contra hw
  have hz : ∀ x, f x - w ≠ 0 := fun x h => hw ⟨x, sub_eq_zero.1 h⟩
  set u : Circle2Pi → ℝ := fun θ => arg ((f (F.ι θ) - w) * (starRingEnd ℂ) (e θ : ℂ))
  have hu : Continuous u := by
    have hc : Continuous fun θ => (f (F.ι θ) - w) * (starRingEnd ℂ) (e θ : ℂ) :=
      ((hf.comp F.isometry_ι.continuous).sub continuous_const).mul
        (continuous_conj.comp (continuous_subtype_val.comp e.continuous))
    exact continuous_iff_continuousAt.2 fun θ =>
      (continuousAt_arg (hslit θ)).comp (f := fun θ => (f (F.ι θ) - w) *
        (starRingEnd ℂ) (e θ : ℂ)) hc.continuousAt
  obtain ⟨U, hU⟩ := ContinuousMap.exists_extension F.isometry_ι.isClosedEmbedding ⟨u, hu⟩
  have hUb : ∀ θ, U (F.ι θ) = u θ := fun θ =>
    congrArg (fun g : C(Circle2Pi, ℝ) => g θ) hU
  let v : M → ℂ := fun x =>
    (f x - w) / (‖f x - w‖ : ℂ) * exp (((-U x : ℝ) : ℂ) * I)
  have hv1 : ∀ x, v x ∈ sphere (0 : ℂ) 1 := by
    intro x
    rw [mem_sphere_zero_iff_norm]
    simp [v, hz x, Complex.norm_exp]
  have hvc : Continuous v := by
    have h1 : Continuous fun x => f x - w := hf.sub continuous_const
    refine (h1.div (continuous_ofReal.comp (continuous_norm.comp h1)) fun x => ?_).mul ?_
    · simpa using hz x
    · exact continuous_exp.comp ((continuous_ofReal.comp U.continuous.neg).mul
        continuous_const)
  refine F.no_boundary_retraction ⟨fun x => e.symm ⟨v x, hv1 x⟩,
    e.symm.continuous.comp (hvc.subtype_mk _), fun θ => ?_⟩
  rw [e.symm_apply_eq]
  apply Subtype.ext
  change v (F.ι θ) = (e θ : ℂ)
  set a := (f (F.ι θ) - w) * (starRingEnd ℂ) (e θ : ℂ) with ha
  have he1 := norm_coe_sphere (e θ)
  have hza : f (F.ι θ) - w = a * (e θ : ℂ) := by
    rw [ha, mul_assoc, conj_mul', he1]
    simp
  have hna : ‖a‖ = ‖f (F.ι θ) - w‖ := by
    rw [ha, norm_mul, norm_conj, he1, mul_one]
  have ha0 : (‖a‖ : ℂ) ≠ 0 := by
    have : a ≠ 0 := fun h => zero_notMem_slitPlane (h ▸ hslit θ)
    exact_mod_cast norm_ne_zero_iff.2 this
  have harg := norm_mul_exp_arg_mul_I a
  have hexp : exp (((-arg a : ℝ) : ℂ) * I) * exp (arg a * I) = 1 := by
    rw [← exp_add]
    push_cast
    ring_nf
    exact exp_zero
  simp only [v, hUb, u]
  rw [← ha, ← hna, hza]
  calc a * (e θ : ℂ) / (‖a‖ : ℂ) * exp (((-arg a : ℝ) : ℂ) * I)
      = (‖a‖ * exp (arg a * I)) * (e θ : ℂ) / (‖a‖ : ℂ) * exp (((-arg a : ℝ) : ℂ) * I) := by
        rw [harg]
    _ = (e θ : ℂ) * (exp (((-arg a : ℝ) : ℂ) * I) * exp (arg a * I)) := by
        field_simp
    _ = (e θ : ℂ) := by rw [hexp, mul_one]

end WindingCovering
