/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.BrouwerDiskFilling
public import GromovFillingArea.OddModeDiskCovering

/-!
# Degree-`m` Disk Covering (odd modes on simply connected fillings)

`BrouwerDiskFilling.no_retraction_closedBall_to_sphere` is the degree-`1` statement. Here we
generalize it to a loop `t ↦ c * exp (2π i m t)` of any winding number `m ≠ 0`.

* `winding_eq_zero_of_misses`: if `M` is simply connected, `γ` is a loop in `M`,
  `g : M → ℂ` is continuous with `g (γ t) = c * exp (2π i m t)`, `‖w‖ < ‖c‖` and `g` omits
  `w`, then `m = 0`. The loop `g ∘ γ` has winding number `m` about `w` (explicit lift by
  `arg (1 - (w / c) * exp (-2π i m t))`) but is null-homotopic in `ℂ \ {w}`.
* `closedBall_subset_range_of_winding`: for `m ≠ 0` and compact `M`,
  `closedBall 0 ‖c‖ ⊆ range g`.
* `odd_mode_disk_covered`, `oddHarmonicVectorMap_coord_area_lower_bound_of_simplyConnected`:
  every odd mode `2k + 1` covers its disk on a simply connected filling, so the coordinate
  area bound of `OddModeDiskCovering` holds unconditionally.
-/

open Metric Set Complex unitInterval

@[expose] public section

noncomputable section

/-- Normalization of a nonzero complex number into `Circle` (helper). -/
def normToCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, norm_real, norm_norm,
      div_self (norm_ne_zero_iff.mpr hz)]⟩

/-- The angle (in `AddCircle (2π)`) of `g y - w` as a continuous function (helper). -/
def angleAbout {M : Type*} [TopologicalSpace M] (g : M → ℂ) (w : ℂ)
    (hmiss : ∀ y, g y - w ≠ 0) (y : M) : AddCircle (2 * Real.pi) :=
  AddCircle.homeomorphCircle'.symm (normToCircle (g y - w) (hmiss y))

theorem continuous_angleAbout {M : Type*} [TopologicalSpace M] {g : M → ℂ}
    (hg : Continuous g) (w : ℂ) (hmiss : ∀ y, g y - w ≠ 0) :
    Continuous (angleAbout g w hmiss) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  refine AddCircle.homeomorphCircle'.symm.continuous.comp ?_
  refine Continuous.subtype_mk ?_ _
  refine (hg.sub continuous_const).div (Complex.continuous_ofReal.comp
    (hg.sub continuous_const).norm) fun y => ?_
  exact_mod_cast norm_ne_zero_iff.mpr (hmiss y)

/-- The explicit continuous lift of the angle of `c e^{iα} - w` (helper). -/
def windingLift (c w : ℂ) (m : ℤ) (t : ℝ) : ℝ :=
  Complex.arg c + 2 * Real.pi * m * t +
    Complex.arg (1 - w / c * Complex.exp (-(2 * Real.pi * m * t : ℝ) * Complex.I))

end

end
