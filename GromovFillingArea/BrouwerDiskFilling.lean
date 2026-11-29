/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.TopologicalDiskFilling
public import GromovFillingArea.SquareToDiskChart
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# No Retraction of the Closed Disk onto Its Boundary Circle

Mathlib does not contain Brouwer's fixed-point theorem in dimension `2`, but it does
contain the winding number of loops in `AddCircle p` (`AddCircle.windingNumber`, defined
through the fundamental group, so homotopy invariant). This file uses it to prove the
no-retraction theorem, which is the topological content of the `2`-dimensional Brouwer
theorem.

* `no_retraction_closedBall_to_sphere`: there is no continuous
  `r : closedBall (0 : ℂ) 1 → sphere (0 : ℂ) 1` that fixes `sphere (0 : ℂ) 1` pointwise.
  The boundary loop `t ↦ exp (2π i t)` is null-homotopic in the convex (hence simply
  connected) disk. Pushed through `r` and the angle homeomorphism
  `Circle ≃ₜ AddCircle (2π)`, it becomes the loop `t ↦ 2π t`, of winding number `1`,
  while the constant loop has winding number `0`.
* `no_retraction_of_disk_homeomorph`: if `M ≃ₜ closedBall (0 : ℂ) 1` carries a continuous
  `ι : Circle2Pi → M` onto `sphere (0 : ℂ) 1`, then `M` has no retraction onto `ι`.
* `isTopologicalFilling_of_disk_homeomorph`: the same hypotheses for `F.ι` give
  `IsTopologicalFilling F`.

**Scope.** `IsometricFilling` already carries the field `no_boundary_retraction`, so
`IsTopologicalFilling F` also follows directly from that field
(`isTopologicalFilling_of_isometricFilling`). The new content here is that the field is
*true* for every topological disk filling. It is a property of disks, not an extra
assumption, so the `4 / π` and `π² / 2` bounds apply to them without further hypotheses.
-/

open Metric Set Complex unitInterval

@[expose] public section

noncomputable section

/-- The unit circle `sphere (0 : ℂ) 1` as Mathlib's `Circle` (helper). -/
def sphereToCircle (z : Metric.sphere (0 : ℂ) 1) : Circle :=
  ⟨(z : ℂ), z.2⟩

/-- `sphereToCircle` is continuous (helper). -/
theorem continuous_sphereToCircle : Continuous sphereToCircle :=
  continuous_subtype_val.subtype_mk _

/-- `exp (x i)` lies in the closed unit disk (helper). -/
theorem exp_ofReal_mul_I_mem_closedBall (x : ℝ) :
    Complex.exp (x * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]

/-- `exp (x i)` lies on the unit circle (helper). -/
theorem exp_ofReal_mul_I_mem_sphere (x : ℝ) :
    Complex.exp (x * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]

/-- The base point `1` of the closed unit disk (helper). -/
def diskBase : Metric.closedBall (0 : ℂ) 1 :=
  ⟨1, by simp⟩

/-- The boundary loop `t ↦ exp (2π i t)` as a loop in the closed unit disk (helper). -/
def diskBoundaryLoop : Path diskBase diskBase where
  toFun t := ⟨Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I),
    exp_ofReal_mul_I_mem_closedBall _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := by
    apply Subtype.ext
    simp [diskBase]
  target' := by
    apply Subtype.ext
    simp [diskBase, Complex.exp_two_pi_mul_I]

/-- The closed unit disk is simply connected, being convex and nonempty (helper). -/
theorem simplyConnected_closedBall_one :
    SimplyConnectedSpace (Metric.closedBall (0 : ℂ) 1) := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  infer_instance

/-- The angle homeomorphism inverts `Circle.exp` (helper). -/
theorem homeomorphCircle'_symm_exp (x : ℝ) :
    AddCircle.homeomorphCircle'.symm (Circle.exp x) = (x : AddCircle (2 * Real.pi)) := by
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle'_apply_mk]

/-- **Theorem 1 (No retraction of the closed disk onto its boundary circle):**
there is no continuous `r : closedBall (0 : ℂ) 1 → sphere (0 : ℂ) 1` fixing every point
of `sphere (0 : ℂ) 1`. -/
theorem no_retraction_closedBall_to_sphere :
    ¬ ∃ r : Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : ℂ) 1, Continuous r ∧
      ∀ (x : ℂ) (hx : x ∈ Metric.sphere (0 : ℂ) 1),
        (r ⟨x, Metric.sphere_subset_closedBall hx⟩ : ℂ) = x := by
  rintro ⟨r, hr, hfix⟩
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have := simplyConnected_closedBall_one
  let g : C(Metric.closedBall (0 : ℂ) 1, AddCircle (2 * Real.pi)) :=
    ⟨fun x => AddCircle.homeomorphCircle'.symm (sphereToCircle (r x)),
      AddCircle.homeomorphCircle'.symm.continuous.comp (continuous_sphereToCircle.comp hr)⟩
  -- `g` turns the boundary loop into `t ↦ 2π t`
  have hkey : ∀ t : I, g (diskBoundaryLoop t) =
      ((2 * Real.pi * t : ℝ) : AddCircle (2 * Real.pi)) := by
    intro t
    have hc : sphereToCircle (r (diskBoundaryLoop t)) = Circle.exp (2 * Real.pi * t) := by
      apply Circle.ext
      rw [Circle.coe_exp]
      exact hfix _ (exp_ofReal_mul_I_mem_sphere _)
    change AddCircle.homeomorphCircle'.symm (sphereToCircle (r (diskBoundaryLoop t))) = _
    rw [hc, homeomorphCircle'_symm_exp]
  have hbase : g diskBase = 0 := by
    have h0 := hkey 0
    rw [diskBoundaryLoop.source] at h0
    rw [h0]
    simp
  -- winding number of the image of the boundary loop is `1`
  let γ : Path (g diskBase) (g diskBase) := diskBoundaryLoop.map g.continuous
  let f₁ : C(I, ℝ) := ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
  have hf₁ : ((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ f₁ = γ := by
    funext t
    exact (hkey t).symm
  have hw₁ := AddCircle.windingNumber_eq_div γ f₁ hf₁
  have hv₁ : (f₁ 1 - f₁ 0) / (2 * Real.pi) = 1 := by
    change (2 * Real.pi * ((1 : I) : ℝ) - 2 * Real.pi * ((0 : I) : ℝ)) / (2 * Real.pi) = 1
    simp [Real.pi_ne_zero]
  -- winding number of the constant loop is `0`
  let f₀ : C(I, ℝ) := ContinuousMap.const I 0
  have hf₀ : ((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ f₀ = Path.refl (g diskBase) := by
    funext t
    change ((0 : ℝ) : AddCircle (2 * Real.pi)) = g diskBase
    rw [hbase]
    simp
  have hw₀ := AddCircle.windingNumber_eq_div (Path.refl (g diskBase)) f₀ hf₀
  have hv₀ : (f₀ 1 - f₀ 0) / (2 * Real.pi) = 0 := by simp [f₀]
  -- the two loops are homotopic, since the disk is simply connected
  have hhom : γ.Homotopic (Path.refl (g diskBase)) := by
    have h := (SimplyConnectedSpace.paths_homotopic diskBoundaryLoop
      (Path.refl diskBase)).map g
    convert h using 1
    ext t
    rfl
  have hq : (Path.Homotopic.Quotient.mk γ) =
      Path.Homotopic.Quotient.mk (Path.refl (g diskBase)) :=
    Quotient.sound hhom
  rw [hq, hw₀, hv₀, hv₁] at hw₁
  exact zero_ne_one hw₁

variable {M : Type*} [TopologicalSpace M]

/-- **Lemma (No retraction for a homeomorphic disk):** if `h : M ≃ₜ closedBall (0 : ℂ) 1`
and a continuous `ι : Circle2Pi → M` is carried by `h` onto `sphere (0 : ℂ) 1`, then no
continuous `r : M → Circle2Pi` satisfies `r ∘ ι = id`. -/
theorem no_retraction_of_disk_homeomorph (ι : Circle2Pi → M) (hι : Continuous ι)
    (h : M ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (h_into : ∀ θ : Circle2Pi, (h (ι θ) : ℂ) ∈ Metric.sphere (0 : ℂ) 1)
    (h_onto : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ∃ θ : Circle2Pi, (h (ι θ) : ℂ) = z) :
    ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ : Circle2Pi, r (ι θ) = θ := by
  rintro ⟨r, hr, hrι⟩
  refine no_retraction_closedBall_to_sphere
    ⟨fun x => ⟨(h (ι (r (h.symm x))) : ℂ), h_into _⟩, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp
      (h.continuous.comp (hι.comp (hr.comp h.symm.continuous)))
  · intro z hz
    obtain ⟨θ, hθ⟩ := h_onto z hz
    have hx : (⟨z, Metric.sphere_subset_closedBall hz⟩ : Metric.closedBall (0 : ℂ) 1) =
        h (ι θ) := Subtype.ext hθ.symm
    change (h (ι (r (h.symm ⟨z, _⟩))) : ℂ) = z
    rw [hx, Homeomorph.symm_apply_apply, hrι, hθ]

variable {N : Type*} [MetricSpace N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]

/-- **Theorem 2 (`IsTopologicalFilling` for topological disk fillings):** if
`h : N ≃ₜ closedBall (0 : ℂ) 1` carries the boundary `F.ι` onto `sphere (0 : ℂ) 1`, then
`IsTopologicalFilling F`, derived from the no-retraction theorem for the disk. -/
theorem isTopologicalFilling_of_disk_homeomorph (F : IsometricFilling N)
    (h : N ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (h_into : ∀ θ : Circle2Pi, (h (F.ι θ) : ℂ) ∈ Metric.sphere (0 : ℂ) 1)
    (h_onto : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ∃ θ : Circle2Pi, (h (F.ι θ) : ℂ) = z) :
    IsTopologicalFilling F :=
  ⟨no_retraction_of_disk_homeomorph F.ι F.isometry_ι.continuous h h_into h_onto⟩

/-- `IsTopologicalFilling F` also follows from the structure field
`F.no_boundary_retraction` of every `IsometricFilling` (recorded for transparency). -/
theorem isTopologicalFilling_of_isometricFilling (F : IsometricFilling N) :
    IsTopologicalFilling F :=
  ⟨F.no_boundary_retraction⟩

/-- **Corollary (`4 / π` for topological disk fillings):** under the hypotheses of
`isTopologicalFilling_of_disk_homeomorph`, `ofReal (4 / π) ≤ μH[2] univ`. -/
theorem disk_filling_area_ge_four_div_pi (F : IsometricFilling N)
    (h : N ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (h_into : ∀ θ : Circle2Pi, (h (F.ι θ) : ℂ) ∈ Metric.sphere (0 : ℂ) 1)
    (h_onto : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ∃ θ : Circle2Pi, (h (F.ι θ) : ℂ) = z) :
    ENNReal.ofReal (4 / Real.pi) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set N) :=
  haveI := isTopologicalFilling_of_disk_homeomorph F h h_into h_onto
  topological_filling_area_ge_four_div_pi F

/-- An isometric boundary circle on a topological disk is an `IsometricFilling`: the
`no_boundary_retraction` field is discharged by `no_retraction_of_disk_homeomorph`. The
uninterpreted field `is_orientable_surface` is set to `True` (a disk is orientable). -/
def IsometricFilling.ofDiskHomeomorph (ι : Circle2Pi → N) (hι : Isometry ι)
    (h : N ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (h_into : ∀ θ : Circle2Pi, (h (ι θ) : ℂ) ∈ Metric.sphere (0 : ℂ) 1)
    (h_onto : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ∃ θ : Circle2Pi, (h (ι θ) : ℂ) = z) :
    IsometricFilling N where
  ι := ι
  isometry_ι := hι
  is_orientable_surface := True
  valid_topology := trivial
  no_boundary_retraction := no_retraction_of_disk_homeomorph ι hι.continuous h h_into h_onto

/-- **Corollary (`π² / 2` for topological disks, no retraction hypothesis):** if `N` is
homeomorphic to `closedBall (0 : ℂ) 1` and an isometric `ι : Circle2Pi → N` is carried
onto `sphere (0 : ℂ) 1`, then `ofReal (π² / 2) ≤ μH[2] univ`. -/
theorem disk_filling_area_ge_pi_sq_div_two (ι : Circle2Pi → N) (hι : Isometry ι)
    (h : N ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (h_into : ∀ θ : Circle2Pi, (h (ι θ) : ℂ) ∈ Metric.sphere (0 : ℂ) 1)
    (h_onto : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ∃ θ : Circle2Pi, (h (ι θ) : ℂ) = z) :
    ENNReal.ofReal (Real.pi ^ 2 / 2) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set N) :=
  gromov_universal_pi_sq_div_two_bound
    (IsometricFilling.ofDiskHomeomorph ι hι h h_into h_onto)

end

end
