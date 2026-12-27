/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.GlobalStokes
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The boundary of a compact orientable surface is not a retract

`M` is a compact orientable `C¹` surface of any genus with a continuous Riemannian metric, and its
boundary is an isometric copy `ι` of the circle of length `2π`.

* `no_retraction`: there is no continuous `r : M → S¹` with `r (ι θ) = θ`.
* `isometricFilling`: hence `M` is an `IsometricFilling`, and every bound for `IsometricFilling`
  holds for such surfaces without a topological assumption.

## Proof

Suppose `r` is a retraction. Approximate `(cos r, sin r)` by a Lipschitz map `(F, G)` to the unit
circle with the same boundary values (`exists_lip_circle_map`). It takes values in a curve, so its
Jacobian vanishes almost everywhere (`ae_chartJac_eq_zero`). By Stokes' theorem
(`GlobalStokes.global_stokes`) the integral of `F dG` over the boundary is `0`. But it is
`∫ cos² = π`.
-/

@[expose] public section

namespace OrientableSurface

open Set Filter Topology MeasureTheory TorusForm TorusCalib TorusAnchors BoundaryEdge ChartStokes
  RiemannArea RiemannGrad SurfaceOrientation ChartChange GluingTools Bundle Manifold
open scoped NNReal ENNReal

section Approximation

variable {M : Type*} [MetricSpace M] [CompactSpace M]

/-- Lipschitz functions form an algebra. -/
def lipSubalgebra (M : Type*) [MetricSpace M] [CompactSpace M] : Subalgebra ℝ C(M, ℝ) where
  carrier := {f | Lip f}
  mul_mem' := fun ha hb => Lip.mul ha hb
  add_mem' := fun ha hb => Lip.add ha hb
  algebraMap_mem' := fun c => lip_const c

/-- Lipschitz functions are uniformly dense in the continuous functions. -/
theorem exists_lip_near {f : M → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g, Lip g ∧ ∀ x, |g x - f x| < δ := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (lipSubalgebra M) (fun x y hxy => ⟨fun z => dist z x, ⟨⟨fun z => dist z x, by fun_prop⟩,
      ⟨1, LipschitzWith.dist_left x⟩, rfl⟩, by simpa using (dist_pos.2 hxy.symm).ne⟩) f hf δ hδ
  exact ⟨g, g.2, hg⟩

/-- A continuous function that is Lipschitz on `s` is uniformly close to Lipschitz functions with
the same values on `s`. -/
theorem exists_lip_near_eqOn {f : M → ℝ} (hf : Continuous f) {s : Set M} {K : ℝ≥0}
    (hs : LipschitzOnWith K f s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g, Lip g ∧ EqOn g f s ∧ ∀ x, |g x - f x| < δ := by
  obtain ⟨g₀, hg₀, he⟩ := hs.extend_real
  obtain ⟨h, ⟨C, hC⟩, hh⟩ := exists_lip_near (f := fun x => f x - g₀ x)
    (hf.sub hg₀.continuous) (half_pos hδ)
  refine ⟨fun x => g₀ x + (h x - max (-(δ / 2)) (min (δ / 2) (h x))),
    Lip.add ⟨K, hg₀⟩ ⟨_, hC.sub ((hC.const_min _).const_max _)⟩, fun x hx => ?_, fun x => ?_⟩
  · have h1 := abs_lt.1 (hh x)
    rw [← he hx, sub_self, sub_zero] at h1
    change g₀ x + (h x - max (-(δ / 2)) (min (δ / 2) (h x))) = f x
    rw [min_eq_right h1.2.le, max_eq_right h1.1.le, sub_self, add_zero, he hx]
  · have h1 := abs_lt.1 (hh x)
    have h2 : -(δ / 2) ≤ max (-(δ / 2)) (min (δ / 2) (h x)) := le_max_left _ _
    have h3 : max (-(δ / 2)) (min (δ / 2) (h x)) ≤ δ / 2 :=
      max_le (by linarith) (min_le_left _ _)
    exact abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-! ### Circle-valued maps -/

/-- A `2π`-periodic `1`-Lipschitz function on the line is `1`-Lipschitz on the circle. -/
theorem lipschitzWith_lift {F : ℝ → ℝ} (hF : Function.Periodic F (2 * Real.pi))
    (hL : LipschitzWith 1 F) : LipschitzWith 1 (hF.lift : Circle2Pi → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun θ φ => ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := circle2Pi_exists_rep_Ioc (φ - (t : Circle2Pi))
  obtain rfl : φ = ((t + s : ℝ) : Circle2Pi) := by
    rw [AddCircle.coe_add, hs, add_sub_cancel]
  have h1 : dist (t : Circle2Pi) ((t + s : ℝ) : Circle2Pi) = |s| := by
    rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub, add_sub_cancel_left,
      circle2Pi_norm_coe_of_abs_le s (abs_le.2 ⟨hs1.le, hs2⟩)]
  have h2 := hL.dist_le_mul t (t + s)
  rw [Real.dist_eq t, sub_add_cancel_left, abs_neg] at h2
  change dist (F t) (F (t + s)) ≤ 1 * dist (t : Circle2Pi) ((t + s : ℝ) : Circle2Pi)
  rwa [h1]

/-- A continuous map `r` to the circle that is Lipschitz on `s` can be replaced by a Lipschitz
map `(F, G)` to the unit circle with the same values on `s`. -/
theorem exists_lip_circle_map {r : M → Circle2Pi} (hr : Continuous r) {s : Set M}
    {K : ℝ≥0} (hs : LipschitzOnWith K r s) :
    ∃ F G : M → ℝ, Lip F ∧ Lip G ∧ (∀ x, F x ^ 2 + G x ^ 2 = 1) ∧
      (∀ x ∈ s, F x = Real.cos_periodic.lift (r x)) ∧
      ∀ x ∈ s, G x = Real.sin_periodic.lift (r x) := by
  have hc := lipschitzWith_lift Real.cos_periodic Real.lipschitzWith_cos
  have hd := lipschitzWith_lift Real.sin_periodic Real.lipschitzWith_sin
  have hcd : ∀ θ : Circle2Pi, Real.cos_periodic.lift θ ^ 2 + Real.sin_periodic.lift θ ^ 2 = 1 := by
    intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact Real.cos_sq_add_sin_sq t
  obtain ⟨f, hf, hfs, hfr⟩ := exists_lip_near_eqOn (hc.continuous.comp hr)
    (hc.comp_lipschitzOnWith hs) (δ := 1 / 4) (by norm_num)
  obtain ⟨g, hg, hgs, hgr⟩ := exists_lip_near_eqOn (hd.continuous.comp hr)
    (hd.comp_lipschitzOnWith hs) (δ := 1 / 4) (by norm_num)
  have hpos : ∀ x, 0 < f x ^ 2 + g x ^ 2 := by
    intro x
    have h1 := abs_lt.1 (hfr x)
    have h2 := abs_lt.1 (hgr x)
    have h3 := hcd (r x)
    simp only [Function.comp_apply] at h1 h2
    by_contra h
    have h4 : f x = 0 := by nlinarith [sq_nonneg (f x), sq_nonneg (g x)]
    have h5 : g x = 0 := by nlinarith [sq_nonneg (f x), sq_nonneg (g x)]
    rw [h4] at h1
    rw [h5] at h2
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  set N : M → ℝ := fun x => √(f x ^ 2 + g x ^ 2) with hN
  have hN0 : ∀ x, 0 < N x := fun x => Real.sqrt_pos.2 (hpos x)
  have hNL : Lip N := by
    obtain ⟨A, hA0, hA⟩ := hf.abs_le
    obtain ⟨B, hB0, hB⟩ := hg.abs_le
    refine lip_of_abs (K := A + B) (by positivity) fun x y => ?_
    have e : ∀ z, N z = ‖(⟨f z, g z⟩ : ℂ)‖ := fun z => by
      rw [hN, Complex.norm_eq_sqrt_sq_add_sq]
    rw [e, e]
    refine (abs_norm_sub_norm_le _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    rw [add_mul]
    exact add_le_add (hA x y) (hB x y)
  have hNs : ∀ x ∈ s, N x = 1 := fun x hx => by
    have h := hcd (r x)
    rw [hN]
    simp only
    rw [hfs hx, hgs hx]
    simp only [Function.comp_apply]
    rw [h, Real.sqrt_one]
  refine ⟨fun x => f x * (N x)⁻¹, fun x => g x * (N x)⁻¹, hf.mul (hNL.inv hN0),
    hg.mul (hNL.inv hN0), fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : N x ^ 2 = f x ^ 2 + g x ^ 2 := Real.sq_sqrt (hpos x).le
    have h2 := (hN0 x).ne'
    field_simp
    exact h1.symm
  · simp only
    rw [hNs x hx, inv_one, mul_one, hfs hx, Function.comp_apply]
  · simp only
    rw [hNs x hx, inv_one, mul_one, hgs hx, Function.comp_apply]

end Approximation

/-- `∮ F dG = π` if `(F, G)` runs once round the unit circle. -/
theorem circ_eq_pi {M : Type*} {ι : Circle2Pi → M} {F G : M → ℝ}
    (hF : ∀ t, F (bpt ι t) = Real.cos t) (hG : ∀ t, G (bpt ι t) = Real.sin t) :
    circ ι F G = Real.pi := by
  unfold circ
  simp only [hF, hG, Real.deriv_sin, ← sq]
  rw [integral_cos_sq]
  simp

section Surface

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The Jacobian of a Lipschitz map to the unit circle vanishes almost everywhere. -/
theorem ae_chartJac_eq_zero (z : M) {F G : M → ℝ} (hF : Lip F) (hG : Lip G)
    (h : ∀ x, F x ^ 2 + G x ^ 2 = 1) : ∀ᵐ x : Pl, x ∈ dom z → chartJac z F G x = 0 := by
  obtain ⟨K, hK⟩ := hF
  obtain ⟨L, hL⟩ := hG
  filter_upwards [ae_differentiableAt_comp_symm z hK, ae_differentiableAt_comp_symm z hL]
    with x h1 h2 hx
  set a : Pl → ℝ := fun v => F ((extChartAt (𝓡∂ 2) z).symm v) with ha
  set b : Pl → ℝ := fun v => G ((extChartAt (𝓡∂ 2) z).symm v) with hb
  have hab : ∀ v, a v ^ 2 + b v ^ 2 = 1 := fun v => h _
  have hd : ∀ w, a x * fderiv ℝ a x w + b x * fderiv ℝ b x w = 0 := by
    intro w
    have h3 := ((h1 hx).hasFDerivAt.pow 2).add ((h2 hx).hasFDerivAt.pow 2)
    have h4 : (fun v => a v ^ 2 + b v ^ 2) = fun _ => (1 : ℝ) := funext hab
    have h5 := congrArg (· w) (h3.unique (h4 ▸ hasFDerivAt_const (1 : ℝ) x))
    simp at h5
    linarith
  change det2 (grad a x) (grad b x) = 0
  have e0 := hd (EuclideanSpace.single 0 1)
  have e1 := hd (EuclideanSpace.single 1 1)
  have e := hab x
  simp only [det2, grad]
  linear_combination (-(fderiv ℝ a x (EuclideanSpace.single 0 1) *
    fderiv ℝ b x (EuclideanSpace.single 1 1) - fderiv ℝ a x (EuclideanSpace.single 1 1) *
    fderiv ℝ b x (EuclideanSpace.single 0 1))) * e +
    (a x * fderiv ℝ b x (EuclideanSpace.single 1 1) -
      b x * fderiv ℝ a x (EuclideanSpace.single 1 1)) * e0 +
    (b x * fderiv ℝ a x (EuclideanSpace.single 0 1) -
      a x * fderiv ℝ b x (EuclideanSpace.single 0 1)) * e1

/-- A compact surface with a continuous Riemannian metric has finite area. -/
theorem muH_univ_ne_top : μH[2] (univ : Set M) ≠ ⊤ := by
  refine (isCompact_univ.measure_lt_top_of_nhdsWithin fun x _ => ?_).ne
  rw [nhdsWithin_univ]
  obtain ⟨ρ, hρ, C, -, hC⟩ := exists_lipschitzOnWith_symm x (mem_extChartAt_target (I := 𝓡∂ 2) x)
  refine ⟨_, ?_, (hC.hausdorffMeasure_image_le (d := 2) zero_le_two).trans_lt ?_⟩
  · filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 2) x,
      (continuousAt_extChartAt (I := 𝓡∂ 2) x).preimage_mem_nhds (Metric.ball_mem_nhds _ hρ)]
      with y h1 h2
    exact ⟨_, ⟨h2, extChartAt_target_subset_range x ((extChartAt (𝓡∂ 2) x).map_source h1)⟩,
      (extChartAt (𝓡∂ 2) x).left_inv h1⟩
  · refine ENNReal.mul_lt_top (by finiteness) ((measure_mono inter_subset_left).trans_lt ?_)
    rw [hausdorff_plane]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

/-- **The boundary of a compact orientable surface is not a retract.** The surface may have any
genus. It carries a continuous Riemannian metric, and its boundary is an isometric copy of the
circle of length `2π`. -/
theorem no_retraction (hor : IsOrientable M) {ι : Circle2Pi → M} (hι : Isometry ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) :
    ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ := by
  rintro ⟨r, hr, hrι⟩
  obtain ⟨t, ρ, σ, ε, hε, -, -, -, -, hst⟩ := GlobalStokes.global_stokes hor muH_univ_ne_top
    hι.rimBiLip hbd
  have hs : LipschitzOnWith 1 r (range ι) := by
    rintro _ ⟨θ, rfl⟩ _ ⟨φ, rfl⟩
    rw [hrι, hrι, hι.edist_eq, ENNReal.coe_one, one_mul]
  obtain ⟨F, G, hF, hG, hFG, hFs, hGs⟩ := exists_lip_circle_map hr hs
  have hFι : ∀ t : ℝ, F (bpt ι t) = Real.cos t := fun t => by
    rw [bpt, hFs _ ⟨_, rfl⟩, hrι]
    rfl
  have hGι : ∀ t : ℝ, G (bpt ι t) = Real.sin t := fun t => by
    rw [bpt, hGs _ ⟨_, rfl⟩, hrι]
    rfl
  have h := hst F G hF hG
  rw [circ_eq_pi hFι hGι, Finset.sum_eq_zero fun z _ => ?_] at h
  · rcases hε with rfl | rfl <;> linarith [Real.pi_pos]
  · refine mul_eq_zero_of_right _ ((setIntegral_congr_ae (g := fun _ => (0 : ℝ))
      isOpen_interior.measurableSet ?_).trans (by simp))
    filter_upwards [ae_chartJac_eq_zero z hF hG hFG] with x hx hxd
    rw [hx hxd, mul_zero]

/-- **Compact orientable surfaces are isometric fillings.** A compact orientable `C¹` surface of
any genus, with a continuous Riemannian metric whose boundary is an isometric copy of the circle of
length `2π`, is an `IsometricFilling`. So every bound for `IsometricFilling` holds for it. -/
def isometricFilling (hor : IsOrientable M) {ι : Circle2Pi → M} (hι : Isometry ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) : IsometricFilling M where
  ι := ι
  isometry_ι := hι
  is_orientable_surface := IsOrientable M
  valid_topology := hor
  no_boundary_retraction := no_retraction hor hι hbd

end Surface

end OrientableSurface

end
