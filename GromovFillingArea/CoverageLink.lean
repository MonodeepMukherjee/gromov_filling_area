/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CircleDistCoeff
public import GromovFillingArea.EmbeddedAreaFormula
public import GromovFillingArea.WindNumberDegree
public import GromovFillingArea.RiemannianCLZ

/-!
# The coverage link (Lemma 3.4 of Chen–Li–Zhong, last input)

This module discharges the `coverage` field of `RiemannianCLZFilling` for a
`RiemannianParamFilling` whose boundary loop is a product of squares in `π₁`
(`TopologicalSurfaceFilling.boundary_relation`; true for every compact surface).

* `volume_le_lintegral_abs_jac2_of_lipschitz`: the image bound
  `volume S ≤ ∫⁻_D |J₂ G|` for a **Lipschitz** `G` and `S ⊆ G '' D`, with `fderiv` in place of an
  everywhere derivative (Rademacher: the non-differentiability set is null, and its Lipschitz
  image is null by `hausdorffMeasure_image_le` + `hausdorffMeasure_two_E2`);
* `curveArea_le_integral_abs_jac2_of_lipschitz`: the matching coverage inequality;
* `fillMap`: the mixed Fourier map on the filling itself, with `mixMap distFun = fillMap ∘ param`;
* `conj_fillMap_boundary`: on the boundary `conj (fillMap (ι s)) = curve s` (circle-distance
  coefficients, `fourierCoeffOn_circDist`);
* `coverage_of_boundary_relation`: the field, via `mem_range_of_windNumber_ne_zero`
  applied to `conj ∘ fillMap`;
* `hausdorff_bound_of_boundary_relation`: `56ζ(3)/π² ≤ μH[2]` with only `area_formula` assumed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace FourierJordan

open GromovFillingArea.FourierCoverage

/-- A Lipschitz map `E2 → ℂ` sends null sets to null sets. -/
theorem volume_image_eq_zero_of_lipschitz {G : E2 → ℂ} {K : NNReal} (hG : LipschitzWith K G)
    {Z : Set E2} (hZ : volume Z = 0) : volume (G '' Z) = 0 := by
  set f : E2 → E2 := fun y => cplxE2 (G y)
  have hf : LipschitzWith K f := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [f, LinearIsometryEquiv.dist_map]
    exact hG.dist_le_mul x y
  have h1 : μH[2] (f '' Z) = 0 := by
    have := hf.hausdorffMeasure_image_le (d := 2) (by norm_num) Z
    rw [hausdorffMeasure_two_E2 Z, hZ, mul_zero, mul_zero] at this
    exact le_antisymm this bot_le
  have h2 : volume (f '' Z) = 0 := by
    rw [hausdorffMeasure_two_E2] at h1
    have hc : ENNReal.ofReal (4 / Real.pi) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]
      positivity
    exact (mul_eq_zero.1 h1).resolve_left hc
  calc volume (G '' Z) = volume (cplxE2 '' (G '' Z)) := by
        rw [LinearIsometryEquiv.image_eq_preimage_symm]
        exact (cplxE2.symm.measurePreserving.measure_preimage_emb
          cplxE2.symm.toHomeomorph.measurableEmbedding _).symm
    _ = volume (f '' Z) := by rw [Set.image_image]
    _ = 0 := h2

/-- **Image bound for Lipschitz maps.** `fderiv` replaces an everywhere derivative. -/
theorem volume_le_lintegral_abs_jac2_of_lipschitz {G : E2 → ℂ} {K : NNReal}
    (hG : LipschitzWith K G) {D : Set E2} (hD : MeasurableSet D) {S : Set ℂ}
    (hS : S ⊆ G '' D) :
    volume S ≤ ∫⁻ x in D, ENNReal.ofReal |jac2 (fderiv ℝ G x)| := by
  set D' := D ∩ {x | DifferentiableAt ℝ G x}
  have hD' : MeasurableSet D' := hD.inter (measurableSet_of_differentiableAt ℝ G)
  have hZ : volume (D \ D') = 0 := by
    have hae := hG.ae_differentiableAt (μ := (volume : Measure E2))
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae)
    exact fun h => hx.2 ⟨hx.1, h⟩
  have hsplit : G '' D ⊆ G '' D' ∪ G '' (D \ D') := by
    rw [← image_union, union_sdiff_cancel inter_subset_left]
  have h1 : volume S ≤ volume (G '' D') := by
    calc volume S ≤ volume (G '' D' ∪ G '' (D \ D')) := measure_mono (hS.trans hsplit)
      _ ≤ volume (G '' D') + volume (G '' (D \ D')) := measure_union_le _ _
      _ = volume (G '' D') := by rw [volume_image_eq_zero_of_lipschitz hG hZ, add_zero]
  have h2 := volume_le_lintegral_abs_jac2 hD'
    (fun x hx => hx.2.hasFDerivAt.hasFDerivWithinAt) (subset_refl (G '' D'))
  exact h1.trans (h2.trans (lintegral_mono_set inter_subset_left))

/-- **Coverage for Lipschitz maps.** With `gap > 0`, only image containment remains. -/
theorem curveArea_le_integral_abs_jac2_of_lipschitz {a : ℕ → ℂ} {m : ℕ → ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hm0 : m 0 = 1) (hgap : 0 < gap a m N)
    {G : E2 → ℂ} {K : NNReal} (hG : LipschitzWith K G) {D : Set E2} (hD : MeasurableSet D)
    (hint : IntegrableOn (fun x => |jac2 (fderiv ℝ G x)|) D)
    (hcover : {y | windNumber (curve a m N) (dcurve a m N) y ≠ 0} ⊆ G '' D) :
    curveArea a m N ≤ ∫ x in D, |jac2 (fderiv ℝ G x)| := by
  have hae : ∀ᵐ y ∂(volume : Measure ℂ),
      |windNumber (curve a m N) (dcurve a m N) y| ≤ 1 := by
    refine (measure_eq_zero_iff_ae_notMem.1 (volume_range_curve a m N)).mono fun y hy => ?_
    exact abs_windNumber_curve_le hN hm0 hgap fun s hs => hy ⟨s, hs⟩
  have h1 := ofReal_integral_abs_le_volume_ne_zero_ae hae
  have h2 := volume_le_lintegral_abs_jac2_of_lipschitz hG hD hcover
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => abs_nonneg _)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => abs_nonneg _)).1
    (h1.trans h2)

/-! ### Coefficients of a Lipschitz family -/

/-- Fourier coefficients on `[0, 2π]` are `1`-Lipschitz for the sup distance. -/
theorem norm_fourierCoeffOn_sub_le {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {C : ℝ} (h : ∀ θ, ‖f θ - g θ‖ ≤ C) (n : ℤ) :
    ‖fourierCoeffOn Real.two_pi_pos f n - fourierCoeffOn Real.two_pi_pos g n‖ ≤ C := by
  have : Fact (0 < 2 * Real.pi - 0) := ⟨by linarith [Real.two_pi_pos]⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0)
  have he : Continuous fun x : ℝ => fourier (-n) (x : AddCircle (2 * Real.pi - 0)) :=
    (fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, ← smul_sub,
    ← intervalIntegral.integral_sub
      (f := fun x => fourier (-n) (x : AddCircle (2 * Real.pi - 0)) • f x)
      (g := fun x => fourier (-n) (x : AddCircle (2 * Real.pi - 0)) • g x)
      ((he.smul hf).intervalIntegrable _ _) ((he.smul hg).intervalIntegrable _ _), norm_smul]
  have hb : ∀ x ∈ Ι (0 : ℝ) (2 * Real.pi),
      ‖fourier (-n) (x : AddCircle (2 * Real.pi - 0)) • f x -
        fourier (-n) (x : AddCircle (2 * Real.pi - 0)) • g x‖ ≤ C := by
    intro x _
    rw [← smul_sub, norm_smul]
    have h1 : ‖fourier (-n) (x : AddCircle (2 * Real.pi - 0))‖ ≤ 1 :=
      (ContinuousMap.norm_coe_le_norm _ _).trans (fourier_norm (-n)).le
    calc _ ≤ 1 * C := mul_le_mul h1 (h x) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hI
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  calc 1 / (2 * Real.pi) * _ ≤ 1 / (2 * Real.pi) * (C * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = C := by field_simp

/-! ### The mixed map on the filling -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The mixed Fourier map `Gⱼ` on the filling itself. -/
def fillMap (F : RiemannianParamFilling M) {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) (j : Fin N)
    (p : M) : ℂ :=
  2 * ∑ k : Fin N, (U j k : ℂ) * fourierCoeffOn Real.two_pi_pos
    (fun θ : ℝ => ((dist p (F.ι (θ : Circle2Pi)) : ℝ) : ℂ)) (2 * ((k : ℕ) : ℤ) + 1)

theorem mixMap_eq_fillMap (F : RiemannianParamFilling M) {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    mixMap F.distFun U j = fillMap F U j ∘ F.param := rfl

theorem continuous_dist_boundary (F : RiemannianParamFilling M) (p : M) :
    Continuous fun θ : ℝ => ((dist p (F.ι (θ : Circle2Pi)) : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_const.dist
    (F.isometry_ι.continuous.comp (AddCircle.continuous_mk' _)))

/-- `fillMap` is Lipschitz with constant `2 ∑ₖ |Uⱼₖ|`. -/
theorem lipschitzWith_fillMap (F : RiemannianParamFilling M) {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    LipschitzWith (Real.toNNReal (2 * ∑ k, |U j k|)) (fillMap F U j) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have hc : ∀ k : Fin N, ‖fourierCoeffOn Real.two_pi_pos
      (fun θ : ℝ => ((dist p (F.ι (θ : Circle2Pi)) : ℝ) : ℂ)) (2 * ((k : ℕ) : ℤ) + 1) -
      fourierCoeffOn Real.two_pi_pos
      (fun θ : ℝ => ((dist q (F.ι (θ : Circle2Pi)) : ℝ) : ℂ)) (2 * ((k : ℕ) : ℤ) + 1)‖ ≤
      dist p q := fun k =>
    norm_fourierCoeffOn_sub_le (continuous_dist_boundary F p) (continuous_dist_boundary F q)
      (fun θ => by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact abs_dist_sub_le _ _ _) _
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, fillMap, fillMap, ← mul_sub,
    ← Finset.sum_sub_distrib, norm_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [← mul_sub]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc 2 * ‖∑ k, (U j k : ℂ) * (_ - _)‖ ≤ 2 * ∑ k, |U j k| * dist p q := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        exact hc k
    _ = ∑ k, 2 * |U j k| * dist p q := by
        rw [Finset.mul_sum]
        simp only [mul_assoc]

/-- Conjugation in `ℂ` as a continuous real-linear equivalence. -/
abbrev conjL : ℂ ≃L[ℝ] ℂ := Complex.conjCLE

/-- `ex' (-m) s` conjugates to `ex m s`. -/
theorem conj_ex'_neg (m : ℕ) (s : ℝ) : starRingEnd ℂ (ex' (-(m : ℤ)) s) = ex m s := by
  simp only [ex', ex, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- **Boundary identity.** On the boundary, the conjugated mixed map is the Fourier–Jordan
curve with coefficients `mixCoeff (U j)` and odd frequencies. -/
theorem conj_fillMap_boundary (F : RiemannianParamFilling M) {n : ℕ}
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin (n + 1)) (s : ℝ) :
    starRingEnd ℂ (fillMap F U j (F.ι (s : Circle2Pi))) =
      curve (mixCoeff (U j)) oddFreq (n + 1) s := by
  have hd : ∀ θ : ℝ, dist (F.ι (s : Circle2Pi)) (F.ι (θ : Circle2Pi)) =
      ‖((s - θ : ℝ) : Circle2Pi)‖ := fun θ => by
    rw [F.isometry_ι.dist_eq, dist_eq_norm, AddCircle.coe_sub]
  have hc : ∀ k : Fin (n + 1), fourierCoeffOn Real.two_pi_pos
      (fun θ : ℝ => ((dist (F.ι (s : Circle2Pi)) (F.ι (θ : Circle2Pi)) : ℝ) : ℂ))
      (2 * ((k : ℕ) : ℤ) + 1) =
      ((-(rho (2 * k + 1) / 2) : ℝ) : ℂ) * ex' (-((2 * k + 1 : ℕ) : ℤ)) s := fun k => by
    simp_rw [hd]
    rw [show (2 * ((k : ℕ) : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring]
    exact fourierCoeffOn_circDist s (2 * k + 1) ⟨k, rfl⟩
  rw [fillMap, curve, Finset.sum_range]
  simp only [hc, map_mul, map_sum, map_ofNat, Complex.conj_ofReal, conj_ex'_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mixCoeff, dite_eq_left k.isLt]
  simp only [Fin.eta, oddFreq]
  push_cast
  ring

/-- Conjugating the target flips the sign of `J₂`. -/
theorem abs_jac2_conj (f : E2 →L[ℝ] ℂ) :
    |jac2 ((conjL : ℂ →L[ℝ] ℂ).comp f)| = |jac2 f| := by
  have h : jac2 ((conjL : ℂ →L[ℝ] ℂ).comp f) = -jac2 f := by
    simp only [jac2, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, RCLike.conj_conj]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [h, abs_neg]

/-- **The coverage field** (Lemma 3.4 of Chen–Li–Zhong) for a Riemannian-parametrized filling
whose boundary loop is a product of squares, on a measurable parameter domain. -/
theorem coverage_of_boundary_relation (F : RiemannianParamFilling M)
    (hrel : TopologicalSurfaceFilling.boundaryClass F.ι F.isometry_ι.continuous ∈
      TopologicalSurfaceFilling.squares (FundamentalGroup M (F.ι 0)))
    (hD : MeasurableSet F.dom) (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (j : Fin (n + 1))
    (hgap : 0 < gap (mixCoeff (U j)) oddFreq (n + 1)) :
    curveArea (mixCoeff (U j)) oddFreq (n + 1) ≤
      ∫ x in F.dom, |jac2 (fderiv ℝ (mixMap F.distFun U j) x)| := by
  set g : M → ℂ := fun p => starRingEnd ℂ (fillMap F U j p)
  set G : E2 → ℂ := fun x => conjL (mixMap F.distFun U j x)
  have hGg : G = g ∘ F.param := rfl
  have hgl : LipschitzWith (Real.toNNReal (2 * ∑ k, |U j k|)) g := by
    have h := Complex.conjLIE.lipschitzWith.comp (lipschitzWith_fillMap F U j)
    rw [one_mul] at h
    exact h
  have hGl : LipschitzWith (Real.toNNReal (2 * ∑ k, |U j k|) * F.lip) G := by
    rw [hGg]
    exact hgl.comp F.lipschitz_param
  have hfd : ∀ x, fderiv ℝ G x = (conjL : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (mixMap F.distFun U j) x) :=
    fun x => conjL.comp_fderiv
  -- integrability of the row integrand, from the pointwise sum bound
  have hae := ae_sum_abs_jac2_le F.distFun F.lipschitz_joint F.lipschitz_slice F.frame
    F.grad_le F.dens F.dens_spec
  have hm : Measurable fun x => |jac2 (fderiv ℝ (mixMap F.distFun U j) x)| := by
    have h0 := measurable_fderiv_apply_const ℝ (mixMap F.distFun U j) (EuclideanSpace.single 0 1)
    have h1 := measurable_fderiv_apply_const ℝ (mixMap F.distFun U j) (EuclideanSpace.single 1 1)
    exact continuous_abs.measurable.comp (Complex.measurable_im.comp
      ((Complex.continuous_conj.measurable.comp h0).mul h1))
  have hint : IntegrableOn (fun x => |jac2 (fderiv ℝ (mixMap F.distFun U j) x)|) F.dom :=
    F.dens_integrable.mono' hm.aestronglyMeasurable (ae_restrict_of_ae (hae.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact (Finset.single_le_sum
        (f := fun j => |jac2 (fderiv ℝ (mixMap F.distFun U j) x)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (hx (n + 1) U hU)))
  have hint' : IntegrableOn (fun x => |jac2 (fderiv ℝ G x)|) F.dom := by
    simpa only [hfd, abs_jac2_conj] using hint
  have hcover : {y | windNumber (curve (mixCoeff (U j)) oddFreq (n + 1))
      (dcurve (mixCoeff (U j)) oddFreq (n + 1)) y ≠ 0} ⊆ G '' F.dom := by
    intro y hy
    have hr := mem_range_of_windNumber_ne_zero F.ι F.isometry_ι.continuous hrel
      hgl.continuous (n := n + 1) (by omega) rfl hgap (fun s => conj_fillMap_boundary F U j s) hy
    rw [hGg, image_comp, F.param_surj, image_univ]
    exact hr
  have h := curveArea_le_integral_abs_jac2_of_lipschitz (by omega) rfl hgap hGl hD hint' hcover
  simpa only [hfd, abs_jac2_conj] using h

/-- **Chen–Li–Zhong with coverage proved.** For a Riemannian-parametrized filling on a measurable
domain whose boundary loop is a product of squares (every compact surface), the only remaining
analytic assumption is the `area_formula` field of `RiemannianParamFilling`. -/
theorem hausdorff_bound_of_boundary_relation (F : RiemannianParamFilling M)
    (hrel : TopologicalSurfaceFilling.boundaryClass F.ι F.isometry_ι.continuous ∈
      TopologicalSurfaceFilling.squares (FundamentalGroup M (F.ι 0)))
    (hD : MeasurableSet F.dom) :
    ENNReal.ofReal (56 * (riemannZeta 3).re / Real.pi ^ 2) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (Set.univ : Set M) :=
  RiemannianCLZFilling.hausdorff_bound
    { toRiemannianParamFilling := F
      coverage := coverage_of_boundary_relation F hrel hD }

end FourierJordan
