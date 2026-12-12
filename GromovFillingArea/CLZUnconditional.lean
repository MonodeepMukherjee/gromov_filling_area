/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CoverageLink
public import GromovFillingArea.EmbeddedAreaSum
public import GromovFillingArea.GramLimit

/-!
# The Chen–Li–Zhong bound with no assumed analytic fields

Final assembly of `plans/clz_unconditional_route.md`. For an isometric filling `Φ` of the circle
with

* a Lipschitz parametrization `param : E2 → M`, injective on a measurable domain `dom` of finite
  measure, with `param '' dom = univ`;
* a `1`-Lipschitz embedding `emb : M → ℝᴺ` that is an infinitesimal isometry along `param`
  (a.e.; Nash-type, true for smooth Riemannian fillings);
* boundary loop a product of squares in `π₁` (every compact surface),

we get `56 ζ(3) / π² ≤ μH[2](M)` (Riemannian `14 ζ(3) / π`). Inputs:

* `embCoverage_of_boundary_relation`: the `EmbCoverage` hypothesis, by the argument of
  `CoverageLink` restated for raw data (integrability from the Lipschitz bound on a
  finite-measure domain);
* `embedded_area_formula` (`EmbeddedAreaSum`): the lower area formula;
* `embedded_hausdorff_bound` (`GramLimit`): the Fourier–Jordan assembly.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FourierJordan

open GromovFillingArea.FourierCoverage

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The mixed Fourier map on the filling, from the boundary embedding alone. -/
def fillMapΦ (Φ : IsometricFilling M) {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) (j : Fin N)
    (p : M) : ℂ :=
  2 * ∑ k : Fin N, (U j k : ℂ) * fourierCoeffOn Real.two_pi_pos
    (fun θ : ℝ => ((dist p (Φ.ι (θ : Circle2Pi)) : ℝ) : ℂ)) (2 * ((k : ℕ) : ℤ) + 1)

theorem mixMap_embDistFun_eq (Φ : IsometricFilling M) (param : E2 → M) {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    mixMap (embDistFun Φ param) U j = fillMapΦ Φ U j ∘ param := rfl

theorem continuous_dist_boundaryΦ (Φ : IsometricFilling M) (p : M) :
    Continuous fun θ : ℝ => ((dist p (Φ.ι (θ : Circle2Pi)) : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_const.dist
    (Φ.isometry_ι.continuous.comp (AddCircle.continuous_mk' _)))

theorem lipschitzWith_fillMapΦ (Φ : IsometricFilling M) {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    LipschitzWith (Real.toNNReal (2 * ∑ k, |U j k|)) (fillMapΦ Φ U j) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have hc : ∀ k : Fin N, ‖fourierCoeffOn Real.two_pi_pos
      (fun θ : ℝ => ((dist p (Φ.ι (θ : Circle2Pi)) : ℝ) : ℂ)) (2 * ((k : ℕ) : ℤ) + 1) -
      fourierCoeffOn Real.two_pi_pos
      (fun θ : ℝ => ((dist q (Φ.ι (θ : Circle2Pi)) : ℝ) : ℂ)) (2 * ((k : ℕ) : ℤ) + 1)‖ ≤
      dist p q := fun k =>
    norm_fourierCoeffOn_sub_le (continuous_dist_boundaryΦ Φ p) (continuous_dist_boundaryΦ Φ q)
      (fun θ => by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact abs_dist_sub_le _ _ _) _
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, fillMapΦ, fillMapΦ, ← mul_sub,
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

theorem conj_fillMapΦ_boundary (Φ : IsometricFilling M) {n : ℕ}
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin (n + 1)) (s : ℝ) :
    starRingEnd ℂ (fillMapΦ Φ U j (Φ.ι (s : Circle2Pi))) =
      curve (mixCoeff (U j)) oddFreq (n + 1) s := by
  have hd : ∀ θ : ℝ, dist (Φ.ι (s : Circle2Pi)) (Φ.ι (θ : Circle2Pi)) =
      ‖((s - θ : ℝ) : Circle2Pi)‖ := fun θ => by
    rw [Φ.isometry_ι.dist_eq, dist_eq_norm, AddCircle.coe_sub]
  have hc : ∀ k : Fin (n + 1), fourierCoeffOn Real.two_pi_pos
      (fun θ : ℝ => ((dist (Φ.ι (s : Circle2Pi)) (Φ.ι (θ : Circle2Pi)) : ℝ) : ℂ))
      (2 * ((k : ℕ) : ℤ) + 1) =
      ((-(rho (2 * k + 1) / 2) : ℝ) : ℂ) * ex' (-((2 * k + 1 : ℕ) : ℤ)) s := fun k => by
    simp_rw [hd]
    rw [show (2 * ((k : ℕ) : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring]
    exact fourierCoeffOn_circDist s (2 * k + 1) ⟨k, rfl⟩
  rw [fillMapΦ, curve, Finset.sum_range]
  simp only [hc, map_mul, map_sum, map_ofNat, Complex.conj_ofReal, conj_ex'_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mixCoeff, dite_eq_left k.isLt]
  simp only [Fin.eta, oddFreq]
  push_cast
  ring

/-- `|J₂ f| ≤ ‖f‖²`. -/
theorem abs_jac2_le_norm_sq (f : E2 →L[ℝ] ℂ) : |jac2 f| ≤ ‖f‖ ^ 2 := by
  have h0 : ‖f (EuclideanSpace.single 0 1)‖ ≤ ‖f‖ := by
    simpa using f.le_opNorm (EuclideanSpace.single 0 (1 : ℝ))
  have h1 : ‖f (EuclideanSpace.single 1 1)‖ ≤ ‖f‖ := by
    simpa using f.le_opNorm (EuclideanSpace.single 1 (1 : ℝ))
  calc |jac2 f| ≤ ‖starRingEnd ℂ (f (EuclideanSpace.single 0 1)) *
        f (EuclideanSpace.single 1 1)‖ := Complex.abs_im_le_norm _
    _ = ‖f (EuclideanSpace.single 0 1)‖ * ‖f (EuclideanSpace.single 1 1)‖ := by
        rw [norm_mul, Complex.norm_conj]
    _ ≤ ‖f‖ * ‖f‖ := mul_le_mul h0 h1 (norm_nonneg _) (norm_nonneg _)
    _ = ‖f‖ ^ 2 := (sq _).symm

/-- **Coverage from raw data.** The `EmbCoverage` hypothesis of `GramLimit`. -/
theorem embCoverage_of_boundary_relation (Φ : IsometricFilling M) {param : E2 → M}
    {lip : NNReal} (hp : LipschitzWith lip param) {dom : Set E2} (hsurj : param '' dom = univ)
    (hD : MeasurableSet dom) (hdom : volume dom ≠ ⊤)
    (hrel : TopologicalSurfaceFilling.boundaryClass Φ.ι Φ.isometry_ι.continuous ∈
      TopologicalSurfaceFilling.squares (FundamentalGroup M (Φ.ι 0))) :
    EmbCoverage Φ dom param := by
  intro n U _ j hgap
  set g : M → ℂ := fun p => starRingEnd ℂ (fillMapΦ Φ U j p)
  set G : E2 → ℂ := fun x => conjL (mixMap (embDistFun Φ param) U j x)
  have hGg : G = g ∘ param := rfl
  have hgl : LipschitzWith (Real.toNNReal (2 * ∑ k, |U j k|)) g := by
    have h := Complex.conjLIE.lipschitzWith.comp (lipschitzWith_fillMapΦ Φ U j)
    rw [one_mul] at h
    exact h
  set K := Real.toNNReal (2 * ∑ k, |U j k|) * lip
  have hGl : LipschitzWith K G := by
    rw [hGg]
    exact hgl.comp hp
  have hfd : ∀ x, fderiv ℝ G x =
      (conjL : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (mixMap (embDistFun Φ param) U j) x) :=
    fun x => conjL.comp_fderiv
  have hm : Measurable fun x => |jac2 (fderiv ℝ G x)| := by
    have h0 := measurable_fderiv_apply_const ℝ G (EuclideanSpace.single 0 1)
    have h1 := measurable_fderiv_apply_const ℝ G (EuclideanSpace.single 1 1)
    exact continuous_abs.measurable.comp (Complex.measurable_im.comp
      ((Complex.continuous_conj.measurable.comp h0).mul h1))
  have hint : IntegrableOn (fun x => |jac2 (fderiv ℝ G x)|) dom := by
    refine (integrableOn_const (C := ((K : ℝ) ^ 2)) hdom).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact (abs_jac2_le_norm_sq _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hGl) 2)
  have hcover : {y | windNumber (curve (mixCoeff (U j)) oddFreq (n + 1))
      (dcurve (mixCoeff (U j)) oddFreq (n + 1)) y ≠ 0} ⊆ G '' dom := by
    intro y hy
    have hr := mem_range_of_windNumber_ne_zero Φ.ι Φ.isometry_ι.continuous hrel
      hgl.continuous (n := n + 1) (by omega) rfl hgap (fun s => conj_fillMapΦ_boundary Φ U j s)
      hy
    rw [hGg, image_comp, hsurj, image_univ]
    exact hr
  have h := curveArea_le_integral_abs_jac2_of_lipschitz (by omega) rfl hgap hGl hD hint hcover
  simpa only [hfd, abs_jac2_conj] using h

/-- **Chen–Li–Zhong, unconditional form.** `56 ζ(3) / π² ≤ μH[2](M)` for an isometric filling
with an injective Lipschitz parametrization, a Nash-type `1`-Lipschitz embedding that is an
infinitesimal isometry along it, and boundary loop a product of squares. -/
theorem clz_hausdorff_bound {N : ℕ} (Φ : IsometricFilling M) {param : E2 → M} {lip : NNReal}
    (hp : LipschitzWith lip param) {dom : Set E2} (hD : MeasurableSet dom)
    (hdom : volume dom ≠ ⊤) (hsurj : param '' dom = univ) (hinj : InjOn param dom)
    {emb : M → EuclideanSpace ℝ (Fin N)} (he : LipschitzWith 1 emb)
    (iso : ∀ᵐ x ∂(volume : Measure E2), ∀ ε > 0, ∀ᶠ y in nhds x,
      dist (param y) (param x) ≤ (1 + ε) * ‖emb (param y) - emb (param x)‖)
    (hrel : TopologicalSurfaceFilling.boundaryClass Φ.ι Φ.isometry_ι.continuous ∈
      TopologicalSurfaceFilling.squares (FundamentalGroup M (Φ.ι 0))) :
    ENNReal.ofReal (56 * (riemannZeta 3).re / Real.pi ^ 2) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (Set.univ : Set M) :=
  embedded_hausdorff_bound hdom hp he iso
    (embCoverage_of_boundary_relation Φ hp hsurj hD hdom hrel)
    (embedded_area_formula hp hD hdom hinj he)

end FourierJordan
