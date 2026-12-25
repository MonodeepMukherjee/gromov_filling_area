/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.HemisphereRigidity
public import GromovFillingArea.IvanovAreaFromPaths
public import GromovFillingArea.IvanovGeodesicFan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The round hemisphere meets the hypotheses of Ivanov's bound, with equality

`IvanovGeodesicFan.two_pi_le_area_of_geodesics` bounds the area of a disk metric below by `2π`,
given the distance functions to boundary points and a fan of shortest paths at a.e. point. This
module gives an example that meets all of its hypotheses at once: the round hemisphere in the
stereographic chart, with great-circle arcs as the shortest paths. Its area is exactly `2π`, so
the hypotheses are consistent and the bound is attained.

The chart `HemisphereRigidity.sphPt` sends `z` to the point `X(z)` of the unit sphere with
horizontal part `c z` and height `c - 1`, where `c = conf z = 2 / (1 + |z|²)`. The closed unit
disk goes to the closed upper hemisphere.

* `norm_sph_sub_sq`: `|X(z) - X(w)|² = conf z · conf w · |z - w|²`, so the chart is conformal
  with factor `conf`, and the frame of the round metric is `frame z = conf z · id`.
* `distTo p z`: the great-circle distance from `X(z)` to the boundary point `p`. It is the
  distance of `Hemisphere.Hemi` (`distTo_eq_dist`), it is `π`-Lipschitz on `ℂ`
  (`lipschitz_distTo`), and it is the circle distance on the boundary (`distTo_bdry`).
* `arc p z T`: the great-circle arc `t ↦ (sin (T - t) X(z) + sin t · p) / sin T` in the chart.
  Along it the distance to `p` drops at unit rate (`dec_arc`), and the distance to any other
  boundary point changes at most at unit rate (`rate_arc`). Its initial velocity `vel p z` has
  length one for the round metric (`unit_vel`).
* `dual_distTo`: the derivative of `distTo p` has dual norm at most one for the round metric.
* `hemisphere_fan`: the arcs to the points `e^{2πi·i/n}` form a `GeodesicFan` at every point of
  the open disk.
* `area_eq`: the area integral of the hemisphere is `2π`.
* `two_pi_attained`: **the hypotheses of `two_pi_le_area_of_geodesics` hold together, with
  equality in its conclusion.** `two_pi_le_hemisphere` applies that theorem to this example.
-/

open Set Filter Topology Complex MeasureTheory Hemisphere HemisphereRigidity
  InnerProductGeometry IvanovPolarChart IvanovFrameOrder IvanovCyclicAssembly
  IvanovGeodesicFan

@[expose] public section

noncomputable section

namespace IvanovHemisphere

/-! ### Points of the sphere -/

/-- The point of `ℝ³` with horizontal part `ξ` and height `η`. -/
def pt (ξ : ℂ) (η : ℝ) : E3 := !₂[ξ.re, ξ.im, η]

theorem inner_pt (ξ ξ' : ℂ) (η η' : ℝ) :
    inner ℝ (pt ξ η) (pt ξ' η') = ξ.re * ξ'.re + ξ.im * ξ'.im + η * η' := by
  simp [inner_E3, pt]

theorem norm_pt {ξ : ℂ} {η : ℝ} (h : ξ.re ^ 2 + ξ.im ^ 2 + η ^ 2 = 1) : ‖pt ξ η‖ = 1 := by
  refine eq_one_of_sq (norm_nonneg _) ?_
  rw [norm_sq_E3]
  simpa [pt] using h

theorem angle_pt {ξ ξ' : ℂ} {η η' : ℝ} (h : ξ.re ^ 2 + ξ.im ^ 2 + η ^ 2 = 1)
    (h' : ξ'.re ^ 2 + ξ'.im ^ 2 + η' ^ 2 = 1) :
    angle (pt ξ η) (pt ξ' η') = Real.arccos (ξ.re * ξ'.re + ξ.im * ξ'.im + η * η') := by
  rw [angle, norm_pt h, norm_pt h', inner_pt, mul_one, div_one]

/-- The distance to `w` is `1`-Lipschitz on the sphere. -/
theorem abs_angle_sub_le (x y w : E3) : |angle x w - angle y w| ≤ angle x y := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [angle_le_angle_add_angle x y w]
  · have := angle_le_angle_add_angle y x w
    rw [angle_comm y x] at this
    linarith

theorem sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem circle_sq {p : ℂ} (hp : ‖p‖ = 1) : p.re ^ 2 + p.im ^ 2 = 1 := by
  rw [← sq_norm_eq, hp, one_pow]

/-! ### The round metric in the stereographic chart -/

/-- Conformal factor of the round metric. -/
def conf (z : ℂ) : ℝ := 2 / (1 + ‖z‖ ^ 2)

theorem conf_pos (z : ℂ) : 0 < conf z := by unfold conf; positivity

theorem conf_ne_zero (z : ℂ) : (conf z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (conf_pos z).ne'

theorem conf_le_two (z : ℂ) : conf z ≤ 2 := by
  rw [conf, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖z‖]

theorem conf_mul (z : ℂ) : conf z * (1 + (z.re ^ 2 + z.im ^ 2)) = 2 := by
  rw [← sq_norm_eq, conf, div_mul_cancel₀ _ (by positivity)]

theorem one_lt_conf {z : ℂ} (hz : ‖z‖ < 1) : 1 < conf z := by
  rw [conf, lt_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg z]

theorem continuous_conf : Continuous conf := by
  unfold conf
  exact Continuous.div₀ (by fun_prop) (by fun_prop) fun z => by positivity

/-- The point `X(z)` of the unit sphere over `z`. -/
def sph (z : ℂ) : E3 := pt ((conf z : ℂ) * z) (conf z - 1)

/-- `sph` is the inverse stereographic projection of `HemisphereRigidity`. -/
theorem sph_eq (z : ℂ) : sph z = sphPt z := by
  have h : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have h1 : conf z * z.re = 2 * z.re / (1 + ‖z‖ ^ 2) := by rw [conf]; ring
  have h2 : conf z * z.im = 2 * z.im / (1 + ‖z‖ ^ 2) := by rw [conf]; ring
  have h3 : conf z - 1 = (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by
    rw [conf]
    field_simp
    ring
  rw [sph, pt, sphPt, Complex.re_ofReal_mul, Complex.im_ofReal_mul, h1, h2, h3]

theorem sph_sq (z : ℂ) :
    ((conf z : ℂ) * z).re ^ 2 + ((conf z : ℂ) * z).im ^ 2 + (conf z - 1) ^ 2 = 1 := by
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination conf z * conf_mul z

theorem norm_sph (z : ℂ) : ‖sph z‖ = 1 := norm_pt (sph_sq z)

/-- **The chart is conformal**, with factor `conf`. -/
theorem norm_sph_sub_sq (z w : ℂ) :
    ‖sph z - sph w‖ ^ 2 = conf z * conf w * ‖z - w‖ ^ 2 := by
  rw [@norm_sub_sq_real, norm_sph, norm_sph, sph, sph, inner_pt, sq_norm_eq]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im]
  linear_combination -conf w * conf_mul z - conf z * conf_mul w

theorem norm_sph_sub_le (z w : ℂ) : ‖sph z - sph w‖ ≤ 2 * ‖z - w‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sph_sub_sq, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [conf_pos z, conf_pos w, conf_le_two z, conf_le_two w]

/-- The frame of the round metric: multiplication by the conformal factor. -/
def frame (z : ℂ) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (conf z) (conf_pos z).ne')

theorem frame_apply (z u : ℂ) : frame z u = (conf z : ℂ) * u := by
  rw [← Complex.real_smul]
  rfl

theorem frame_symm_apply (z u : ℂ) : (frame z).symm u = ((conf z)⁻¹ : ℝ) * u := by
  have hc := conf_ne_zero z
  rw [ContinuousLinearEquiv.symm_apply_eq, frame_apply]
  push_cast
  field_simp

theorem frame_isPositive (z : ℂ) : IsPositive (frame z : ℂ →L[ℝ] ℂ) := by
  intro u hu
  have h : frame z u * (starRingEnd ℂ) u = ((conf z * normSq u : ℝ) : ℂ) := by
    rw [frame_apply, mul_assoc, Complex.mul_conj, Complex.ofReal_mul]
  rw [ContinuousLinearEquiv.coe_coe, h, Complex.ofReal_re]
  exact mul_pos (conf_pos z) (Complex.normSq_pos.2 hu)

theorem detC_frame (z : ℂ) : detC (frame z : ℂ →L[ℝ] ℂ) = conf z ^ 2 := by
  simp only [detC, ContinuousLinearEquiv.coe_coe, frame_apply, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

/-! ### Distance to a boundary point -/

/-- Cosine of the great-circle distance from `X(z)` to the boundary point `p`. -/
def cosTo (p z : ℂ) : ℝ := conf z * (z.re * p.re + z.im * p.im)

/-- Great-circle distance from `X(z)` to the boundary point `p`. -/
def distTo (p z : ℂ) : ℝ := Real.arccos (cosTo p z)

theorem distTo_eq_angle {p : ℂ} (hp : ‖p‖ = 1) (z : ℂ) :
    distTo p z = angle (sph z) (pt p 0) := by
  rw [sph, angle_pt (sph_sq z) (by rw [circle_sq hp]; norm_num), distTo, cosTo,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring_nf

/-- The point of the hemisphere `Hemi` over a point of the closed disk. -/
def hemiPt (z : ℂ) (hz : ‖z‖ ≤ 1) : Hemi := ⟨sphPt z, sphPt_mem hz⟩

/-- On the closed disk, `distTo` is the great-circle distance of `Hemi`, from the point over `z`
to the boundary point at angle `t`. -/
theorem distTo_eq_dist {z : ℂ} (hz : ‖z‖ ≤ 1) (t : ℝ) :
    distTo (Complex.exp (t * I)) z = dist (hemiPt z hz) (ι t) := by
  have h : (ι t).1 = pt (Complex.exp (t * I)) 0 := by
    rw [← toCircle_coe]
    rfl
  rw [distTo_eq_angle (Complex.norm_exp_ofReal_mul_I t), sph_eq, ← h]
  exact (Hemi.dist_def (hemiPt z hz) (ι t)).symm

theorem lipschitz_distTo {p : ℂ} (hp : ‖p‖ = 1) :
    LipschitzWith (Real.toNNReal Real.pi) (distTo p) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ Real.pi_pos.le, dist_eq_norm, distTo_eq_angle hp,
    distTo_eq_angle hp]
  calc |angle (sph z) (pt p 0) - angle (sph w) (pt p 0)| ≤ angle (sph z) (sph w) :=
        abs_angle_sub_le _ _ _
    _ ≤ Real.pi / 2 * ‖sph z - sph w‖ := angle_le_mul_norm_sub (norm_sph z) (norm_sph w)
    _ ≤ Real.pi / 2 * (2 * ‖z - w‖) :=
        mul_le_mul_of_nonneg_left (norm_sph_sub_le z w) (by positivity)
    _ = Real.pi * ‖z - w‖ := by ring

theorem sq_cosTo_lt {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) : cosTo p z ^ 2 < 1 := by
  have h1 := sph_sq z
  have h2 := one_lt_conf hz
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1
  have h4 : cosTo p z ^ 2 = conf z ^ 2 * (z.re ^ 2 + z.im ^ 2) -
      conf z ^ 2 * (z.re * p.im - z.im * p.re) ^ 2 := by
    rw [cosTo]
    linear_combination (conf z ^ 2 * (z.re ^ 2 + z.im ^ 2)) * circle_sq hp
  nlinarith [mul_nonneg (sq_nonneg (conf z)) (sq_nonneg (z.re * p.im - z.im * p.re)),
    mul_pos (sub_pos.2 h2) (sub_pos.2 h2)]

theorem cosTo_mem {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) : cosTo p z ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (sq_cosTo_lt hp hz))

theorem distTo_mem {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) : distTo p z ∈ Ioo 0 Real.pi :=
  ⟨Real.arccos_pos.2 (cosTo_mem hp hz).2, Real.arccos_lt_pi.2 (cosTo_mem hp hz).1⟩

theorem cos_distTo {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) :
    Real.cos (distTo p z) = cosTo p z :=
  Real.cos_arccos (cosTo_mem hp hz).1.le (cosTo_mem hp hz).2.le

theorem sin_distTo_pos {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) :
    0 < Real.sin (distTo p z) :=
  Real.sin_pos_of_pos_of_lt_pi (distTo_mem hp hz).1 (distTo_mem hp hz).2

theorem sq_sin_distTo {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) :
    Real.sin (distTo p z) ^ 2 = 1 - cosTo p z ^ 2 := by
  rw [Real.sin_sq, cos_distTo hp hz]

/-! ### The derivative of the distance -/

theorem hasFDerivAt_dot (p z : ℂ) : HasFDerivAt (fun w : ℂ => w.re * p.re + w.im * p.im)
    (p.re • reCLM + p.im • imCLM) z := by
  have h1 : HasFDerivAt (fun w : ℂ => w.re) reCLM z := reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => w.im) imCLM z := imCLM.hasFDerivAt
  exact (h1.mul_const p.re).add (h2.mul_const p.im)

theorem hasFDerivAt_conf (z : ℂ) : HasFDerivAt conf
    ((-(conf z ^ 2)) • (z.re • reCLM + z.im • imCLM)) z := by
  have hre : HasFDerivAt (fun w : ℂ => w.re) reCLM z := reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ => w.im) imCLM z := imCLM.hasFDerivAt
  have h1 := ((hre.mul hre).add (him.mul him)).const_add 1
  have hne : 1 + (z.re * z.re + z.im * z.im) ≠ 0 := by
    nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  have h2 := ((hasDerivAt_inv hne).comp_hasFDerivAt z h1).const_mul 2
  have he : conf = fun w : ℂ => 2 * (1 + (w.re * w.re + w.im * w.im))⁻¹ := by
    funext w
    rw [conf, sq_norm_eq, div_eq_mul_inv, sq, sq]
  have hz : conf z = 2 * (1 + (z.re * z.re + z.im * z.im))⁻¹ := congrFun he z
  rw [hz, he]
  refine HasFDerivAt.congr_fderiv h2 ?_
  ext u
  simp only [smul_apply, add_apply, reCLM_apply, imCLM_apply, smul_eq_mul]
  field_simp
  ring

/-- The gradient of `cosTo p` is `conf z • (p - cosTo p z • z)`. -/
theorem hasFDerivAt_cosTo (p z : ℂ) : HasFDerivAt (cosTo p)
    (conf z • ((p.re - cosTo p z * z.re) • reCLM + (p.im - cosTo p z * z.im) • imCLM)) z := by
  refine HasFDerivAt.congr_fderiv ((hasFDerivAt_conf z).mul (hasFDerivAt_dot p z)) ?_
  ext u
  simp only [smul_apply, add_apply, reCLM_apply, imCLM_apply, smul_eq_mul, cosTo]
  ring

/-- `|p - cos T · z| = sin T`, where `T` is the distance to `p`. -/
theorem sq_grad {p : ℂ} (hp : ‖p‖ = 1) (z : ℂ) :
    (p.re - cosTo p z * z.re) ^ 2 + (p.im - cosTo p z * z.im) ^ 2 = 1 - cosTo p z ^ 2 := by
  have h : cosTo p z * (1 + (z.re ^ 2 + z.im ^ 2)) = 2 * (z.re * p.re + z.im * p.im) := by
    rw [cosTo]
    linear_combination (z.re * p.re + z.im * p.im) * conf_mul z
  linear_combination circle_sq hp + cosTo p z * h

theorem hasFDerivAt_distTo {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) : HasFDerivAt (distTo p)
    ((-(1 / Real.sin (distTo p z))) • conf z • ((p.re - cosTo p z * z.re) • reCLM +
      (p.im - cosTo p z * z.im) • imCLM)) z := by
  have h := cosTo_mem hp hz
  have := (Real.hasDerivAt_arccos h.1.ne' h.2.ne).comp_hasFDerivAt z (hasFDerivAt_cosTo p z)
  rw [distTo, Real.sin_arccos]
  exact this

/-- Cauchy–Schwarz in the plane. -/
theorem abs_dot_le {a b s : ℝ} (hs : 0 ≤ s) (h : a ^ 2 + b ^ 2 = s ^ 2) (u : ℂ) :
    |a * u.re + b * u.im| ≤ s * ‖u‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_norm_eq, ← h]
  nlinarith [sq_nonneg (a * u.im - b * u.re)]

/-- The derivative of the distance to `p` has dual norm at most one for the round metric. -/
theorem dual_distTo {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) :
    ‖(fderiv ℝ (distTo p) z).comp ((frame z).symm : ℂ →L[ℝ] ℂ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  have hs := sin_distTo_pos hp hz
  have hc := conf_pos z
  have he : ((fderiv ℝ (distTo p) z).comp ((frame z).symm : ℂ →L[ℝ] ℂ)) u =
      -((p.re - cosTo p z * z.re) * u.re + (p.im - cosTo p z * z.im) * u.im) /
        Real.sin (distTo p z) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, frame_symm_apply,
      (hasFDerivAt_distTo hp hz).fderiv]
    simp only [smul_apply, add_apply, reCLM_apply, imCLM_apply, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    field_simp
  rw [he, one_mul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hs, div_le_iff₀' hs]
  exact abs_dot_le hs.le ((sq_grad hp z).trans (sq_sin_distTo hp hz).symm) u

/-! ### Stereographic projection of a point of the sphere -/

/-- The projection of the point `(ξ, η)` of the sphere has `cosTo p` equal to `ξ · p`. -/
theorem cosTo_proj {ξ : ℂ} {η : ℝ} (h : ξ.re ^ 2 + ξ.im ^ 2 + η ^ 2 = 1) (hη : 0 < 1 + η)
    (p : ℂ) : cosTo p (ξ / ((1 + η : ℝ) : ℂ)) = ξ.re * p.re + ξ.im * p.im := by
  have hc : conf (ξ / ((1 + η : ℝ) : ℂ)) = 1 + η := by
    rw [conf, sq_norm_eq, Complex.div_ofReal_re, Complex.div_ofReal_im,
      div_eq_iff (by positivity)]
    field_simp
    linear_combination -h
  rw [cosTo, hc, Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp

/-- The upper hemisphere projects into the closed disk. -/
theorem norm_proj_le {ξ : ℂ} {η : ℝ} (h : ξ.re ^ 2 + ξ.im ^ 2 + η ^ 2 = 1) (hη : 0 ≤ η) :
    ‖ξ / ((1 + η : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    div_le_one (by linarith)]
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [sq_norm_eq]
  nlinarith

/-! ### The great-circle arc -/

/-- Weight of the starting point on a great-circle arc of length `T`. -/
def wt₁ (T t : ℝ) : ℝ := Real.sin (T - t) / Real.sin T

/-- Weight of the end point on a great-circle arc of length `T`. -/
def wt₂ (T t : ℝ) : ℝ := Real.sin t / Real.sin T

/-- Two points of the arc at times `a` and `b` are at angle `a - b`. -/
theorem weights {T : ℝ} (hT : Real.sin T ≠ 0) (a b : ℝ) :
    wt₁ T a * wt₁ T b + (wt₁ T a * wt₂ T b + wt₂ T a * wt₁ T b) * Real.cos T +
      wt₂ T a * wt₂ T b = Real.cos (a - b) := by
  simp only [wt₁, wt₂, Real.sin_sub, Real.cos_sub]
  field_simp
  linear_combination (-(Real.sin a * Real.sin b)) * Real.sin_sq_add_cos_sq T

theorem wt₁_zero {T : ℝ} (hT : Real.sin T ≠ 0) : wt₁ T 0 = 1 := by
  rw [wt₁, sub_zero, div_self hT]

theorem wt₂_zero (T : ℝ) : wt₂ T 0 = 0 := by rw [wt₂, Real.sin_zero, zero_div]

theorem wt₁_self (T : ℝ) : wt₁ T T = 0 := by rw [wt₁, sub_self, Real.sin_zero, zero_div]

theorem wt₂_self {T : ℝ} (hT : Real.sin T ≠ 0) : wt₂ T T = 1 := div_self hT

theorem wt₁_nonneg {T t : ℝ} (h0 : 0 < T) (hπ : T < Real.pi) (ht : t ∈ Icc 0 T) :
    0 ≤ wt₁ T t :=
  div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1]))
    (Real.sin_pos_of_pos_of_lt_pi h0 hπ).le

theorem continuous_wt₁ (T : ℝ) : Continuous (wt₁ T) :=
  (Real.continuous_sin.comp (continuous_const.sub continuous_id)).div_const _

theorem continuous_wt₂ (T : ℝ) : Continuous (wt₂ T) := Real.continuous_sin.div_const _

theorem hasDerivAt_wt₁ (T : ℝ) : HasDerivAt (wt₁ T) (-(Real.cos T / Real.sin T)) 0 := by
  refine ((((hasDerivAt_id' (0 : ℝ)).const_sub T).sin).div_const (Real.sin T)).congr_deriv ?_
  rw [sub_zero]
  ring

theorem hasDerivAt_wt₂ (T : ℝ) : HasDerivAt (wt₂ T) (1 / Real.sin T) 0 := by
  have h := (Real.hasDerivAt_sin 0).div_const (Real.sin T)
  rwa [Real.cos_zero] at h

/-- Horizontal part of the great-circle arc from `X(z)` to `p`. -/
def arcC (p z : ℂ) (T t : ℝ) : ℂ := (wt₁ T t : ℂ) * ((conf z : ℂ) * z) + (wt₂ T t : ℂ) * p

/-- Height of the great-circle arc from `X(z)` to a boundary point. -/
def arcH (z : ℂ) (T t : ℝ) : ℝ := wt₁ T t * (conf z - 1)

/-- The great-circle arc of length `T` from `X(z)` to `p`, in the chart. -/
def arc (p z : ℂ) (T t : ℝ) : ℂ := arcC p z T t / ((1 + arcH z T t : ℝ) : ℂ)

theorem continuous_arcC (p z : ℂ) (T : ℝ) : Continuous (arcC p z T) :=
  ((continuous_ofReal.comp (continuous_wt₁ T)).mul continuous_const).add
    ((continuous_ofReal.comp (continuous_wt₂ T)).mul continuous_const)

theorem continuous_arcH (z : ℂ) (T : ℝ) : Continuous (arcH z T) :=
  (continuous_wt₁ T).mul continuous_const

theorem arcH_nonneg {z : ℂ} (hz : ‖z‖ < 1) {T t : ℝ} (h0 : 0 < T) (hπ : T < Real.pi)
    (ht : t ∈ Icc 0 T) : 0 ≤ arcH z T t :=
  mul_nonneg (wt₁_nonneg h0 hπ ht) (by linarith [one_lt_conf hz])

theorem arc_zero {p z : ℂ} {T : ℝ} (hT : Real.sin T ≠ 0) : arc p z T 0 = z := by
  have hc := conf_ne_zero z
  simp [arc, arcC, arcH, wt₁_zero hT, wt₂_zero, hc]

theorem arc_end {p z : ℂ} {T : ℝ} (hT : Real.sin T ≠ 0) : arc p z T T = p := by
  simp [arc, arcC, arcH, wt₁_self, wt₂_self hT]

section Arc

variable {p z : ℂ} {T : ℝ}

/-- The arc has unit speed on the sphere: times `a` and `b` are at angle `a - b`. -/
theorem arc_inner (hp : ‖p‖ = 1) (hT : Real.sin T ≠ 0) (hc : Real.cos T = cosTo p z)
    (a b : ℝ) :
    (arcC p z T a).re * (arcC p z T b).re + (arcC p z T a).im * (arcC p z T b).im +
      arcH z T a * arcH z T b = Real.cos (a - b) := by
  have h1 := sph_sq z
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1
  rw [← weights hT a b, hc]
  simp only [arcC, arcH, cosTo, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  linear_combination (wt₁ T a * wt₁ T b) * h1 + (wt₂ T a * wt₂ T b) * circle_sq hp

theorem arc_dot (hp : ‖p‖ = 1) (hT : Real.sin T ≠ 0) (hc : Real.cos T = cosTo p z) (t : ℝ) :
    (arcC p z T t).re * p.re + (arcC p z T t).im * p.im = Real.cos (T - t) := by
  rw [← Real.cos_neg, neg_sub, ← arc_inner hp hT hc t T]
  simp [arcC, arcH, wt₁_self, wt₂_self hT]

theorem arc_sphere (hp : ‖p‖ = 1) (hT : Real.sin T ≠ 0) (hc : Real.cos T = cosTo p z)
    (t : ℝ) : (arcC p z T t).re ^ 2 + (arcC p z T t).im ^ 2 + arcH z T t ^ 2 = 1 := by
  have h := arc_inner hp hT hc t t
  rw [sub_self, Real.cos_zero] at h
  linear_combination h

end Arc

/-! ### The arc as a shortest path -/

section Path

variable {p z : ℂ}

theorem continuousOn_arc (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) :
    ContinuousOn (arc p z (distTo p z)) (Icc 0 (distTo p z)) := by
  have hT := distTo_mem hp hz
  refine ContinuousOn.div₀ (continuous_arcC p z _).continuousOn
    (continuous_ofReal.comp (continuous_const.add (continuous_arcH z _))).continuousOn
    fun t ht => Complex.ofReal_ne_zero.2 ?_
  linarith [arcH_nonneg hz hT.1 hT.2 ht]

theorem norm_arc_le (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) {t : ℝ} (ht : t ∈ Icc 0 (distTo p z)) :
    ‖arc p z (distTo p z) t‖ ≤ 1 :=
  norm_proj_le (arc_sphere hp (sin_distTo_pos hp hz).ne' (cos_distTo hp hz) t)
    (arcH_nonneg hz (distTo_mem hp hz).1 (distTo_mem hp hz).2 ht)

/-- The distance to any boundary point along the arc is an angle on the sphere. -/
theorem distTo_arc {q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ < 1) {t : ℝ}
    (ht : t ∈ Icc 0 (distTo p z)) :
    distTo q (arc p z (distTo p z) t) =
      angle (pt (arcC p z (distTo p z) t) (arcH z (distTo p z) t)) (pt q 0) := by
  have h1 := arc_sphere hp (sin_distTo_pos hp hz).ne' (cos_distTo hp hz) t
  have h2 := arcH_nonneg hz (distTo_mem hp hz).1 (distTo_mem hp hz).2 ht
  rw [angle_pt h1 (by rw [circle_sq hq]; norm_num), distTo, arc, cosTo_proj h1 (by linarith),
    mul_zero, add_zero]

/-- The distance to `p` drops at unit rate along the arc towards `p`. -/
theorem dec_arc (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) {t : ℝ} (ht : t ∈ Icc 0 (distTo p z)) :
    distTo p (arc p z (distTo p z) t) = distTo p z - t := by
  have hT := distTo_mem hp hz
  have hs := (sin_distTo_pos hp hz).ne'
  have h1 := arc_sphere hp hs (cos_distTo hp hz) t
  have h2 := arcH_nonneg hz hT.1 hT.2 ht
  rw [distTo, arc, cosTo_proj h1 (by linarith), arc_dot hp hs (cos_distTo hp hz),
    Real.arccos_cos (by linarith [ht.2]) (by linarith [ht.1, hT.2])]

/-- The distance to any boundary point changes at most at unit rate along the arc. -/
theorem rate_arc {q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ < 1) {a b : ℝ}
    (ha : a ∈ Icc 0 (distTo p z)) (hb : b ∈ Icc 0 (distTo p z)) :
    |distTo q (arc p z (distTo p z) a) - distTo q (arc p z (distTo p z) b)| ≤ |a - b| := by
  have hπ := (distTo_mem hp hz).2
  have hs := (sin_distTo_pos hp hz).ne'
  have hc := cos_distTo hp hz
  rw [distTo_arc hp hq hz ha, distTo_arc hp hq hz hb]
  refine (abs_angle_sub_le _ _ _).trans (le_of_eq ?_)
  rw [angle_pt (arc_sphere hp hs hc a) (arc_sphere hp hs hc b), arc_inner hp hs hc]
  exact arccos_cos_eq_abs (abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)

/-- Initial velocity of the arc from `z` to `p`. -/
def vel (p z : ℂ) : ℂ :=
  (((conf z * Real.sin (distTo p z))⁻¹ : ℝ) : ℂ) * (p - (cosTo p z : ℂ) * z)

theorem hasDerivAt_arc (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) :
    HasDerivAt (arc p z (distTo p z)) (vel p z) 0 := by
  have hs' := (sin_distTo_pos hp hz).ne'
  have hs : (Real.sin (distTo p z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs'
  have hc := conf_ne_zero z
  have h1 := hasDerivAt_wt₁ (distTo p z)
  have h2 := hasDerivAt_wt₂ (distTo p z)
  have hN : HasDerivAt (arcC p z (distTo p z)) _ 0 :=
    (h1.ofReal_comp.mul_const ((conf z : ℂ) * z)).add (h2.ofReal_comp.mul_const p)
  have hD : HasDerivAt (fun t => ((1 + arcH z (distTo p z) t : ℝ) : ℂ)) _ 0 :=
    ((h1.mul_const (conf z - 1)).const_add 1).ofReal_comp
  have hD0 : ((1 + arcH z (distTo p z) 0 : ℝ) : ℂ) = conf z := by
    rw [arcH, wt₁_zero hs', one_mul, add_sub_cancel]
  have hN0 : arcC p z (distTo p z) 0 = conf z * z := by
    rw [arcC, wt₁_zero hs', wt₂_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul,
      zero_mul, add_zero]
  refine (hN.fun_div hD (by rw [hD0]; exact hc)).congr_deriv ?_
  rw [hD0, hN0, vel, cos_distTo hp hz]
  push_cast
  field_simp
  ring

/-- The arc has unit speed at the start for the round metric. -/
theorem unit_vel (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) : ‖frame z (vel p z)‖ = 1 := by
  have hs := sin_distTo_pos hp hz
  have hc := conf_ne_zero z
  have h1 : ‖p - (cosTo p z : ℂ) * z‖ = Real.sin (distTo p z) := by
    refine (pow_left_inj₀ (norm_nonneg _) hs.le two_ne_zero).1 ?_
    rw [sq_norm_eq, sq_sin_distTo hp hz, ← sq_grad hp, Complex.sub_re, Complex.sub_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have h2 : frame z (vel p z) =
      (((Real.sin (distTo p z))⁻¹ : ℝ) : ℂ) * (p - (cosTo p z : ℂ) * z) := by
    rw [frame_apply, vel]
    push_cast
    field_simp
  rw [h2, norm_mul, h1, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
    inv_mul_cancel₀ hs.ne']

end Path

/-! ### The fan -/

/-- The boundary point `e^{2πi·i/n}`. -/
def bdry (n i : ℕ) : ℂ := Complex.exp ((((i : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I)

theorem norm_bdry (n i : ℕ) : ‖bdry n i‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- **Great-circle arcs form a fan** at every point of the open disk. -/
theorem hemisphere_fan (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Nonempty (GeodesicFan n (frame z) (fun i => distTo (bdry n i)) z) := by
  have hp := norm_bdry n
  have hs := fun i => (sin_distTo_pos (hp i) hz).ne'
  have hstart : ∀ i < n, arc (bdry n i) z (distTo (bdry n i) z) 0 = z :=
    fun i _ => arc_zero (hs i)
  have hder : ∀ i < n, HasDerivWithinAt (arc (bdry n i) z (distTo (bdry n i) z))
      (vel (bdry n i) z) (Ici 0) 0 := fun i _ => (hasDerivAt_arc (hp i) hz).hasDerivWithinAt
  have hunit : ∀ i < n, ‖frame z (vel (bdry n i) z)‖ = 1 := fun i _ => unit_vel (hp i) hz
  have hdec : ∀ i < n, ∀ t ∈ Icc 0 (distTo (bdry n i) z),
      distTo (bdry n i) (arc (bdry n i) z (distTo (bdry n i) z) t) = distTo (bdry n i) z - t :=
    fun i _ t ht => dec_arc (hp i) hz ht
  have hdual : ∀ i < n, ‖(fderiv ℝ (distTo (bdry n i)) z).comp
      ((frame z).symm : ℂ →L[ℝ] ℂ)‖ ≤ 1 := fun i _ => dual_distTo (hp i) hz
  exact ⟨{
    T := fun i => distTo (bdry n i) z
    γ := fun i => arc (bdry n i) z (distTo (bdry n i) z)
    v := fun i => vel (bdry n i) z
    T_pos := fun i _ => (distTo_mem (hp i) hz).1
    start := hstart
    hasDeriv := hder
    unit := hunit
    dec := hdec
    cont := fun i _ => continuousOn_arc (hp i) hz
    mem_ball := hz
    inside := fun i _ t ht => norm_arc_le (hp i) hz ⟨ht.1, ht.2.le⟩
    finish := fun i _ => arc_end (hs i)
    disjoint := disjoint_of_rate
      (fun i _ => (hasFDerivAt_distTo (hp i) hz).differentiableAt) hstart hder hunit hdec hdual
      fun i _ j _ a ha b hb => rate_arc (hp j) (hp i) hz ha hb
    dual := hdual }⟩

/-! ### Boundary values -/

theorem arccos_cos_eq_cdist (s : ℝ) : Real.arccos (Real.cos s) = IvanovPeriodic.cdist s := by
  have hr := toIcoMod_mem_Ico' Real.two_pi_pos s
  have hs : Real.cos s = Real.cos (toIcoMod Real.two_pi_pos 0 s) := by
    rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 s, zsmul_eq_mul,
      Real.cos_sub_int_mul_two_pi]
  rw [hs, IvanovPeriodic.cdist, IvanovBoundary.circDist, sub_zero, abs_of_nonneg hr.1]
  set r := toIcoMod Real.two_pi_pos 0 s
  rcases le_total r Real.pi with h | h
  · rw [Real.arccos_cos hr.1 h, min_eq_left (by linarith)]
  · rw [← Real.cos_two_pi_sub, Real.arccos_cos (by linarith [hr.2]) (by linarith),
      min_eq_right (by linarith)]

/-- On the boundary, `distTo` is the distance of the circle of length `2π`: the hemisphere has
no shortcuts. -/
theorem distTo_bdry (n i : ℕ) (θ : ℝ) : distTo (bdry n i) (Complex.exp (θ * I)) =
    IvanovPeriodic.cdist (θ - i * (2 * Real.pi / n)) := by
  have hc : conf (Complex.exp (θ * I)) = 1 := by
    rw [conf, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [← arccos_cos_eq_cdist, distTo, cosTo, hc, one_mul, bdry, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_sub]

theorem bdry_last {n : ℕ} (hn : 2 ≤ n) : bdry n n = bdry n 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [bdry, bdry, mul_div_cancel₀ _ hn0]
  simp

/-! ### Area -/

theorem conf_chart {x : ℝ × ℝ} (hx : x.2 ∈ Icc (0 : ℝ) 1) :
    conf (chart x) = 2 / (1 + (1 - x.2) ^ 2) := by
  rw [conf, chart, clamp01_of_mem hx, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem integrable_area : IntegrableOn
    (fun x : ℝ × ℝ => detC (frame (chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2)) IvanovPolar.box := by
  simp only [detC_frame]
  have hc : Continuous fun x : ℝ × ℝ => conf (chart x) ^ 2 * (1 - x.2) :=
    ((continuous_conf.comp lipschitz_chart.continuous).pow 2).mul (by fun_prop)
  exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem integral_radial :
    ∫ r in (0 : ℝ)..1, (2 / (1 + (1 - r) ^ 2)) ^ 2 * (1 - r) = 1 := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => 2 / (1 + (1 - r) ^ 2))
      ((2 / (1 + (1 - r) ^ 2)) ^ 2 * (1 - r)) r := fun r _ => by
    have hne : 1 + (1 - r) ^ 2 ≠ 0 := by positivity
    refine ((hasDerivAt_const r (2 : ℝ)).fun_div
      ((((hasDerivAt_id' r).const_sub 1).fun_pow 2).const_add 1) hne).congr_deriv ?_
    push_cast
    field_simp
    ring
  have hc : Continuous fun r : ℝ => 2 / (1 + (1 - r) ^ 2) :=
    Continuous.div₀ (by fun_prop) (by fun_prop) fun r => by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((hc.pow 2).mul (by fun_prop)).intervalIntegrable _ _)]
  norm_num

/-- **The area of the round hemisphere is `2π`.** -/
theorem area_eq :
    ∫ x in IvanovPolar.box, detC (frame (chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2) = 2 * Real.pi := by
  have h : ∀ θ : ℝ, ∫ r in (0 : ℝ)..1,
      detC (frame (chart (θ, r)) : ℂ →L[ℝ] ℂ) * (1 - (θ, r).2) = 1 := fun θ => by
    refine Eq.trans (intervalIntegral.integral_congr fun r hr => ?_) integral_radial
    rw [uIcc_of_le zero_le_one] at hr
    simp only [detC_frame, conf_chart (x := (θ, r)) hr]
  rw [IvanovPolar.setIntegral_box integrable_area]
  simp only [h, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-! ### The example -/

/-- **The hypotheses of `IvanovGeodesicFan.two_pi_le_area_of_geodesics` hold together, with
equality in its conclusion**, for the round hemisphere. -/
theorem two_pi_attained : ∃ (A : ℂ → (ℂ ≃L[ℝ] ℂ)) (K : NNReal) (f : ℕ → ℕ → ℂ → ℝ),
    (∀ᵐ x ∂(volume.restrict IvanovPolar.box), IsPositive (A (chart x) : ℂ →L[ℝ] ℂ)) ∧
    (∀ n, 2 ≤ n → ∀ i ≤ n, LipschitzWith K (f n i)) ∧
    (∀ n, 2 ≤ n → ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * Real.pi),
      f n i (Complex.exp (θ * I)) = IvanovPeriodic.cdist (θ - i * (2 * Real.pi / n))) ∧
    (∀ n, 2 ≤ n → f n n = f n 0) ∧
    (∀ n, 2 ≤ n → ∀ᵐ x ∂(volume.restrict IvanovPolar.box), x.2 ∈ Ioo (0 : ℝ) 1 →
      Nonempty (GeodesicFan n (A (chart x)) (f n) (chart x))) ∧
    IntegrableOn (fun x : ℝ × ℝ => detC (A (chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2))
      IvanovPolar.box ∧
    ∫ x in IvanovPolar.box, detC (A (chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2) = 2 * Real.pi :=
  ⟨frame, _, fun n i => distTo (bdry n i), .of_forall fun _ => frame_isPositive _,
    fun n _ i _ => lipschitz_distTo (norm_bdry n i), fun n _ i _ θ _ => distTo_bdry n i θ,
    fun _ hn => congrArg distTo (bdry_last hn),
    fun n _ => .of_forall fun _ hx => hemisphere_fan n (IvanovAreaFromPaths.norm_chart_lt hx),
    integrable_area, area_eq⟩

/-- Ivanov's bound applied to the round hemisphere. -/
theorem two_pi_le_hemisphere : 2 * Real.pi ≤
    ∫ x in IvanovPolar.box, detC (frame (chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2) :=
  two_pi_le_area_of_geodesics frame (.of_forall fun _ => frame_isPositive _)
    (fun n i => distTo (bdry n i)) (fun n _ i _ => lipschitz_distTo (norm_bdry n i))
    (fun n _ i _ θ _ => distTo_bdry n i θ) (fun _ hn => congrArg distTo (bdry_last hn))
    (fun n _ => .of_forall fun _ hx => hemisphere_fan n (IvanovAreaFromPaths.norm_chart_lt hx))
    integrable_area

end IvanovHemisphere
