/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PuCrofton
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Pu's inequality in the stereographic disk chart

`PuCrofton` works in the gnomonic chart `ℂ` of the open upper hemisphere, which is not
conformal. The stereographic chart from the south pole is: it identifies the hemisphere with the
open unit disk `𝔻`, the round metric being `4 |dw|² / (1 + |w|²)²`. The two charts are related
by

`z = toGnomonic w = 2w / (1 - |w|²)`, `w = toDisk z = z / (1 + √(1 + |z|²))`.

A conformal metric `λ(w)² |dw|²` on `𝔻` is the metric `ρ² g_round` with
`ρ(z) = λ(w) (1 + |w|²) / 2` (`gnomonicFactor`). This module transports to the disk chart:

* `abs_det_jac_mul_roundDensity`: the Jacobian identity
  `|det D(toGnomonic)(w)| · roundDensity(toGnomonic w) = 4 / (1 + |w|²)²`;
* `conformalArea_gnomonicFactor`: `conformalArea ρ = ∫_𝔻 λ²`, by the change of variables formula
  `lintegral_image_eq_lintegral_abs_det_fderiv_mul`;
* `hasDerivAt_curve`, `norm_curveDeriv`: the projective line `ℓ(p, φ)` read in the disk chart is
  a `C¹` curve `curve p φ` with `|curve'| = speed p τ · (1 + |curve|²) / 2`, so that
  `λ(curve) · |curve'| = ρ(ℓ) · speed` and `lineLength ρ` is the `λ`-length of `curve`;
* `tendsto_curve_atTop`, `tendsto_curve_atBot`: the ends of `curve p φ` are the antipodal
  boundary points `e^{i(φ ± π/2)}` of the unit circle.
-/

open MeasureTheory Set Real Filter Metric Topology Complex
open scoped ENNReal

@[expose] public section

noncomputable section

namespace StereographicPu

open PuCrofton

/-! ### The two charts -/

/-- Gnomonic coordinate of the stereographic point `w`: `2w / (1 - |w|²)`. -/
def toGnomonic (w : ℂ) : ℂ := (2 / (1 - ‖w‖ ^ 2) : ℝ) • w

/-- Stereographic coordinate of the gnomonic point `z`: `z / (1 + √(1 + |z|²))`. -/
def toDisk (z : ℂ) : ℂ := ((1 + √(1 + ‖z‖ ^ 2))⁻¹ : ℝ) • z

theorem one_le_sqrt (z : ℂ) : 1 ≤ √(1 + ‖z‖ ^ 2) := by
  have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 by nlinarith [sq_nonneg ‖z‖])
  simp

theorem sq_sqrt_one_add (z : ℂ) : √(1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem norm_toDisk (z : ℂ) : ‖toDisk z‖ = ‖z‖ / (1 + √(1 + ‖z‖ ^ 2)) := by
  have hs := one_le_sqrt z
  rw [toDisk, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_eq_div]

theorem norm_toDisk_sq (z : ℂ) :
    ‖toDisk z‖ ^ 2 = (√(1 + ‖z‖ ^ 2) - 1) / (√(1 + ‖z‖ ^ 2) + 1) := by
  have hs := one_le_sqrt z
  have h2 := sq_sqrt_one_add z
  rw [norm_toDisk, div_pow]
  field_simp
  nlinarith [h2]

theorem norm_toDisk_lt_one (z : ℂ) : ‖toDisk z‖ < 1 := by
  have hs := one_le_sqrt z
  have h := norm_toDisk_sq z
  have hlt : ‖toDisk z‖ ^ 2 < 1 := by
    rw [h, div_lt_one (by linarith)]
    linarith
  nlinarith [norm_nonneg (toDisk z)]

theorem toDisk_mem_ball (z : ℂ) : toDisk z ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (norm_toDisk_lt_one z)

/-- `1 + |toDisk z|² = 2s / (s + 1)` with `s = √(1 + |z|²)`. -/
theorem one_add_norm_toDisk_sq (z : ℂ) :
    1 + ‖toDisk z‖ ^ 2 = 2 * √(1 + ‖z‖ ^ 2) / (√(1 + ‖z‖ ^ 2) + 1) := by
  have hs := one_le_sqrt z
  rw [norm_toDisk_sq]
  field_simp
  ring

theorem two_div_one_sub_norm_toDisk_sq (z : ℂ) :
    2 / (1 - ‖toDisk z‖ ^ 2) = 1 + √(1 + ‖z‖ ^ 2) := by
  have hs := one_le_sqrt z
  rw [norm_toDisk_sq]
  field_simp
  ring

theorem toGnomonic_toDisk (z : ℂ) : toGnomonic (toDisk z) = z := by
  have hs := one_le_sqrt z
  rw [toGnomonic, two_div_one_sub_norm_toDisk_sq, toDisk, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

theorem one_sub_norm_sq_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < 1 - ‖w‖ ^ 2 := by
  nlinarith [norm_nonneg w]

theorem norm_toGnomonic {w : ℂ} (hw : ‖w‖ < 1) :
    ‖toGnomonic w‖ = 2 * ‖w‖ / (1 - ‖w‖ ^ 2) := by
  have h := one_sub_norm_sq_pos hw
  rw [toGnomonic, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  ring

theorem one_add_norm_toGnomonic_sq {w : ℂ} (hw : ‖w‖ < 1) :
    1 + ‖toGnomonic w‖ ^ 2 = ((1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2)) ^ 2 := by
  have h := one_sub_norm_sq_pos hw
  rw [norm_toGnomonic hw]
  field_simp
  ring

theorem sqrt_one_add_norm_toGnomonic_sq {w : ℂ} (hw : ‖w‖ < 1) :
    √(1 + ‖toGnomonic w‖ ^ 2) = (1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2) := by
  have h := one_sub_norm_sq_pos hw
  rw [one_add_norm_toGnomonic_sq hw, Real.sqrt_sq (by positivity)]

theorem toDisk_toGnomonic {w : ℂ} (hw : ‖w‖ < 1) : toDisk (toGnomonic w) = w := by
  have h := one_sub_norm_sq_pos hw
  rw [toDisk, sqrt_one_add_norm_toGnomonic_sq hw, toGnomonic, smul_smul]
  have e : (1 + (1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2))⁻¹ * (2 / (1 - ‖w‖ ^ 2)) = 1 := by
    field_simp
    ring
  rw [e, one_smul]

theorem image_toGnomonic : toGnomonic '' ball (0 : ℂ) 1 = univ :=
  eq_univ_of_forall fun z => ⟨toDisk z, toDisk_mem_ball z, toGnomonic_toDisk z⟩

theorem injOn_toGnomonic : InjOn toGnomonic (ball (0 : ℂ) 1) := by
  intro w₁ hw₁ w₂ hw₂ h
  rw [← toDisk_toGnomonic (mem_ball_zero_iff.1 hw₁), h,
    toDisk_toGnomonic (mem_ball_zero_iff.1 hw₂)]

theorem continuous_toDisk : Continuous toDisk := by
  have h : Continuous fun z : ℂ => 1 + √(1 + ‖z‖ ^ 2) :=
    continuous_const.add (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2)))
  exact (h.inv₀ fun z => by have := one_le_sqrt z; positivity).smul continuous_id

/-! ### The Jacobian of `toGnomonic` -/

/-- The derivative of `toGnomonic` at `w`: `v ↦ 2v/(1-|w|²) + 4⟪w, v⟫ w/(1-|w|²)²`. -/
def jac (w : ℂ) : ℂ →L[ℝ] ℂ :=
  (2 / (1 - ‖w‖ ^ 2)) • ContinuousLinearMap.id ℝ ℂ +
    ((2 / (1 - ‖w‖ ^ 2) ^ 2) • (2 • innerSL ℝ w)).smulRight w

theorem hasDerivAt_two_div {t : ℝ} (ht : 1 - t ≠ 0) :
    HasDerivAt (fun t : ℝ => 2 / (1 - t)) (2 / (1 - t) ^ 2) t := by
  have h := (hasDerivAt_const t (2 : ℝ)).div ((hasDerivAt_id' t).const_sub 1) ht
  convert h using 1
  ring

theorem hasFDerivAt_toGnomonic {w : ℂ} (hw : ‖w‖ < 1) : HasFDerivAt toGnomonic (jac w) w := by
  have hn : HasFDerivAt (fun x : ℂ => ‖x‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hc := (hasDerivAt_two_div (one_sub_norm_sq_pos hw).ne').comp_hasFDerivAt w hn
  exact hc.smul (hasFDerivAt_id w)

/-- Determinant of a real-linear endomorphism of `ℂ` in the basis `1, i`. -/
theorem det_eq (f : ℂ →L[ℝ] ℂ) : f.det = (f 1).re * (f I).im - (f I).re * (f 1).im := by
  change LinearMap.det (f : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

theorem jac_apply (w v : ℂ) :
    jac w v = (2 / (1 - ‖w‖ ^ 2) : ℝ) • v +
      (2 / (1 - ‖w‖ ^ 2) ^ 2 * (2 * (v.re * w.re + v.im * w.im)) : ℝ) • w := by
  simp only [jac, add_apply, smul_apply, ContinuousLinearMap.id_apply, real_smul, ofReal_div,
    ofReal_ofNat, ofReal_sub, ofReal_one, ofReal_pow, ContinuousLinearMap.smulRight_apply,
    coe_innerSL_apply, Complex.inner, mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add,
    smul_add, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, ofReal_mul, ofReal_add, add_right_inj,
    mul_eq_mul_right_iff, mul_eq_mul_left_iff, div_eq_zero_iff, OfNat.ofNat_ne_zero, ne_eq,
    not_false_eq_true, pow_eq_zero_iff, false_or]
  left; left; ring

theorem det_jac {w : ℂ} (hw : ‖w‖ < 1) :
    (jac w).det = 4 * (1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2) ^ 3 := by
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h := one_sub_norm_sq_pos hw
  rw [hn] at h ⊢
  rw [det_eq, jac_apply, jac_apply, hn]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

theorem abs_det_jac_mul_roundDensity {w : ℂ} (hw : ‖w‖ < 1) :
    |(jac w).det| * roundDensity (toGnomonic w) = 4 / (1 + ‖w‖ ^ 2) ^ 2 := by
  have h := one_sub_norm_sq_pos hw
  rw [det_jac hw, abs_of_pos (by positivity), roundDensity, lineWeight,
    sqrt_one_add_norm_toGnomonic_sq hw, one_add_norm_toGnomonic_sq hw]
  field_simp

/-! ### Area -/

/-- Conformal factor, relative to the round metric in the gnomonic chart, of the disk metric
`λ² |dw|²`: `ρ(z) = λ(w) (1 + |w|²) / 2` at `w = toDisk z`. -/
def gnomonicFactor (lam : ℂ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (lam (toDisk z) * (1 + ‖toDisk z‖ ^ 2) / 2)

/-- **Area in the disk chart.** The conformal area of `ρ = gnomonicFactor λ` is `∫_𝔻 λ²`. -/
theorem conformalArea_gnomonicFactor (lam : ℂ → ℝ) (hlam : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ lam w) :
    conformalArea (gnomonicFactor lam) =
      ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (lam w ^ 2) := by
  have hball : MeasurableSet (ball (0 : ℂ) 1) := measurableSet_ball
  have hderiv : ∀ w ∈ ball (0 : ℂ) 1, HasFDerivWithinAt toGnomonic (jac w) (ball 0 1) w :=
    fun w hw => (hasFDerivAt_toGnomonic (mem_ball_zero_iff.1 hw)).hasFDerivWithinAt
  rw [conformalArea, ← setLIntegral_univ, ← image_toGnomonic,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hball hderiv injOn_toGnomonic]
  refine setLIntegral_congr_fun hball fun w hw => ?_
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hl := hlam w hw
  simp only [gnomonicFactor, toDisk_toGnomonic hw']
  have hd : 0 ≤ roundDensity (toGnomonic w) := (lineWeight_pos _).le
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  calc |(jac w).det| * ((lam w * (1 + ‖w‖ ^ 2) / 2) ^ 2 * roundDensity (toGnomonic w))
      = (|(jac w).det| * roundDensity (toGnomonic w)) * (lam w * (1 + ‖w‖ ^ 2) / 2) ^ 2 := by
        ring
    _ = lam w ^ 2 := by
        rw [abs_det_jac_mul_roundDensity hw']
        field_simp
        ring

/-! ### Projective lines in the disk chart -/

/-- The projective line `ℓ(p, φ)` read in the stereographic disk chart. -/
def curve (p φ τ : ℝ) : ℂ := toDisk (linePt p φ τ)

/-- `√(1 + p² + τ²)`, the gnomonic radius term along `ℓ(p, φ)`. -/
def lineRad (p τ : ℝ) : ℝ := √(1 + p ^ 2 + τ ^ 2)

theorem lineRad_pos (p τ : ℝ) : 0 < lineRad p τ := Real.sqrt_pos.2 (by positivity)

theorem sq_lineRad (p τ : ℝ) : lineRad p τ ^ 2 = 1 + p ^ 2 + τ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem sqrt_linePt (p φ τ : ℝ) : √(1 + ‖linePt p φ τ‖ ^ 2) = lineRad p τ := by
  rw [one_add_norm_linePt_sq, lineRad]

theorem curve_eq (p φ τ : ℝ) :
    curve p φ τ = ((1 + lineRad p τ)⁻¹ : ℝ) • linePt p φ τ := by
  rw [curve, toDisk, sqrt_linePt]

theorem curve_mem_ball (p φ τ : ℝ) : curve p φ τ ∈ ball (0 : ℂ) 1 := toDisk_mem_ball _

theorem continuous_curve (p φ : ℝ) : Continuous (curve p φ) := by
  have h : Continuous (linePt p φ) := by
    unfold linePt
    fun_prop
  exact continuous_toDisk.comp h

/-- `(1 + |curve|²) / 2 = s / (s + 1)`. -/
theorem one_add_norm_curve_sq (p φ τ : ℝ) :
    (1 + ‖curve p φ τ‖ ^ 2) / 2 = lineRad p τ / (lineRad p τ + 1) := by
  have hs := lineRad_pos p τ
  rw [curve, one_add_norm_toDisk_sq, sqrt_linePt]
  field_simp

theorem hasDerivAt_linePt (p φ τ : ℝ) :
    HasDerivAt (linePt p φ) ((Circle.exp φ : ℂ) * I) τ := by
  have h : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) ((1 : ℝ) : ℂ) τ := (hasDerivAt_id' τ).ofReal_comp
  have h2 := ((h.mul_const I).const_add (p : ℂ)).const_mul (Circle.exp φ : ℂ)
  simp only [Complex.ofReal_one, one_mul] at h2
  exact h2

theorem hasDerivAt_lineRad (p τ : ℝ) : HasDerivAt (lineRad p) (τ / lineRad p τ) τ := by
  have hf : HasDerivAt (fun t : ℝ => 1 + p ^ 2 + t ^ 2) (2 * τ) τ := by
    have h := ((hasDerivAt_id' τ).pow 2).const_add (1 + p ^ 2)
    convert h using 1
    simp
  have h := hf.sqrt (by positivity)
  have e : lineRad p = fun t => √(1 + p ^ 2 + t ^ 2) := rfl
  rw [e]
  convert h using 1
  exact (mul_div_mul_left τ _ two_ne_zero).symm

/-- Velocity of `curve p φ`. -/
def curveDeriv (p φ τ : ℝ) : ℂ :=
  ((1 + lineRad p τ)⁻¹ : ℝ) • ((Circle.exp φ : ℂ) * I) +
    (-(τ / lineRad p τ) / (1 + lineRad p τ) ^ 2 : ℝ) • linePt p φ τ

theorem hasDerivAt_curve (p φ τ : ℝ) : HasDerivAt (curve p φ) (curveDeriv p φ τ) τ := by
  have hs := lineRad_pos p τ
  have hc : HasDerivAt (fun t => (1 + lineRad p t)⁻¹)
      (-(τ / lineRad p τ) / (1 + lineRad p τ) ^ 2) τ :=
    ((hasDerivAt_lineRad p τ).const_add 1).inv (by positivity)
  have h := hc.smul (hasDerivAt_linePt p φ τ)
  have he : curve p φ = fun t => ((1 + lineRad p t)⁻¹ : ℝ) • linePt p φ t :=
    funext (curve_eq p φ)
  rw [he]
  exact h

theorem curveDeriv_eq (p φ τ : ℝ) :
    curveDeriv p φ τ = (Circle.exp φ : ℂ) *
      (((-(τ / lineRad p τ) / (1 + lineRad p τ) ^ 2 * p : ℝ) : ℂ) +
        (((1 + lineRad p τ)⁻¹ + -(τ / lineRad p τ) / (1 + lineRad p τ) ^ 2 * τ : ℝ) : ℂ) * I) := by
  rw [curveDeriv, linePt, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- The algebraic identity behind `norm_curveDeriv`. -/
theorem curve_speed_identity {s p τ : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = 1 + p ^ 2 + τ ^ 2) :
    (-(τ / s) / (1 + s) ^ 2 * p) ^ 2 + ((1 + s)⁻¹ + -(τ / s) / (1 + s) ^ 2 * τ) ^ 2 =
      (√(1 + p ^ 2) / (1 + p ^ 2 + τ ^ 2) * (s / (s + 1))) ^ 2 := by
  have hτ : τ ^ 2 = s ^ 2 - 1 - p ^ 2 := by linarith
  have hs1 : 0 < 1 + s := by linarith
  have e1 : (-(τ / s) / (1 + s) ^ 2 * p) ^ 2 = τ ^ 2 * p ^ 2 / (s ^ 2 * (1 + s) ^ 4) := by
    field_simp
  have e2 : (1 + s)⁻¹ + -(τ / s) / (1 + s) ^ 2 * τ = (1 + s)⁻¹ - τ ^ 2 / (s * (1 + s) ^ 2) := by
    field_simp
    ring_nf
  have e3 : (√(1 + p ^ 2) / (1 + p ^ 2 + τ ^ 2) * (s / (s + 1))) ^ 2 =
      (1 + p ^ 2) / (s ^ 2) ^ 2 * (s / (s + 1)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), ← hs2]
  rw [e1, e2, e3, hτ]
  field_simp
  ring

/-- **Stereographic speed of a projective line.** `|curve'| = speed · (1 + |curve|²) / 2`: the
round speed `speed p τ` of `ℓ(p, φ)` is `2 |curve'| / (1 + |curve|²)`. -/
theorem norm_curveDeriv (p φ τ : ℝ) :
    ‖curveDeriv p φ τ‖ = speed p τ * ((1 + ‖curve p φ τ‖ ^ 2) / 2) := by
  have hs := lineRad_pos p τ
  have hR : 0 ≤ speed p τ * ((1 + ‖curve p φ τ‖ ^ 2) / 2) :=
    mul_nonneg (speed_nonneg p τ) (by positivity)
  rw [curveDeriv_eq, norm_mul, Circle.norm_coe, one_mul, Complex.norm_add_mul_I,
    ← Real.sqrt_sq hR, one_add_norm_curve_sq, speed,
    curve_speed_identity hs (sq_lineRad p τ)]

/-! ### The ends of a projective line -/

theorem curve_sub_eq (p φ τ : ℝ) : curve p φ τ - (Circle.exp φ : ℂ) * I =
    (Circle.exp φ : ℂ) * (((p / (1 + lineRad p τ) : ℝ) : ℂ) +
      ((τ / (1 + lineRad p τ) - 1 : ℝ) : ℂ) * I) := by
  rw [curve_eq, linePt, Complex.real_smul]
  push_cast
  ring

theorem curve_add_eq (p φ τ : ℝ) : curve p φ τ - -((Circle.exp φ : ℂ) * I) =
    (Circle.exp φ : ℂ) * (((p / (1 + lineRad p τ) : ℝ) : ℂ) +
      ((τ / (1 + lineRad p τ) + 1 : ℝ) : ℂ) * I) := by
  rw [curve_eq, linePt, Complex.real_smul]
  push_cast
  ring

theorem norm_re_im_le (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * I‖ ≤ |x| + |y| := by
  have h := Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + (y : ℂ) * I)
  simpa using h

theorem norm_curve_sub_le (p φ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖curve p φ τ - (Circle.exp φ : ℂ) * I‖ ≤ (2 + 2 * |p|) / (1 + τ) := by
  have hs := lineRad_pos p τ
  have hs2 := sq_lineRad p τ
  rw [curve_sub_eq, norm_mul, Circle.norm_coe, one_mul]
  refine (norm_re_im_le _ _).trans ?_
  generalize lineRad p τ = s at hs hs2 ⊢
  have hp := abs_nonneg p
  have hsτ : τ ≤ s := by nlinarith
  have hsp : s ≤ τ + 1 + |p| := by nlinarith [sq_abs p]
  have h1 : 0 < 1 + s := by linarith
  have hneg : τ / (1 + s) - 1 ≤ 0 := by rw [sub_nonpos, div_le_one h1]; linarith
  rw [abs_div, abs_of_pos h1, abs_of_nonpos hneg]
  have e : |p| / (1 + s) + -(τ / (1 + s) - 1) = (|p| + 1 + s - τ) / (1 + s) := by
    field_simp
    ring
  rw [e]
  calc (|p| + 1 + s - τ) / (1 + s) ≤ (2 + 2 * |p|) / (1 + s) :=
        div_le_div_of_nonneg_right (by linarith) h1.le
    _ ≤ (2 + 2 * |p|) / (1 + τ) := by
        apply div_le_div_of_nonneg_left <;> linarith

theorem norm_curve_add_le (p φ : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖curve p φ τ - -((Circle.exp φ : ℂ) * I)‖ ≤ (2 + 2 * |p|) / (1 + -τ) := by
  have hs := lineRad_pos p τ
  have hs2 := sq_lineRad p τ
  rw [curve_add_eq, norm_mul, Circle.norm_coe, one_mul]
  refine (norm_re_im_le _ _).trans ?_
  generalize lineRad p τ = s at hs hs2 ⊢
  have hp := abs_nonneg p
  have hsτ : -τ ≤ s := by nlinarith
  have hsp : s ≤ -τ + 1 + |p| := by nlinarith [sq_abs p]
  have h1 : 0 < 1 + s := by linarith
  have hnn : 0 ≤ τ / (1 + s) + 1 := by
    rw [div_add_one h1.ne']
    exact div_nonneg (by linarith) h1.le
  rw [abs_div, abs_of_pos h1, abs_of_nonneg hnn]
  have e : |p| / (1 + s) + (τ / (1 + s) + 1) = (|p| + 1 + s + τ) / (1 + s) := by
    field_simp
    ring
  rw [e]
  calc (|p| + 1 + s + τ) / (1 + s) ≤ (2 + 2 * |p|) / (1 + s) :=
        div_le_div_of_nonneg_right (by linarith) h1.le
    _ ≤ (2 + 2 * |p|) / (1 + -τ) := by
        apply div_le_div_of_nonneg_left <;> linarith

/-- The forward end of `ℓ(p, φ)` is the boundary point `e^{iφ} i = e^{i(φ + π/2)}`. -/
theorem tendsto_curve_atTop (p φ : ℝ) :
    Tendsto (curve p φ) atTop (𝓝 ((Circle.exp φ : ℂ) * I)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun τ => (2 + 2 * |p|) / (1 + τ))
    (Eventually.of_forall fun τ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with τ hτ
    exact norm_curve_sub_le p φ hτ
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)

/-- The backward end of `ℓ(p, φ)` is the antipodal boundary point `-e^{iφ} i`. -/
theorem tendsto_curve_atBot (p φ : ℝ) :
    Tendsto (curve p φ) atBot (𝓝 (-((Circle.exp φ : ℂ) * I))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun τ => (2 + 2 * |p|) / (1 + -τ))
    (Eventually.of_forall fun τ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_le_atBot 0] with τ hτ
    exact norm_curve_add_le p φ hτ
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_neg_atBot_atTop)

theorem exp_mul_I_eq (φ : ℝ) : (Circle.exp φ : ℂ) * I = Circle.exp (φ + π / 2) := by
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp (π / 2)]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]

theorem neg_exp_mul_I_eq (φ : ℝ) : -((Circle.exp φ : ℂ) * I) = Circle.exp (φ - π / 2) := by
  rw [sub_eq_add_neg, Circle.exp_add, Circle.coe_mul, Circle.coe_exp (-(π / 2))]
  push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  ring

end StereographicPu
