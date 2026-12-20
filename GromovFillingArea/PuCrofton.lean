/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Pu's systolic inequality by integral geometry

Gromov's reduction of the filling area conjecture for disks goes through Pu's inequality on the
real projective plane: glue antipodal boundary points of a filling of the circle of length `2π`
and every non-contractible loop has length at least `π`. This module proves the analytic core
of Pu's inequality, for conformally round metrics, by a **Crofton formula** — a method not used
elsewhere in this project.

## Model

Work in the affine (gnomonic) chart `ℂ` of `RP²`, equivalently of the open upper hemisphere
`z ↦ (re z, im z, 1) / √(1 + |z|²)`. In this chart

* projective lines are the affine lines `ℓ(p, φ) = {e^{iφ}(p + iτ) : τ ∈ ℝ}`; on the hemisphere
  they are exactly the great semicircles joining antipodal boundary points;
* the round speed of `τ ↦ e^{iφ}(p + iτ)` is `speed p τ = √(1+p²) / (1+p²+τ²)`, and every line
  has round length `π`;
* the round area density is `roundDensity z = 1 / ((1+|z|²) √(1+|z|²))`, of total mass `2π`;
* the rotation-invariant measure on lines is `lineWeight p dp dφ`, `lineWeight p = 1/(1+p²)^{3/2}`.

A conformal metric `ρ² g_round` is given by a measurable `ρ : ℂ → ℝ≥0∞`. The `ρ`-length of a line
is `lineLength ρ p φ` and its area is `conformalArea ρ`.

## Results

* `crofton`: `∫_{(0,π]} ∫_ℝ lineWeight p · lineLength ρ p φ dp dφ = π ∫ ρ · roundDensity`.
* `pu_inequality`: if every line has `ρ`-length `≥ L` then `conformalArea ρ ≥ (2/π) L²`.
* `conformal_hemisphere_area_ge_two_pi`: if every great semicircle of the hemisphere has
  `ρ`-length `≥ π` (which holds when antipodal boundary points are at distance `π`), then the
  area is `≥ 2π`. This is the conjecture for fillings conformal to the round hemisphere with the
  standard boundary parametrization, **with no tail-inradius hypothesis** (compare
  `PuFullDiskBound`).
* `lineLength_one`, `conformalArea_one`: the round metric attains equality.
* `conformal_hemisphere_stability`: area `≥ 2π + ∫ (ρ - 1)² dA_round` (quantitative Pu).
* `conformal_hemisphere_rigidity`: area `2π` forces `ρ = 1` a.e. (the round hemisphere is the
  unique minimizer in its conformal class).
* `quasiconformal_hemisphere_area`: a metric of dilatation `≤ K` relative to the round one has
  area `≥ 2π / K` under the same boundary condition.
* `cos_integral_speed`, `linePt_on_great_circle`: sanity checks that `speed` is the round speed
  and lines are great circles, so the model is the round hemisphere.

## Scope

This is the conformal class of the round hemisphere *with the standard boundary
parametrization* (antipodal boundary points of the filling sit at antipodal points of the
equator). By uniformization every Riemannian disk is conformal to the hemisphere, but the
boundary correspondence need not commute with the antipodal map; Gromov's general disk case
glues antipodal points and uniformizes the resulting `RP²`, which needs the uniformization
theorem (not in Mathlib). `pu_inequality` is exactly the analytic step after that
uniformization. The statements are about the real-valued conformal area, like the rest of the
conformal route; turning them into `8 ≤ μH[2]` of a metric space needs the area formula.
-/

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

@[expose] public section

noncomputable section

namespace PuCrofton

/-! ### One-dimensional integrals -/

/-- Density of the rotation-invariant measure on lines: `1 / (1 + p²)^{3/2}`. -/
def lineWeight (p : ℝ) : ℝ := 1 / ((1 + p ^ 2) * √(1 + p ^ 2))

theorem one_le_sqrt_one_add_sq (p : ℝ) : 1 ≤ √(1 + p ^ 2) := by
  have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + p ^ 2 by nlinarith)
  simpa using h

theorem sqrt_one_add_sq_pos (p : ℝ) : 0 < √(1 + p ^ 2) :=
  lt_of_lt_of_le one_pos (one_le_sqrt_one_add_sq p)

theorem lineWeight_pos (p : ℝ) : 0 < lineWeight p := by
  have := sqrt_one_add_sq_pos p
  unfold lineWeight
  positivity

theorem lineWeight_le (p : ℝ) : lineWeight p ≤ (1 + p ^ 2)⁻¹ := by
  have h1 := one_le_sqrt_one_add_sq p
  have h2 : 0 < 1 + p ^ 2 := by positivity
  unfold lineWeight
  rw [← one_div]
  exact one_div_le_one_div_of_le h2 (by nlinarith)

theorem continuous_lineWeight : Continuous lineWeight := by
  unfold lineWeight
  refine continuous_const.div (by fun_prop) (fun p => ?_)
  have := sqrt_one_add_sq_pos p
  positivity

theorem hasDerivAt_sin_arctan (p : ℝ) : HasDerivAt (sin ∘ arctan) (lineWeight p) p := by
  have h := (Real.hasDerivAt_sin (arctan p)).comp p (Real.hasDerivAt_arctan p)
  rw [Real.cos_arctan] at h
  convert h using 1
  rw [lineWeight, one_div_mul_one_div, mul_comm (√(1 + p ^ 2))]

theorem integrable_lineWeight : Integrable lineWeight := by
  refine integrable_inv_one_add_sq.mono' continuous_lineWeight.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (lineWeight_pos p).le]
  exact lineWeight_le p

theorem tendsto_sin_arctan_atTop : Tendsto (sin ∘ arctan) atTop (𝓝 1) := by
  have h := (continuous_sin.tendsto (π / 2)).comp
    (tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atTop).1
  simpa [Real.sin_pi_div_two] using h

theorem tendsto_sin_arctan_atBot : Tendsto (sin ∘ arctan) atBot (𝓝 (-1)) := by
  have h := (continuous_sin.tendsto (-(π / 2))).comp
    (tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atBot).1
  simpa [Real.sin_neg, Real.sin_pi_div_two] using h

/-- `∫ (1 + p²)^{-3/2} dp = 2`. -/
theorem integral_lineWeight : ∫ p, lineWeight p = 2 := by
  rw [integral_of_hasDerivAt_of_tendsto hasDerivAt_sin_arctan integrable_lineWeight
    tendsto_sin_arctan_atBot tendsto_sin_arctan_atTop]
  norm_num

theorem lintegral_lineWeight : ∫⁻ p, ENNReal.ofReal (lineWeight p) = ENNReal.ofReal 2 := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_lineWeight
    (Eventually.of_forall fun p => (lineWeight_pos p).le), integral_lineWeight]

/-- Round speed of the line `τ ↦ e^{iφ}(p + iτ)` in the gnomonic chart. -/
def speed (p τ : ℝ) : ℝ := √(1 + p ^ 2) / (1 + p ^ 2 + τ ^ 2)

theorem speed_nonneg (p τ : ℝ) : 0 ≤ speed p τ := by
  unfold speed
  positivity

theorem speed_eq (p τ : ℝ) :
    speed p τ = (√(1 + p ^ 2))⁻¹ * (1 + ((√(1 + p ^ 2))⁻¹ * τ) ^ 2)⁻¹ := by
  have hc := sqrt_one_add_sq_pos p
  have hc2 : √(1 + p ^ 2) ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  unfold speed
  rw [mul_pow, inv_pow, hc2]
  have : (0:ℝ) < 1 + p ^ 2 := by positivity
  field_simp
  rw [← hc2]; ring

/-- Every line has round length `π`: `∫ √(1+p²) / (1+p²+τ²) dτ = π`. -/
theorem integral_speed (p : ℝ) : ∫ τ, speed p τ = π := by
  have hc := sqrt_one_add_sq_pos p
  simp_rw [speed_eq]
  rw [intervalIntegral.integral_const_mul,
    Measure.integral_comp_inv_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) (√(1 + p ^ 2)),
    integral_univ_inv_one_add_sq, abs_of_pos hc, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hc.ne', one_mul]

theorem integrable_speed (p : ℝ) : Integrable (speed p) := by
  have hc := sqrt_one_add_sq_pos p
  have h := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')).const_mul
    (√(1 + p ^ 2))⁻¹
  refine h.congr (Eventually.of_forall fun τ => ?_)
  simp only [speed_eq]

theorem lintegral_speed (p : ℝ) : ∫⁻ τ, ENNReal.ofReal (speed p τ) = ENNReal.ofReal π := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_speed p)
    (Eventually.of_forall fun τ => speed_nonneg p τ), integral_speed]

/-! ### The angular integral `∫₀^π dψ / (1 + a cos² ψ) = π / √(1 + a)` -/

/-- Antiderivative of `√(1+a) / (1 + a cos² ψ)` on `[0, π]`. -/
def angleAnti (a ψ : ℝ) : ℝ := arccos (√(1 + a) * cos ψ / √(1 + a * cos ψ ^ 2))

theorem continuous_angleAnti {a : ℝ} (ha : 0 ≤ a) : Continuous (angleAnti a) := by
  unfold angleAnti
  refine continuous_arccos.comp (Continuous.div (by fun_prop) (by fun_prop) fun ψ => ?_)
  exact (Real.sqrt_pos.2 (by positivity)).ne'

theorem hasDerivAt_angleAnti {a ψ : ℝ} (ha : 0 ≤ a) (hψ : ψ ∈ Ioo 0 π) :
    HasDerivAt (angleAnti a) (√(1 + a) / (1 + a * cos ψ ^ 2)) ψ := by
  have hS : 0 < sin ψ := sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
  have hSC := sin_sq_add_cos_sq ψ
  have hc : 0 < √(1 + a) := Real.sqrt_pos.2 (by linarith)
  have hc2 : √(1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  have hD : 0 < 1 + a * cos ψ ^ 2 := by positivity
  have hs : 0 < √(1 + a * cos ψ ^ 2) := Real.sqrt_pos.2 hD
  have hs2 : √(1 + a * cos ψ ^ 2) ^ 2 = 1 + a * cos ψ ^ 2 := Real.sq_sqrt hD.le
  have hDd : HasDerivAt (fun x => 1 + a * cos x ^ 2) (-(2 * a * cos ψ * sin ψ)) ψ := by
    have h := (((hasDerivAt_cos ψ).pow 2).const_mul a).const_add 1
    convert h using 1
    push_cast
    ring
  have hsd : HasDerivAt (fun x => √(1 + a * cos x ^ 2))
      (-(a * cos ψ * sin ψ) / √(1 + a * cos ψ ^ 2)) ψ := by
    have h := hDd.sqrt hD.ne'
    convert h using 1
    field_simp
  have hud : HasDerivAt (fun x => √(1 + a) * cos x / √(1 + a * cos x ^ 2))
      (-(√(1 + a) * sin ψ) / (√(1 + a * cos ψ ^ 2) * (1 + a * cos ψ ^ 2))) ψ := by
    have h := ((hasDerivAt_cos ψ).const_mul (√(1 + a))).div hsd hs.ne'
    convert h using 1
    rw [hs2]
    field_simp
    rw [hs2]
    ring_nf
  have h1u : 1 - (√(1 + a) * cos ψ / √(1 + a * cos ψ ^ 2)) ^ 2 =
      (sin ψ / √(1 + a * cos ψ ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, hc2, hs2]
    field_simp
    linear_combination (-1 : ℝ) * hSC
  have hpos : 0 < 1 - (√(1 + a) * cos ψ / √(1 + a * cos ψ ^ 2)) ^ 2 := by
    rw [h1u]
    exact pow_pos (div_pos hS hs) 2
  have hne1 : √(1 + a) * cos ψ / √(1 + a * cos ψ ^ 2) ≠ 1 := by
    intro h
    rw [h] at hpos
    norm_num at hpos
  have hne2 : √(1 + a) * cos ψ / √(1 + a * cos ψ ^ 2) ≠ -1 := by
    intro h
    rw [h] at hpos
    norm_num at hpos
  have h : HasDerivAt (angleAnti a) _ ψ := (Real.hasDerivAt_arccos hne2 hne1).comp ψ hud
  convert h using 1
  rw [h1u, Real.sqrt_sq (div_pos hS hs).le]
  field_simp

/-- `∫₀^π √(1+a) / (1 + a cos² ψ) dψ = π`. -/
theorem integral_sqrt_div_angle {a : ℝ} (ha : 0 ≤ a) :
    ∫ ψ in (0 : ℝ)..π, √(1 + a) / (1 + a * cos ψ ^ 2) = π := by
  have hc : 0 < √(1 + a) := Real.sqrt_pos.2 (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le
    (continuous_angleAnti ha).continuousOn (fun ψ hψ => hasDerivAt_angleAnti ha hψ)]
  · simp only [angleAnti, cos_pi, cos_zero]
    rw [show (1 : ℝ) + a * (-1) ^ 2 = 1 + a by ring, show (1 : ℝ) + a * 1 ^ 2 = 1 + a by ring,
      mul_neg_one, neg_div, div_self hc.ne', mul_one, div_self hc.ne', arccos_neg_one,
      arccos_one, sub_zero]
  · refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.div (by fun_prop) fun ψ => by positivity

/-- `∫₀^π dψ / (1 + a cos² ψ) = π / √(1 + a)` for `a ≥ 0`. -/
theorem integral_one_div_angle {a : ℝ} (ha : 0 ≤ a) :
    ∫ ψ in (0 : ℝ)..π, 1 / (1 + a * cos ψ ^ 2) = π / √(1 + a) := by
  have hc : 0 < √(1 + a) := Real.sqrt_pos.2 (by linarith)
  have h := integral_sqrt_div_angle ha
  have h2 : ∫ ψ in (0 : ℝ)..π, √(1 + a) / (1 + a * cos ψ ^ 2) =
      √(1 + a) * ∫ ψ in (0 : ℝ)..π, 1 / (1 + a * cos ψ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext ψ
    ring
  rw [h2] at h
  rw [eq_div_iff hc.ne', mul_comm, h]

/-- The angular integral is invariant under a phase shift `α`. -/
theorem integral_one_div_angle_sub {a : ℝ} (ha : 0 ≤ a) (α : ℝ) :
    ∫ φ in (0 : ℝ)..π, 1 / (1 + a * cos (φ - α) ^ 2) = π / √(1 + a) := by
  have hper : Function.Periodic (fun ψ : ℝ => 1 / (1 + a * cos ψ ^ 2)) π := by
    intro ψ
    simp only [cos_add_pi, neg_sq]
  rw [intervalIntegral.integral_comp_sub_right (fun ψ => 1 / (1 + a * cos ψ ^ 2)) α]
  have h := hper.intervalIntegral_add_eq (-α) 0
  rw [show (0 : ℝ) - α = -α by ring, show π - α = -α + π by ring, h, zero_add]
  exact integral_one_div_angle ha

/-! ### Lines, lengths and the round area density -/

/-- The point `e^{iφ}(p + iτ)` of the line `ℓ(p, φ)` in the affine chart `ℂ`. -/
def linePt (p φ τ : ℝ) : ℂ := (Circle.exp φ : ℂ) * (p + τ * Complex.I)

theorem linePt_re (p φ τ : ℝ) : (linePt p φ τ).re = p * cos φ - τ * sin φ := by
  simp [linePt, Complex.mul_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

theorem linePt_im (p φ τ : ℝ) : (linePt p φ τ).im = p * sin φ + τ * cos φ := by
  simp [linePt, Complex.mul_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- For fixed `φ`, `(p, τ) ↦ e^{iφ}(p + iτ)` is a rotation, hence preserves Lebesgue measure. -/
theorem measurePreserving_linePt (φ : ℝ) :
    MeasurePreserving (fun q : ℝ × ℝ => linePt q.1 φ q.2) volume volume := by
  have h := (LinearIsometryEquiv.measurePreserving (rotation (Circle.exp φ))).comp
    Complex.volume_preserving_equiv_real_prod.symm
  convert h using 1
  funext q
  simp only [Function.comp_apply, rotation_apply, Complex.measurableEquivRealProd_symm_apply,
    linePt]
  congr 1
  apply Complex.ext <;> simp

/-- The `ρ`-length of the line `ℓ(p, φ)` for the conformal metric `ρ² g_round`. -/
def lineLength (ρ : ℂ → ℝ≥0∞) (p φ : ℝ) : ℝ≥0∞ :=
  ∫⁻ τ, ρ (linePt p φ τ) * ENNReal.ofReal (speed p τ)

/-- Round area density `1 / (1 + |z|²)^{3/2}` of the hemisphere in the affine chart. -/
def roundDensity (z : ℂ) : ℝ := lineWeight ‖z‖

/-- The `ρ`-weighted round mass `∫ ρ dA_round`. -/
def roundMass (ρ : ℂ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ z, ρ z * ENNReal.ofReal (roundDensity z)

/-- Area of the conformal metric `ρ² g_round`. -/
def conformalArea (ρ : ℂ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ z, ρ z ^ 2 * ENNReal.ofReal (roundDensity z)

theorem continuous_roundDensity : Continuous roundDensity :=
  continuous_lineWeight.comp continuous_norm

/-! ### The Crofton formula -/

/-- Crofton kernel at angle `φ`: the line density seen from `z`. -/
def kernAt (φ : ℝ) (z : ℂ) : ℝ :=
  1 / ((1 + (z.re * cos φ + z.im * sin φ) ^ 2) * (1 + z.re ^ 2 + z.im ^ 2))

theorem kernAt_nonneg (φ : ℝ) (z : ℂ) : 0 ≤ kernAt φ z := by
  unfold kernAt
  positivity

theorem continuous_kernAt_uncurry : Continuous fun q : ℝ × ℂ => kernAt q.1 q.2 := by
  unfold kernAt
  exact continuous_const.div (by fun_prop) fun q => by positivity

theorem continuous_kernAt_left (z : ℂ) : Continuous fun φ => kernAt φ z :=
  continuous_kernAt_uncurry.comp (Continuous.prodMk_left z)

theorem continuous_kernAt_right (φ : ℝ) : Continuous (kernAt φ) :=
  continuous_kernAt_uncurry.comp (Continuous.prodMk_right φ)

theorem kernAt_linePt (p φ τ : ℝ) : kernAt φ (linePt p φ τ) = lineWeight p * speed p τ := by
  have hpq : (linePt p φ τ).re * cos φ + (linePt p φ τ).im * sin φ = p := by
    rw [linePt_re, linePt_im]
    linear_combination p * sin_sq_add_cos_sq φ
  have hn : (linePt p φ τ).re ^ 2 + (linePt p φ τ).im ^ 2 = p ^ 2 + τ ^ 2 := by
    rw [linePt_re, linePt_im]
    linear_combination (p ^ 2 + τ ^ 2) * sin_sq_add_cos_sq φ
  have hc := sqrt_one_add_sq_pos p
  unfold kernAt lineWeight speed
  rw [hpq, add_assoc, hn]
  field_simp
  ring

theorem kernAt_eq (φ : ℝ) (z : ℂ) :
    kernAt φ z = (1 + ‖z‖ ^ 2)⁻¹ * (1 / (1 + ‖z‖ ^ 2 * cos (φ - Complex.arg z) ^ 2)) := by
  have hre := Complex.norm_mul_cos_arg z
  have him := Complex.norm_mul_sin_arg z
  have hn : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hlin : z.re * cos φ + z.im * sin φ = ‖z‖ * cos (φ - Complex.arg z) := by
    rw [cos_sub, ← hre, ← him]
    ring
  unfold kernAt
  rw [hlin, add_assoc, hn, mul_pow, one_div, one_div, mul_inv]
  exact mul_comm _ _

/-- Fixed angle: integrating line lengths against `lineWeight` is integrating `ρ` against the
kernel `kernAt φ`. -/
theorem lintegral_lineWeight_mul_lineLength (ρ : ℂ → ℝ≥0∞) (hρ : Measurable ρ) (φ : ℝ) :
    ∫⁻ p, ENNReal.ofReal (lineWeight p) * lineLength ρ p φ =
      ∫⁻ z, ρ z * ENNReal.ofReal (kernAt φ z) := by
  have hmeas : Measurable (fun q : ℝ × ℝ => linePt q.1 φ q.2) :=
    (measurePreserving_linePt φ).measurable
  have hk : Measurable (kernAt φ) := (continuous_kernAt_right φ).measurable
  calc ∫⁻ p, ENNReal.ofReal (lineWeight p) * lineLength ρ p φ
      = ∫⁻ p, ∫⁻ τ, ρ (linePt p φ τ) * ENNReal.ofReal (kernAt φ (linePt p φ τ)) := by
        refine lintegral_congr fun p => ?_
        rw [lineLength, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun τ => ?_
        rw [kernAt_linePt, ENNReal.ofReal_mul (lineWeight_pos p).le]
        ring
    _ = ∫⁻ q : ℝ × ℝ, ρ (linePt q.1 φ q.2) * ENNReal.ofReal (kernAt φ (linePt q.1 φ q.2)) := by
        rw [Measure.volume_eq_prod, lintegral_prod _ ?_]
        exact ((hρ.comp hmeas).mul (ENNReal.measurable_ofReal.comp (hk.comp hmeas))).aemeasurable
    _ = ∫⁻ z, ρ z * ENNReal.ofReal (kernAt φ z) :=
        (measurePreserving_linePt φ).lintegral_comp
          (f := fun z => ρ z * ENNReal.ofReal (kernAt φ z))
          (hρ.mul (ENNReal.measurable_ofReal.comp hk))

/-- Fixed point: the kernel averages over directions to `π · roundDensity`. -/
theorem lintegral_kernAt (z : ℂ) :
    ∫⁻ φ in Ioc 0 π, ENNReal.ofReal (kernAt φ z) = ENNReal.ofReal (π * roundDensity z) := by
  have hint : IntegrableOn (fun φ => kernAt φ z) (Ioc 0 π) :=
    ((continuous_kernAt_left z).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 π)] (fun φ => kernAt φ z) :=
    ae_of_all _ fun φ => kernAt_nonneg φ z
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le pi_pos.le]
  congr 1
  simp_rw [kernAt_eq]
  rw [intervalIntegral.integral_const_mul, integral_one_div_angle_sub (sq_nonneg _),
    roundDensity, lineWeight, one_div, mul_inv]
  ring

/-- **Crofton formula for projective lines.** Integrating the `ρ`-length of lines against the
invariant measure `lineWeight p dp dφ` gives `π` times the round mass of `ρ`. -/
theorem crofton (ρ : ℂ → ℝ≥0∞) (hρ : Measurable ρ) :
    ∫⁻ φ in Ioc 0 π, ∫⁻ p, ENNReal.ofReal (lineWeight p) * lineLength ρ p φ =
      ENNReal.ofReal π * roundMass ρ := by
  have hjoint : Measurable
      (Function.uncurry fun φ (z : ℂ) => ρ z * ENNReal.ofReal (kernAt φ z)) :=
    (hρ.comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp continuous_kernAt_uncurry.measurable)
  calc ∫⁻ φ in Ioc 0 π, ∫⁻ p, ENNReal.ofReal (lineWeight p) * lineLength ρ p φ
      = ∫⁻ φ in Ioc 0 π, ∫⁻ z, ρ z * ENNReal.ofReal (kernAt φ z) :=
        lintegral_congr fun φ => lintegral_lineWeight_mul_lineLength ρ hρ φ
    _ = ∫⁻ z, ∫⁻ φ in Ioc 0 π, ρ z * ENNReal.ofReal (kernAt φ z) :=
        lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ z, ρ z * ENNReal.ofReal (π * roundDensity z) := by
        refine lintegral_congr fun z => ?_
        have hm : Measurable fun φ => ENNReal.ofReal (kernAt φ z) :=
          ENNReal.measurable_ofReal.comp (continuous_kernAt_left z).measurable
        rw [lintegral_const_mul _ hm, lintegral_kernAt]
    _ = ENNReal.ofReal π * roundMass ρ := by
        rw [roundMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        rw [ENNReal.ofReal_mul pi_pos.le]
        ring

/-! ### Pu's inequality -/

/-- Lines of constant `ρ`-length `c` contribute `π · 2c` to the Crofton integral. -/
theorem lintegral_lines_const (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ _φ in Ioc 0 π, ∫⁻ p, ENNReal.ofReal (lineWeight p) * ENNReal.ofReal c =
      ENNReal.ofReal π * ENNReal.ofReal (2 * c) := by
  have hw : Measurable fun p => ENNReal.ofReal (lineWeight p) :=
    ENNReal.measurable_ofReal.comp continuous_lineWeight.measurable
  simp_rw [lintegral_mul_const _ hw, lintegral_lineWeight]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul pi_pos.le]
  congr 1
  ring

/-- Every line has round length `π`. -/
theorem lineLength_one (p φ : ℝ) : lineLength 1 p φ = ENNReal.ofReal π := by
  simp only [lineLength, Pi.one_apply, one_mul]
  exact lintegral_speed p

/-- If every line has `ρ`-length at least `L`, the round mass of `ρ` is at least `2L`. -/
theorem roundMass_ge (ρ : ℂ → ℝ≥0∞) (hρ : Measurable ρ) {L : ℝ} (hL : 0 ≤ L)
    (hlen : ∀ p φ, ENNReal.ofReal L ≤ lineLength ρ p φ) :
    ENNReal.ofReal (2 * L) ≤ roundMass ρ := by
  have hlow : ∫⁻ _φ in Ioc 0 π, ∫⁻ p, ENNReal.ofReal (lineWeight p) * ENNReal.ofReal L ≤
      ∫⁻ φ in Ioc 0 π, ∫⁻ p, ENNReal.ofReal (lineWeight p) * lineLength ρ p φ :=
    lintegral_mono fun φ => lintegral_mono fun p => mul_le_mul_right (hlen p φ) _
  rw [crofton ρ hρ, lintegral_lines_const L hL] at hlow
  exact (ENNReal.mul_le_mul_iff_right (by simp [pi_pos]) ENNReal.ofReal_ne_top).1 hlow

/-- The round hemisphere has total area `2π` in the affine chart. -/
theorem roundMass_one : roundMass 1 = ENNReal.ofReal (2 * π) := by
  have h := crofton 1 measurable_const
  simp_rw [lineLength_one] at h
  rw [lintegral_lines_const π pi_pos.le] at h
  exact ((ENNReal.mul_right_inj (by simp [pi_pos]) ENNReal.ofReal_ne_top).1 h).symm

theorem lintegral_roundDensity : ∫⁻ z, ENNReal.ofReal (roundDensity z) = ENNReal.ofReal (2 * π) :=
  by simpa [roundMass] using roundMass_one

theorem conformalArea_one : conformalArea 1 = ENNReal.ofReal (2 * π) := by
  simpa [conformalArea] using lintegral_roundDensity

/-- Pointwise AM–GM: `2 t ρ ≤ ρ² + t²`. -/
theorem two_mul_le_sq_add_sq (x : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (2 * t) * x ≤ x ^ 2 + ENNReal.ofReal (t ^ 2) := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  · rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x.toReal - t)])

/-- **Pu's systolic inequality (conformal form).** If every projective line has `ρ`-length at
least `L`, the conformal metric `ρ² g_round` on `RP²` (in the affine chart) has area at least
`(2/π) L²`. Equality holds for the round metric (`conformalArea_one`, `lineLength_one`). -/
theorem pu_inequality (ρ : ℂ → ℝ≥0∞) (hρ : Measurable ρ) {L : ℝ} (hL : 0 ≤ L)
    (hlen : ∀ p φ, ENNReal.ofReal L ≤ lineLength ρ p φ) :
    ENNReal.ofReal (2 / π * L ^ 2) ≤ conformalArea ρ := by
  set t := L / π with ht_def
  have ht : 0 ≤ t := div_nonneg hL pi_pos.le
  have hd : Measurable fun z => ENNReal.ofReal (roundDensity z) :=
    ENNReal.measurable_ofReal.comp continuous_roundDensity.measurable
  have hamgm : ENNReal.ofReal (2 * t) * roundMass ρ ≤
      conformalArea ρ + ENNReal.ofReal (t ^ 2) * roundMass 1 := by
    have hA : Measurable fun z => ρ z ^ 2 * ENNReal.ofReal (roundDensity z) :=
      (hρ.pow_const 2).mul hd
    rw [roundMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, conformalArea, roundMass,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hA]
    refine lintegral_mono fun z => ?_
    simp only [Pi.one_apply, one_mul]
    calc ENNReal.ofReal (2 * t) * (ρ z * ENNReal.ofReal (roundDensity z))
        = ENNReal.ofReal (2 * t) * ρ z * ENNReal.ofReal (roundDensity z) := by ring
      _ ≤ (ρ z ^ 2 + ENNReal.ofReal (t ^ 2)) * ENNReal.ofReal (roundDensity z) :=
          mul_le_mul_left (two_mul_le_sq_add_sq (ρ z) ht) _
      _ = _ := by ring
  have hmass := roundMass_ge ρ hρ hL hlen
  rw [roundMass_one] at hamgm
  have hchain : ENNReal.ofReal (2 * t) * ENNReal.ofReal (2 * L) ≤
      conformalArea ρ + ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (2 * π) :=
    (mul_le_mul_right hmass _).trans hamgm
  have e1 : ENNReal.ofReal (2 * t) * ENNReal.ofReal (2 * L) =
      ENNReal.ofReal (2 / π * L ^ 2) + ENNReal.ofReal (2 / π * L ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    congr 1
    rw [ht_def]
    ring
  have e2 : ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (2 * π) = ENNReal.ofReal (2 / π * L ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ht_def]
    field_simp
  rw [e1, e2] at hchain
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hchain

/-- **The filling area conjecture for conformally round hemispheres.** Let `ρ² g_round` be a
conformal metric on the open hemisphere, written in the affine chart, such that every great
semicircle joining antipodal boundary points has `ρ`-length at least `π` (this is the boundary
condition `d(ι θ, ι (θ + π)) = π` of a filling of the circle of length `2π`). Then its area is at
least `2π`, the area of the round hemisphere. No tail or inradius hypothesis is needed. -/
theorem conformal_hemisphere_area_ge_two_pi (ρ : ℂ → ℝ≥0∞) (hρ : Measurable ρ)
    (hlen : ∀ p φ, ENNReal.ofReal π ≤ lineLength ρ p φ) :
    ENNReal.ofReal (2 * π) ≤ conformalArea ρ := by
  have h := pu_inequality ρ hρ pi_pos.le hlen
  rwa [show 2 / π * π ^ 2 = 2 * π by field_simp] at h

/-! ### Stability and rigidity -/

/-- Pointwise: `(r - 1)² + 2ρ ≤ ρ² + 1` with `r = ρ.toReal` (equality when `ρ < ∞`). -/
theorem sq_sub_one_add_two_mul_le (x : ℝ≥0∞) :
    ENNReal.ofReal ((x.toReal - 1) ^ 2) + 2 * x ≤ x ^ 2 + 1 := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  · have hr : 0 ≤ x.toReal := ENNReal.toReal_nonneg
    have h1 : x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
    have e : ENNReal.ofReal ((x.toReal - 1) ^ 2) + 2 * x = x ^ 2 + 1 := by
      calc ENNReal.ofReal ((x.toReal - 1) ^ 2) + 2 * x
          = ENNReal.ofReal ((x.toReal - 1) ^ 2 + 2 * x.toReal) := by
            rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity),
              ENNReal.ofReal_mul (by norm_num), ← h1, ENNReal.ofReal_ofNat]
        _ = ENNReal.ofReal (x.toReal ^ 2 + 1) := by
            congr 1
            ring
        _ = x ^ 2 + 1 := by
            rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_pow hr, ← h1,
              ENNReal.ofReal_one]
    exact e.le

/-- **Quantitative Pu inequality.** Under the hemisphere boundary condition, the area exceeds
`2π` by at least the squared `L²(dA_round)` distance from `ρ` to the round factor `1`. -/
theorem conformal_hemisphere_stability (ρ : ℂ → ℝ≥0∞) (hρ : Measurable ρ)
    (hlen : ∀ p φ, ENNReal.ofReal π ≤ lineLength ρ p φ) :
    ENNReal.ofReal (2 * π) +
        ∫⁻ z, ENNReal.ofReal (((ρ z).toReal - 1) ^ 2) * ENNReal.ofReal (roundDensity z) ≤
      conformalArea ρ := by
  have hd : Measurable fun z => ENNReal.ofReal (roundDensity z) :=
    ENNReal.measurable_ofReal.comp continuous_roundDensity.measurable
  have hS : Measurable fun z =>
      ENNReal.ofReal (((ρ z).toReal - 1) ^ 2) * ENNReal.ofReal (roundDensity z) :=
    (ENNReal.measurable_ofReal.comp ((hρ.ennreal_toReal.sub_const 1).pow_const 2)).mul hd
  have hA : Measurable fun z => ρ z ^ 2 * ENNReal.ofReal (roundDensity z) :=
    (hρ.pow_const 2).mul hd
  set S := ∫⁻ z, ENNReal.ofReal (((ρ z).toReal - 1) ^ 2) * ENNReal.ofReal (roundDensity z)
    with hS_def
  have key : S + 2 * roundMass ρ ≤ conformalArea ρ + roundMass 1 := by
    rw [hS_def, roundMass, ← lintegral_const_mul' 2 _ (by simp), ← lintegral_add_left hS,
      conformalArea, roundMass, ← lintegral_add_left hA]
    refine lintegral_mono fun z => ?_
    simp only [Pi.one_apply, one_mul]
    calc ENNReal.ofReal (((ρ z).toReal - 1) ^ 2) * ENNReal.ofReal (roundDensity z) +
          2 * (ρ z * ENNReal.ofReal (roundDensity z))
        = (ENNReal.ofReal (((ρ z).toReal - 1) ^ 2) + 2 * ρ z) *
            ENNReal.ofReal (roundDensity z) := by ring
      _ ≤ (ρ z ^ 2 + 1) * ENNReal.ofReal (roundDensity z) :=
          mul_le_mul_left (sq_sub_one_add_two_mul_le (ρ z)) _
      _ = ρ z ^ 2 * ENNReal.ofReal (roundDensity z) + ENNReal.ofReal (roundDensity z) := by
          ring
  rw [roundMass_one] at key
  have hmass := roundMass_ge ρ hρ pi_pos.le hlen
  have h2 : (S + ENNReal.ofReal (2 * π)) + ENNReal.ofReal (2 * π) ≤
      conformalArea ρ + ENNReal.ofReal (2 * π) :=
    calc (S + ENNReal.ofReal (2 * π)) + ENNReal.ofReal (2 * π)
        = S + 2 * ENNReal.ofReal (2 * π) := by ring
      _ ≤ S + 2 * roundMass ρ := by gcongr
      _ ≤ _ := key
  rw [add_comm]
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h2

/-- **Rigidity (equality case of Pu's inequality).** Under the hemisphere boundary condition,
area `2π` forces `ρ = 1` almost everywhere: the round hemisphere is the unique minimizer in its
conformal class. -/
theorem conformal_hemisphere_rigidity (ρ : ℂ → ℝ≥0∞) (hρ : Measurable ρ)
    (hlen : ∀ p φ, ENNReal.ofReal π ≤ lineLength ρ p φ)
    (harea : conformalArea ρ ≤ ENNReal.ofReal (2 * π)) : ∀ᵐ z, ρ z = 1 := by
  have hd : Measurable fun z => ENNReal.ofReal (roundDensity z) :=
    ENNReal.measurable_ofReal.comp continuous_roundDensity.measurable
  have hS : Measurable fun z =>
      ENNReal.ofReal (((ρ z).toReal - 1) ^ 2) * ENNReal.ofReal (roundDensity z) :=
    (ENNReal.measurable_ofReal.comp ((hρ.ennreal_toReal.sub_const 1).pow_const 2)).mul hd
  have hst := (conformal_hemisphere_stability ρ hρ hlen).trans harea
  have h0 : ∫⁻ z, ENNReal.ofReal (((ρ z).toReal - 1) ^ 2) *
      ENNReal.ofReal (roundDensity z) = 0 := by
    have h' : ENNReal.ofReal (2 * π) +
        ∫⁻ z, ENNReal.ofReal (((ρ z).toReal - 1) ^ 2) * ENNReal.ofReal (roundDensity z) ≤
        ENNReal.ofReal (2 * π) + 0 := by rwa [add_zero]
    exact le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h') bot_le
  rw [lintegral_eq_zero_iff hS] at h0
  filter_upwards [h0] with z hz
  have hdz : ENNReal.ofReal (roundDensity z) ≠ 0 := by
    simpa [roundDensity] using lineWeight_pos ‖z‖
  have hq : ENNReal.ofReal (((ρ z).toReal - 1) ^ 2) = 0 := by
    simpa [hdz] using hz
  rw [ENNReal.ofReal_eq_zero] at hq
  have hr : (ρ z).toReal = 1 := by nlinarith [sq_nonneg ((ρ z).toReal - 1)]
  have hne : ρ z ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hr
    norm_num at hr
  rw [← ENNReal.ofReal_toReal hne, hr, ENNReal.ofReal_one]

/-! ### The model is the round hemisphere

The gnomonic chart sends `z` to `G z = (re z, im z, 1) / √(1 + |z|²)` on the unit sphere, so the
cosine of the round (great-circle) distance between `G z` and `G w` is `gnomonicCos z w` below.
`cos_integral_speed` shows that integrating `speed` along a line gives exactly this round
distance, so `lineLength 1` is round length and `lineLength ρ` is `ρ`-length. -/

/-- Cosine of the round distance between the gnomonic images of `z` and `w`. -/
def gnomonicCos (z w : ℂ) : ℝ :=
  (1 + z.re * w.re + z.im * w.im) / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2))

/-- The gnomonic image of `ℓ(p, φ)` lies on the great circle with normal `(cos φ, sin φ, -p)`. -/
theorem linePt_on_great_circle (p φ τ : ℝ) :
    (linePt p φ τ).re * cos φ + (linePt p φ τ).im * sin φ - p * 1 = 0 := by
  rw [linePt_re, linePt_im]
  linear_combination p * sin_sq_add_cos_sq φ

theorem hasDerivAt_arctan_div (p τ : ℝ) :
    HasDerivAt (fun x => arctan (x / √(1 + p ^ 2))) (speed p τ) τ := by
  have hc := sqrt_one_add_sq_pos p
  have h := ((hasDerivAt_id' τ).div_const (√(1 + p ^ 2))).arctan
  convert h using 1
  have hc2 : √(1 + p ^ 2) ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  rw [speed]
  set c := √(1 + p ^ 2)
  rw [← hc2]
  field_simp

/-- Round arclength along a line: `∫_{τ₁}^{τ₂} speed = arctan (τ₂ / c) - arctan (τ₁ / c)`. -/
theorem integral_speed_interval (p τ₁ τ₂ : ℝ) :
    ∫ τ in τ₁..τ₂, speed p τ = arctan (τ₂ / √(1 + p ^ 2)) - arctan (τ₁ / √(1 + p ^ 2)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hasDerivAt_arctan_div p τ)
    (integrable_speed p).intervalIntegrable

theorem one_add_norm_linePt_sq (p φ τ : ℝ) : 1 + ‖linePt p φ τ‖ ^ 2 = 1 + p ^ 2 + τ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, linePt_re, linePt_im]
  linear_combination (p ^ 2 + τ ^ 2) * sin_sq_add_cos_sq φ

/-- **`speed` is the round speed.** The `speed`-length of the segment of `ℓ(p, φ)` between
parameters `τ₁` and `τ₂` is the round great-circle distance between their gnomonic images:
its cosine is `gnomonicCos`. -/
theorem cos_integral_speed (p φ τ₁ τ₂ : ℝ) :
    cos (∫ τ in τ₁..τ₂, speed p τ) = gnomonicCos (linePt p φ τ₁) (linePt p φ τ₂) := by
  have hc := sqrt_one_add_sq_pos p
  have hc2 : √(1 + p ^ 2) ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  have hdot : 1 + (linePt p φ τ₁).re * (linePt p φ τ₂).re +
      (linePt p φ τ₁).im * (linePt p φ τ₂).im = 1 + p ^ 2 + τ₁ * τ₂ := by
    rw [linePt_re, linePt_im, linePt_re, linePt_im]
    linear_combination (p ^ 2 + τ₁ * τ₂) * sin_sq_add_cos_sq φ
  have hsq : ∀ τ : ℝ,
      √(1 + (τ / √(1 + p ^ 2)) ^ 2) = √(1 + p ^ 2 + τ ^ 2) / √(1 + p ^ 2) := by
    intro τ
    rw [← Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 1 + p ^ 2), div_pow, hc2]
    congr 1
    field_simp
  have h1 : 0 < √(1 + p ^ 2 + τ₁ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < √(1 + p ^ 2 + τ₂ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [integral_speed_interval, cos_sub, cos_arctan, cos_arctan, sin_arctan, sin_arctan, hsq, hsq,
    gnomonicCos, hdot, one_add_norm_linePt_sq, one_add_norm_linePt_sq]
  set c := √(1 + p ^ 2)
  rw [← hc2]
  field_simp

/-! ### Beyond conformal metrics: bounded dilatation -/

/-- **Quasiconformal filling bound.** Let a metric on the hemisphere have principal stretches
`σmax ≥ σmin` relative to the round metric, so its area density is `σmax σmin dA_round` and every
curve's length is at most its `σmax`-length. If its dilatation is at most `K`
(`σmax ≤ K σmin`) and antipodal boundary points are at distance `≥ π` (so every great semicircle
has `σmax`-length `≥ π`), then its area is at least `2π / K`. `K = 1` is
`conformal_hemisphere_area_ge_two_pi`. -/
theorem quasiconformal_hemisphere_area (σmax σmin : ℂ → ℝ≥0∞) (hmax : Measurable σmax)
    {K : ℝ} (hK : ∀ z, σmax z ≤ ENNReal.ofReal K * σmin z)
    (hlen : ∀ p φ, ENNReal.ofReal π ≤ lineLength σmax p φ) :
    ENNReal.ofReal (2 * π) ≤
      ENNReal.ofReal K * ∫⁻ z, σmax z * σmin z * ENNReal.ofReal (roundDensity z) := by
  refine (conformal_hemisphere_area_ge_two_pi σmax hmax hlen).trans ?_
  rw [conformalArea, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  calc σmax z ^ 2 * ENNReal.ofReal (roundDensity z)
      = σmax z * σmax z * ENNReal.ofReal (roundDensity z) := by ring
    _ ≤ σmax z * (ENNReal.ofReal K * σmin z) * ENNReal.ofReal (roundDensity z) := by
        gcongr
        exact hK z
    _ = ENNReal.ofReal K * (σmax z * σmin z * ENNReal.ofReal (roundDensity z)) := by ring

end PuCrofton
