/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.MetricChainRule
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Isothermal coordinates for a rotationally symmetric metric, away from the centre

A rotationally symmetric metric `dr² + f(r)² dφ²` on the unit disk, written in the Cartesian
chart `p = r e^{iφ}`, stretches the radial direction by `1` and the angular direction by
`k = f(r) / r`. Its square root at `p ≠ 0` is the linear map `rotRoot k (p / ‖p‖)`:
in the frame `e = p / ‖p‖`, `u ↦ re u + k · im u · I`.

The radial reparametrization `T w = (R ‖w‖ / ‖w‖) • w` with `R' (s) = f (R s) / s` (the
isothermal radius) makes `Ψ ∘ T` conformal with factor `R' (s)`:

* `hasStrictFDerivAt_radial`: the strict derivative of `T` at `w ≠ 0`.
* `rotRoot_radialDeriv`: `rotRoot k e (T' v) = R' • v`, the pointwise conformality identity.
* `radial_conformal_of_ne_zero`: `Ψ ∘ T` has metric norm `R' (s) ‖v‖` at every `w ≠ 0`.
-/

open Metric Filter Topology Complex ComplexConjugate
open MetricChainRule
open scoped RealInnerProductSpace

@[expose] public section

noncomputable section

namespace RadialIsothermal

variable {M : Type*} [MetricSpace M]

/-- The square root of the rotational metric in the frame `e`: `v ↦ e (re u + k im u I)`,
`u = conj e * v`. -/
def rotRootLin (k : ℝ) (e : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun v := e * (((conj e * v).re : ℂ) + ((k * (conj e * v).im : ℝ) : ℂ) * I)
  map_add' u v := by
    simp only [mul_add, add_re, add_im, ofReal_add, mul_add]
    push_cast; ring
  map_smul' c v := by
    simp only [RingHom.id_apply, Complex.real_smul, mul_left_comm (conj e), re_ofReal_mul,
      im_ofReal_mul, ofReal_mul]
    ring

/-- `rotRootLin` as a continuous linear map. -/
def rotRoot (k : ℝ) (e : ℂ) : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (rotRootLin k e)

theorem rotRoot_apply (k : ℝ) (e v : ℂ) :
    rotRoot k e v = e * (((conj e * v).re : ℂ) + ((k * (conj e * v).im : ℝ) : ℂ) * I) := rfl

/-- **Chain rule for linear metric norms** `v ↦ ‖A v‖`. -/
theorem HasMetricNormAt.comp_clm {Ψ : ℂ → M} {A : ℂ →L[ℝ] ℂ} {T : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ}
    {z : ℂ} (hΨ : HasMetricNormAt Ψ (fun v => ‖A v‖) (T z)) (hT : HasStrictFDerivAt T L z) :
    HasMetricNormAt (Ψ ∘ T) (fun v => ‖A (L v)‖) z :=
  hΨ.comp (norm_nonneg A) (fun u v => by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]; exact A.le_opNorm _) hT

/-- The strict derivative of the norm on `ℂ` away from `0`. -/
theorem hasStrictFDerivAt_norm {w : ℂ} (hw : w ≠ 0) :
    HasStrictFDerivAt (fun w : ℂ => ‖w‖)
      ((1 / (2 * √(‖w‖ ^ 2))) • (2 • innerSL ℝ w)) w := by
  have hs : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have h := (Real.hasStrictDerivAt_sqrt hs).comp_hasStrictFDerivAt w (hasStrictFDerivAt_norm_sq w)
  convert h using 1
  funext x
  simp [Real.sqrt_sq (norm_nonneg x)]

/-- **Strict derivative of the radial map** `T w = (R ‖w‖ / ‖w‖) • w` at `w ≠ 0`. -/
theorem hasStrictFDerivAt_radial {R : ℝ → ℝ} {R' : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hR : HasStrictDerivAt R R' ‖w‖) :
    HasStrictFDerivAt (fun x : ℂ => (R ‖x‖ / ‖x‖) • x)
      ((R ‖w‖ / ‖w‖) • ContinuousLinearMap.id ℝ ℂ +
        (((R' * ‖w‖ - R ‖w‖ * 1) / ‖w‖ ^ 2) •
          ((1 / (2 * √(‖w‖ ^ 2))) • (2 • innerSL ℝ w))).smulRight w) w := by
  have hs : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hg := hR.div (hasStrictDerivAt_id ‖w‖) hs
  have hc := hg.comp_hasStrictFDerivAt w (hasStrictFDerivAt_norm hw)
  exact hc.smul (hasStrictFDerivAt_id w)

/-- The radial derivative in closed form. -/
theorem radialDeriv_apply {R : ℝ → ℝ} {R' : ℝ} {w : ℂ} (hw : w ≠ 0) (v : ℂ) :
    ((R ‖w‖ / ‖w‖) • ContinuousLinearMap.id ℝ ℂ +
        (((R' * ‖w‖ - R ‖w‖ * 1) / ‖w‖ ^ 2) •
          ((1 / (2 * √(‖w‖ ^ 2))) • (2 • innerSL ℝ w))).smulRight w) v =
      ((R ‖w‖ / ‖w‖ : ℝ) : ℂ) * v +
        (((R' * ‖w‖ - R ‖w‖) / ‖w‖ ^ 2 * ((v * conj w).re / ‖w‖) : ℝ) : ℂ) * w := by
  have hs : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [Real.sqrt_sq hs.le]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    Complex.inner, smul_eq_mul, nsmul_eq_mul, Complex.real_smul]
  push_cast
  field_simp

/-- **Pointwise conformality.** With `e = w / ‖w‖`, `k = f(R s)/R s` and
`R' = f (R s) / s`, `s = ‖w‖`, the rotational root kills the anisotropy:
`rotRoot k e (T' v) = R' v`. -/
theorem rotRoot_radialDeriv {R' Rs k : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hk : k * (Rs / ‖w‖) = R') (v : ℂ) :
    rotRoot k (((1 / ‖w‖ : ℝ) : ℂ) * w)
        (((Rs / ‖w‖ : ℝ) : ℂ) * v +
          (((R' * ‖w‖ - Rs) / ‖w‖ ^ 2 * ((v * conj w).re / ‖w‖) : ℝ) : ℂ) * w) =
      (R' : ℂ) * v := by
  have hs : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hs2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  rw [rotRoot_apply]
  apply Complex.ext <;>
  · simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, conj_re, conj_im, I_re,
      I_im, ofReal_mul]
    rw [← hk]
    field_simp
    ring_nf
    rw [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring, ← hs2]
    ring

/-- The radial map. -/
def radialMap (R : ℝ → ℝ) (x : ℂ) : ℂ := (R ‖x‖ / ‖x‖) • x

/-- The rotational metric norm at `p`: `v ↦ ‖rotRoot (f ‖p‖ / ‖p‖) (p / ‖p‖) v‖`. -/
def rotNorm (f : ℝ → ℝ) (p v : ℂ) : ℝ :=
  ‖rotRoot (f ‖p‖ / ‖p‖) (((1 / ‖p‖ : ℝ) : ℂ) * p) v‖

theorem norm_radialMap {R : ℝ → ℝ} {w : ℂ} (hw : w ≠ 0) (hR : 0 < R ‖w‖) :
    ‖radialMap R w‖ = R ‖w‖ := by
  have hs : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [radialMap, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hs)]
  field_simp

theorem frame_radialMap {R : ℝ → ℝ} {w : ℂ} (hw : w ≠ 0) (hR : 0 < R ‖w‖) :
    (((1 / ‖radialMap R w‖ : ℝ) : ℂ) * radialMap R w) = ((1 / ‖w‖ : ℝ) : ℂ) * w := by
  have hs : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [norm_radialMap hw hR, radialMap, Complex.real_smul, ← mul_assoc, ← ofReal_mul]
  congr 2
  field_simp

/-- **Isothermal coordinates away from the centre.** If `Ψ` carries the rotational metric
`dr² + f(r)² dφ²` at `T w` and the radius `R` solves `R' (s) = f (R s) / s` at `s = ‖w‖`, then
`Ψ ∘ T` is conformal at `w` with factor `R' (s)`. -/
theorem radial_conformal_of_ne_zero {Ψ : ℂ → M} {f R : ℝ → ℝ} {R' : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hR : HasStrictDerivAt R R' ‖w‖) (hRpos : 0 < R ‖w‖) (hode : R' = f (R ‖w‖) / ‖w‖)
    (hR' : 0 ≤ R') (hΨ : HasMetricNormAt Ψ (rotNorm f (radialMap R w)) (radialMap R w)) :
    HasMetricNormAt (Ψ ∘ radialMap R) (fun v => R' * ‖v‖) w := by
  have hs : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h := HasMetricNormAt.comp_clm (T := radialMap R) hΨ (hasStrictFDerivAt_radial hw hR)
  refine h.congr fun v => ?_
  have hk : f (R ‖w‖) / R ‖w‖ * (R ‖w‖ / ‖w‖) = R' := by
    rw [hode]; field_simp
  rw [frame_radialMap hw hRpos, norm_radialMap hw hRpos, radialDeriv_apply hw,
    rotRoot_radialDeriv hw hk, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR']

end RadialIsothermal

end
