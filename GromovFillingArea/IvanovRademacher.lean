/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovPolarChart
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Rademacher through the polar chart (route F, M5)

A Lipschitz function `f : ℂ → ℝ` (such as a distance function `d(p, ·)` of a Riemannian disk,
read in the unit-disk model) is differentiable at `chart x` for a.e. `x` of the polar box.

Rademacher (`LipschitzWith.ae_differentiableAt`) gives differentiability off a null set `N` of
the disk; the point is that `chart⁻¹ N` is null in the box. On the open box
`(0, 2π) × (0, 1)` the chart is `polarCoord.symm ((1, 0) + L x)` with `L (θ, r) = (-r, θ)`,
injective with Jacobian `1 - r ≠ 0`, so the change of variables formula
(`lintegral_image_eq_lintegral_abs_det_fderiv_mul`) pulls null sets back to null sets.

* `injOn_polarCoord_symm`: polar coordinates are injective on `(0, ∞) × (0, 2π)`.
* `ae_not_mem_preimage`: `G⁻¹ N` is null in the open box when `N` is null.
* `ae_differentiableAt_chart`: **a.e. on `box`, `f` is differentiable at `chart x`.**
* `ae_differentiableAt_chart_family`: the same for finitely many `fᵢ` at once.
-/

open Real Set MeasureTheory Filter Topology Complex IvanovPolarChart

@[expose] public section

noncomputable section

namespace IvanovRademacher

/-- Polar coordinates are injective on `(0, ∞) × (0, 2π)`. -/
theorem injOn_polarCoord_symm :
    InjOn polarCoord.symm (Ioi (0 : ℝ) ×ˢ Ioo 0 (2 * π)) := by
  rintro ⟨r, a⟩ ⟨hr, ha⟩ ⟨s, b⟩ ⟨hs, hb⟩ h
  simp only [mem_Ioi] at hr hs
  simp only [mem_Ioo] at ha hb
  have h1 : r * Real.cos a = s * Real.cos b := congrArg Prod.fst h
  have h2 : r * Real.sin a = s * Real.sin b := congrArg Prod.snd h
  have hrs : r = s := by
    have hsq : r ^ 2 = s ^ 2 := by
      have e1 : (r * Real.cos a) ^ 2 = (s * Real.cos b) ^ 2 := by rw [h1]
      have e2 : (r * Real.sin a) ^ 2 = (s * Real.sin b) ^ 2 := by rw [h2]
      nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
    nlinarith [sq_nonneg (r - s), sq_nonneg (r + s)]
  subst hrs
  have hc : Real.cos a = Real.cos b := mul_left_cancel₀ hr.ne' h1
  have hsn : Real.sin a = Real.sin b := mul_left_cancel₀ hr.ne' h2
  have he : Complex.exp (a * I) = Complex.exp (b * I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos,
      ← ofReal_sin, hc, hsn]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have him : a = b + k * (2 * π) := by simpa using congrArg Complex.im hk
  have hk0 : k = 0 := by
    have hlt : (k : ℝ) * (2 * π) < 2 * π := by linarith
    have hgt : -(2 * π) < (k : ℝ) * (2 * π) := by linarith
    have h1' : (k : ℝ) < 1 := by nlinarith [pi_pos]
    have h2' : (-1 : ℝ) < k := by nlinarith [pi_pos]
    have : k < 1 := by exact_mod_cast h1'
    have : -1 < k := by exact_mod_cast h2'
    omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at him
  rw [him]

/-- The linear part `(θ, r) ↦ (-r, θ)` of the polar chart. -/
def Ll : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (-x.2, x.1)
  invFun y := (y.2, -y.1)
  map_add' a b := by ext <;> simp; ring
  map_smul' c a := by ext <;> simp
  left_inv x := by simp
  right_inv y := by simp

/-- `Ll` as a continuous linear equivalence. -/
def L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := Ll.toContinuousLinearEquiv

theorem L_apply (x : ℝ × ℝ) : L x = (-x.2, x.1) := rfl

/-- The polar chart in real coordinates. -/
def G (x : ℝ × ℝ) : ℝ × ℝ := polarCoord.symm ((1, 0) + L x)

theorem G_apply (x : ℝ × ℝ) : G x = polarCoord.symm (1 - x.2, x.1) := by
  simp [G, L_apply, sub_eq_add_neg]

/-- The open box. -/
def obox : Set (ℝ × ℝ) := Ioo 0 (2 * π) ×ˢ Ioo 0 1

theorem chart_eq_G {x : ℝ × ℝ} (hx : x ∈ obox) :
    chart x = measurableEquivRealProd.symm (G x) := by
  rw [G_apply, measurableEquivRealProd_symm_polarCoord_symm_apply,
    Complex.polarCoord_symm_apply, chart,
    clamp01_of_mem ⟨hx.2.1.le, hx.2.2.le⟩]
  push_cast
  rw [Complex.exp_mul_I]

theorem hasFDerivAt_G (x : ℝ × ℝ) :
    HasFDerivAt G ((fderivPolarCoordSymm ((1, 0) + L x)).comp (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
      x :=
  (hasFDerivAt_polarCoord_symm _).comp x ((L.hasFDerivAt).const_add _)

theorem det_G_eq (x : ℝ × ℝ) :
    ((fderivPolarCoordSymm ((1, 0) + L x)).comp
      (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))).det =
      (1 - x.2) * LinearMap.det ((L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
  have hc : ((fderivPolarCoordSymm ((1, 0) + L x)).comp
      (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))).det =
      LinearMap.det (((fderivPolarCoordSymm ((1, 0) + L x)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ∘ₗ
        ((L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) := rfl
  rw [hc, LinearMap.det_comp]
  have := det_fderivPolarCoordSymm ((1, 0) + L x)
  rw [ContinuousLinearMap.det] at this
  rw [this, L_apply]
  simp [sub_eq_add_neg]

theorem det_L_ne :
    LinearMap.det ((L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ≠ 0 :=
  (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero

theorem injOn_G : InjOn G obox := by
  intro x hx y hy h
  have hmem : ∀ z ∈ obox, (1 - z.2, z.1) ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 (2 * π) :=
    fun z hz => ⟨by simp only [mem_Ioi]; linarith [hz.2.2], hz.1⟩
  rw [G_apply, G_apply] at h
  have := injOn_polarCoord_symm (hmem x hx) (hmem y hy) h
  simp only [Prod.mk.injEq] at this
  exact Prod.ext this.2 (by linarith [this.1])

/-- `G` pulls null sets back to null sets on the open box. -/
theorem ae_not_mem_preimage {N : Set (ℝ × ℝ)} (hN : volume N = 0) :
    ∀ᵐ x ∂(volume.restrict obox), G x ∉ N := by
  set M := toMeasurable volume N
  have hM : volume M = 0 := by rw [measure_toMeasurable]; exact hN
  have hmeas : MeasurableSet obox := measurableSet_Ioo.prod measurableSet_Ioo
  have himg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmeas
    (fun x _ => (hasFDerivAt_G x).hasFDerivWithinAt) injOn_G (M.indicator 1)
  have hzero : ∫⁻ x in G '' obox, M.indicator 1 x = 0 := by
    refine le_antisymm ?_ (by positivity)
    calc ∫⁻ x in G '' obox, M.indicator 1 x ≤ ∫⁻ x, M.indicator 1 x :=
          setLIntegral_le_lintegral _ _
      _ = volume M := by
          rw [lintegral_indicator (measurableSet_toMeasurable _ _), Pi.one_def,
            setLIntegral_const, one_mul]
      _ = 0 := hM
  rw [hzero] at himg
  simp_rw [det_G_eq] at himg
  have hGm : Measurable G := (continuous_polarCoord_symm.comp
    (continuous_const.add L.continuous)).measurable
  have hfm : Measurable fun x : ℝ × ℝ =>
      ENNReal.ofReal |(1 - x.2) * LinearMap.det
        ((L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| *
      M.indicator 1 (G x) := by
    refine Measurable.mul ?_ ?_
    · exact ENNReal.measurable_ofReal.comp
        ((continuous_abs.comp ((continuous_const.sub continuous_snd).mul
          continuous_const)).measurable)
    · exact (measurable_one.indicator (measurableSet_toMeasurable _ _)).comp hGm
  have hae := (lintegral_eq_zero_iff hfm).1 himg.symm
  filter_upwards [hae, ae_restrict_mem hmeas] with x h hx hxN
  have h1 : M.indicator (1 : ℝ × ℝ → ENNReal) (G x) = 1 :=
    indicator_of_mem (subset_toMeasurable _ _ hxN) _
  simp only [Pi.zero_apply, h1, mul_one, ENNReal.ofReal_eq_zero] at h
  have hpos : 0 < |(1 - x.2) * LinearMap.det
      ((L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| :=
    abs_pos.2 (mul_ne_zero (by linarith [hx.2.2]) det_L_ne)
  linarith

/-- `box` and the open box agree up to a null set. -/
theorem box_ae_eq : (IvanovPolar.box : Set (ℝ × ℝ)) =ᵐ[volume] obox := by
  have h1 : (Icc 0 (2 * π) : Set ℝ) =ᵐ[volume] Ioo 0 (2 * π) := Ioo_ae_eq_Icc.symm
  have h2 : (Icc 0 1 : Set ℝ) =ᵐ[volume] Ioo 0 1 := Ioo_ae_eq_Icc.symm
  exact Measure.set_prod_ae_eq h1 h2

/-- **Rademacher through the chart.** A Lipschitz `f : ℂ → ℝ` is differentiable at `chart x`
for a.e. `x` in the polar box. -/
theorem ae_differentiableAt_chart {f : ℂ → ℝ} {K : NNReal} (hf : LipschitzWith K f) :
    ∀ᵐ x ∂(volume.restrict IvanovPolar.box), DifferentiableAt ℝ f (chart x) := by
  have hR : ∀ᵐ z ∂(volume : Measure ℂ), DifferentiableAt ℝ f z := hf.ae_differentiableAt
  set N : Set ℂ := {z | ¬DifferentiableAt ℝ f z}
  have hN : volume N = 0 := ae_iff.1 hR
  have hN' : volume (measurableEquivRealProd.symm ⁻¹' N) = 0 := by
    rw [(volume_preserving_equiv_real_prod.symm).measure_preimage_equiv]
    exact hN
  rw [Measure.restrict_congr_set box_ae_eq]
  filter_upwards [ae_not_mem_preimage hN', ae_restrict_mem
    (measurableSet_Ioo.prod measurableSet_Ioo)] with x hx hmem
  rw [chart_eq_G hmem]
  by_contra hd
  exact hx hd

/-- Finitely many Lipschitz functions are simultaneously differentiable. -/
theorem ae_differentiableAt_chart_family {n : ℕ} {f : ℕ → ℂ → ℝ} {K : NNReal}
    (hf : ∀ i ≤ n, LipschitzWith K (f i)) :
    ∀ᵐ x ∂(volume.restrict IvanovPolar.box), ∀ i ≤ n, DifferentiableAt ℝ (f i) (chart x) := by
  have : ∀ i ∈ Finset.range (n + 1),
      ∀ᵐ x ∂(volume.restrict IvanovPolar.box), DifferentiableAt ℝ (f i) (chart x) :=
    fun i hi => ae_differentiableAt_chart (hf i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  filter_upwards [(Finset.eventually_all _).2 this] with x hx i hi
  exact hx i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

end IvanovRademacher

end
