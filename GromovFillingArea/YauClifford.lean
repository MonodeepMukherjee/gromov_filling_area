/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Yau's first eigenvalue conjecture: the Clifford torus

Yau conjectured that a closed embedded minimal surface in the round `S³` has first Laplace
eigenvalue `2`. This file sets up the eigenvalue of a parametrised torus in `ℝ⁴` and proves the
conjecture's statement for the Clifford torus.

A torus is a doubly `2π`-periodic map `X : Fin 4 → ℝ → ℝ → ℝ`. Its metric `E, F, G` (`gE`, `gF`,
`gG`), area element, Dirichlet energy, `L²` mass and Laplacian are computed from `X`.

* `IsFirstEigenvalue X c`: `c` is the minimum of energy / mass over the `C¹` doubly periodic
  functions with integral zero.
* `IsMinimalInSphere X`: `X` lies in `S³` and `Δ X = -2 X`. By Takahashi's theorem (not formalised
  here) this is minimality in `S³`.
* `poincare_torus`: `∬ f² ≤ ∬ (f_x² + f_y²)` for `C¹` doubly periodic `f` with integral zero.
* `clifford_isFirstEigenvalue`: the first eigenvalue of the Clifford torus is exactly `2`.
-/

open MeasureTheory Set Real intervalIntegral Function

@[expose] public section

noncomputable section

namespace Yau

/-! ### Parametrised tori in `ℝ⁴` -/

/-- Partial derivative in the first variable. -/
def px (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s => f s y) x

/-- Partial derivative in the second variable. -/
def py (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun t => f x t) y

variable (X : Fin 4 → ℝ → ℝ → ℝ)

/-- `E = |X_x|²`. -/
def gE (x y : ℝ) : ℝ := ∑ i, px (X i) x y ^ 2

/-- `F = ⟨X_x, X_y⟩`. -/
def gF (x y : ℝ) : ℝ := ∑ i, px (X i) x y * py (X i) x y

/-- `G = |X_y|²`. -/
def gG (x y : ℝ) : ℝ := ∑ i, py (X i) x y ^ 2

/-- The area element `√(EG - F²)`. -/
def areaDensity (x y : ℝ) : ℝ := √(gE X x y * gG X x y - gF X x y ^ 2)

/-- The integral of `f` over the torus, with respect to area. -/
def surfaceIntegral (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, f x y * areaDensity X x y

/-- `|∇f|²` in the induced metric. -/
def gradSq (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (gG X x y * px f x y ^ 2 - 2 * gF X x y * (px f x y * py f x y) + gE X x y * py f x y ^ 2) /
    areaDensity X x y ^ 2

/-- The Dirichlet energy `∫ |∇f|²`. -/
def energy (f : ℝ → ℝ → ℝ) : ℝ := surfaceIntegral X (gradSq X f)

/-- The mass `∫ f²`. -/
def mass (f : ℝ → ℝ → ℝ) : ℝ := surfaceIntegral X fun x y => f x y ^ 2

/-- The Laplace–Beltrami operator of the induced metric. -/
def laplacian (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (px (fun s t => (gG X s t * px u s t - gF X s t * py u s t) / areaDensity X s t) x y +
    py (fun s t => (gE X s t * py u s t - gF X s t * px u s t) / areaDensity X s t) x y) /
      areaDensity X x y

/-- Test functions: `C¹`, doubly `2π`-periodic, with integral zero over the surface. -/
structure IsTest (f : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 (uncurry f)
  periodic_x : ∀ x y, f (x + 2 * π) y = f x y
  periodic_y : ∀ x y, f x (y + 2 * π) = f x y
  integral_zero : surfaceIntegral X f = 0

/-- `c` is the first nonzero Laplace eigenvalue, by its variational characterisation. -/
def IsFirstEigenvalue (c : ℝ) : Prop :=
  (∀ f, IsTest X f → c * mass X f ≤ energy X f) ∧
    ∃ f, IsTest X f ∧ 0 < mass X f ∧ energy X f = c * mass X f

/-- `X` lies in the unit sphere and `Δ X = -2 X`: minimality in `S³`, by Takahashi's theorem. -/
def IsMinimalInSphere : Prop :=
  (∀ x y, ∑ i, X i x y ^ 2 = 1) ∧ (∀ x y, 0 < areaDensity X x y) ∧
    ∀ i x y, laplacian X (X i) x y = -2 * X i x y

/-! ### Wirtinger's inequality on the circle -/

/-- `(∫ g)² ≤ 2π ∫ g²` on `[0, 2π]`. -/
theorem sq_integral_le {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (0 : ℝ)..2 * π, g x) ^ 2 ≤ 2 * π * ∫ x in (0 : ℝ)..2 * π, g x ^ 2 := by
  set I := ∫ x in (0 : ℝ)..2 * π, g x with hI
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..2 * π, (2 * π * g x - I) ^ 2 :=
    integral_nonneg two_pi_pos.le fun x _ => sq_nonneg _
  have h1 : ∫ x in (0 : ℝ)..2 * π, (2 * π * g x - I) ^ 2 =
      (2 * π) ^ 2 * (∫ x in (0 : ℝ)..2 * π, g x ^ 2) - 2 * π * I ^ 2 := by
    have : ∀ x, (2 * π * g x - I) ^ 2 =
        (2 * π) ^ 2 * g x ^ 2 - 2 * (2 * π) * I * g x + I ^ 2 := fun x => by ring
    simp_rw [this]
    rw [integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hI, smul_eq_mul]
    ring
  rw [h1] at h0
  have := two_pi_pos
  nlinarith [mul_pos this this]

/-- **Wirtinger's inequality** with the mean value kept:
`∫ g² ≤ ∫ g'² + (∫ g)² / 2π` for `C¹` functions with `g 0 = g 2π`. -/
theorem wirtinger_circle {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (hper : g (2 * π) = g 0) :
    ∫ x in (0 : ℝ)..2 * π, g x ^ 2 ≤
      (∫ x in (0 : ℝ)..2 * π, g' x ^ 2) + (∫ x in (0 : ℝ)..2 * π, g x) ^ 2 / (2 * π) := by
  have hpi := two_pi_pos
  have hg : Continuous g := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  let G : ℝ → ℂ := fun x => (g x : ℂ)
  let G' : ℝ → ℂ := fun x => (g' x : ℂ)
  have hGc : Continuous G := by fun_prop
  have hGc' : Continuous G' := by fun_prop
  have mem : ∀ {h : ℝ → ℂ}, Continuous h → MemLp h 2 (volume.restrict (Ioc 0 (2 * π))) :=
    fun {h} hh => by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
        hh.continuousOn
      exact MemLp.of_bound hh.aestronglyMeasurable C
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hC x (Ioc_subset_Icc_self hx))
  have s := hasSum_sq_fourierCoeffOn hpi (mem hGc)
  have s' := hasSum_sq_fourierCoeffOn hpi (mem hGc')
  have hsingle : HasSum (fun n : ℤ => if n = 0 then ‖fourierCoeffOn hpi G 0‖ ^ 2 else 0)
      (‖fourierCoeffOn hpi G 0‖ ^ 2) := hasSum_ite_eq 0 _
  have hle := hasSum_le (fun n : ℤ => ?_) s (s'.add hsingle)
  · have h0 : fourierCoeffOn hpi G 0 = ((2 * π)⁻¹ * ∫ x in (0 : ℝ)..2 * π, g x : ℝ) := by
      rw [fourierCoeffOn_eq_integral]
      simp only [neg_zero, fourier_zero, one_smul, G]
      rw [intervalIntegral.integral_ofReal]
      simp
    rw [h0] at hle
    simp only [G, G', Complex.norm_real, norm_eq_abs, sq_abs, sub_zero, smul_eq_mul] at hle
    have := mul_le_mul_of_nonneg_left hle hpi.le
    field_simp at this ⊢
    linarith
  · by_cases hn : n = 0
    · subst hn
      simp only [ite_true]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · simp only [hn, ite_false, add_zero]
      have h := fourierCoeffOn_of_hasDerivAt (f := G) (f' := G') hpi hn
        (fun x _ => (hd x).ofReal_comp) (hGc'.intervalIntegrable _ _)
      have hG : G (2 * π) - G 0 = 0 := by simp [G, hper]
      rw [hG, mul_zero, zero_sub] at h
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have h2 : ‖fourierCoeffOn hpi G n‖ = ‖fourierCoeffOn hpi G' n‖ / |(n : ℝ)| := by
        rw [h]
        simp only [norm_mul, norm_div, norm_neg, norm_one, Complex.norm_real, Complex.norm_I,
          Complex.norm_intCast, norm_eq_abs, abs_of_pos pi_pos, Complex.norm_ofNat,
          Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, sub_zero]
        have : |(n : ℝ)| ≠ 0 := by positivity
        field_simp
      rw [h2]
      gcongr
      exact div_le_self (norm_nonneg _) hn1

/-! ### Poincaré's inequality on the square torus -/

section Poincare

variable {f : ℝ → ℝ → ℝ}

theorem hasDerivAt_px (hf : ContDiff ℝ 1 (uncurry f)) (x y : ℝ) :
    HasDerivAt (fun s => f s y) (px f x y) x :=
  (((hf.differentiable one_ne_zero).comp (g := uncurry f)
    (differentiable_id.prodMk (differentiable_const y))) x).hasDerivAt

theorem hasDerivAt_py (hf : ContDiff ℝ 1 (uncurry f)) (x y : ℝ) :
    HasDerivAt (fun t => f x t) (py f x y) y :=
  (((hf.differentiable one_ne_zero).comp (g := uncurry f)
    ((differentiable_const x).prodMk differentiable_id)) y).hasDerivAt

theorem continuous_px (hf : ContDiff ℝ 1 (uncurry f)) : Continuous (uncurry (px f)) := by
  have h : uncurry (px f) = fun p => fderiv ℝ (uncurry f) p (1, 0) := by
    ext ⟨x, y⟩
    have h1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact (((hf.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp_hasDerivAt x h1).deriv
  rw [h]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuous_py (hf : ContDiff ℝ 1 (uncurry f)) : Continuous (uncurry (py f)) := by
  have h : uncurry (py f) = fun p => fderiv ℝ (uncurry f) p (0, 1) := by
    ext ⟨x, y⟩
    have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact (((hf.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp_hasDerivAt y h1).deriv
  rw [h]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The inner integral of a continuous function is continuous. -/
theorem continuous_inner {h : ℝ → ℝ → ℝ} (hh : Continuous (uncurry h)) :
    Continuous fun y => ∫ x in (0 : ℝ)..2 * π, h x y :=
  continuous_parametric_intervalIntegral_of_continuous' (f := fun y x => h x y)
    (hh.comp continuous_swap) _ _

/-- Differentiation under the integral sign. -/
theorem hasDerivAt_inner (hf : ContDiff ℝ 1 (uncurry f)) (y : ℝ) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..2 * π, f x t) (∫ x in (0 : ℝ)..2 * π, py f x y) y := by
  have hc := continuous_py hf
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod (isCompact_closedBall y 1)
    |>.exists_bound_of_continuousOn hc.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x => f x t)
    (F' := fun t x => py f x t) (bound := fun _ => C) (Metric.ball_mem_nhds y one_pos)
    (.of_forall fun t => ?_) ?_ ?_ (.of_forall fun x hx t ht => ?_)
    (continuous_const.intervalIntegrable _ _)
    (.of_forall fun x _ t _ => hasDerivAt_py hf x t)).2
  · exact (hf.continuous.comp (by fun_prop : Continuous fun x => (x, t))).aestronglyMeasurable
  · exact (hf.continuous.comp (by fun_prop : Continuous fun x => (x, y))).intervalIntegrable _ _
  · exact (hc.comp (by fun_prop : Continuous fun x => (x, y))).aestronglyMeasurable
  · rw [uIoc_of_le two_pi_pos.le] at hx
    exact hC (x, t) ⟨Ioc_subset_Icc_self hx, Metric.ball_subset_closedBall ht⟩

/-- **Poincaré's inequality on the square torus**, with the sharp constant. -/
theorem poincare_torus (hf : ContDiff ℝ 1 (uncurry f)) (hx : ∀ x y, f (x + 2 * π) y = f x y)
    (hy : ∀ x y, f x (y + 2 * π) = f x y)
    (h0 : ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, f x y = 0) :
    ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, f x y ^ 2 ≤
      ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, (px f x y ^ 2 + py f x y ^ 2) := by
  have hpi := two_pi_pos
  have cx := continuous_px hf
  have cy := continuous_py hf
  have cf := hf.continuous
  have cx2 : Continuous (uncurry fun x y => px f x y ^ 2) := cx.pow 2
  have cy2 : Continuous (uncurry fun x y => py f x y ^ 2) := cy.pow 2
  have cf2 : Continuous (uncurry fun x y => f x y ^ 2) := cf.pow 2
  have slice : ∀ {h : ℝ → ℝ → ℝ}, Continuous (uncurry h) → ∀ y, Continuous fun x => h x y :=
    fun hh y => hh.comp (by fun_prop : Continuous fun x : ℝ => (x, y))
  have ii : ∀ {h : ℝ → ℝ → ℝ}, Continuous (uncurry h) →
      IntervalIntegrable (fun y => ∫ x in (0 : ℝ)..2 * π, h x y) volume 0 (2 * π) :=
    fun hh => (continuous_inner hh).intervalIntegrable _ _
  -- the mean `A` in the first variable
  set A : ℝ → ℝ := fun y => ∫ x in (0 : ℝ)..2 * π, f x y with hA
  have cA : Continuous A := continuous_inner cf
  have cA' : Continuous fun y => ∫ x in (0 : ℝ)..2 * π, py f x y := continuous_inner cy
  have step1 : ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, f x y ^ 2 ≤
      (∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, px f x y ^ 2) +
        (∫ y in (0 : ℝ)..2 * π, A y ^ 2) / (2 * π) := by
    have cA2 : Continuous fun y => A y ^ 2 / (2 * π) := (cA.pow 2).div_const _
    rw [← intervalIntegral.integral_div, ← integral_add (ii cx2) (cA2.intervalIntegrable _ _)]
    refine integral_mono_on hpi.le (ii cf2)
      (((continuous_inner cx2).add cA2).intervalIntegrable _ _) fun y _ => ?_
    exact wirtinger_circle (fun x => hasDerivAt_px hf x y) (slice cx y) (by simpa using hx 0 y)
  have step2 : ∫ y in (0 : ℝ)..2 * π, A y ^ 2 ≤
      ∫ y in (0 : ℝ)..2 * π, (∫ x in (0 : ℝ)..2 * π, py f x y) ^ 2 := by
    have := wirtinger_circle (g := A) (hasDerivAt_inner hf) cA'
      (by simp only [hA]; congr 1; ext x; simpa using hy x 0)
    rw [show ∫ y in (0 : ℝ)..2 * π, A y = 0 from h0] at this
    simpa using this
  have step3 : ∫ y in (0 : ℝ)..2 * π, (∫ x in (0 : ℝ)..2 * π, py f x y) ^ 2 ≤
      2 * π * ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, py f x y ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on hpi.le ((cA'.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_inner cy2)).intervalIntegrable _ _)
      fun y _ => sq_integral_le (slice cy y)
  have split : ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, (px f x y ^ 2 + py f x y ^ 2) =
      (∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, px f x y ^ 2) +
        ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, py f x y ^ 2 := by
    rw [← integral_add (ii cx2) (ii cy2)]
    congr 1; ext y
    exact integral_add ((slice cx2 y).intervalIntegrable _ _)
      ((slice cy2 y).intervalIntegrable _ _)
  rw [split]
  have : (∫ y in (0 : ℝ)..2 * π, A y ^ 2) / (2 * π) ≤
      ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, py f x y ^ 2 := by
    rw [div_le_iff₀ hpi]; linarith
  linarith

end Poincare

/-! ### The Clifford torus -/

/-- The Clifford torus `(cos x, sin x, cos y, sin y) / √2`. -/
def clifford : Fin 4 → ℝ → ℝ → ℝ :=
  ![fun x _ => cos x / √2, fun x _ => sin x / √2, fun _ y => cos y / √2, fun _ y => sin y / √2]

theorem clifford_px (x y : ℝ) :
    (fun i => px (clifford i) x y) = ![-sin x / √2, cos x / √2, 0, 0] := by
  ext i; fin_cases i <;> simp [clifford, px]

theorem clifford_py (x y : ℝ) :
    (fun i => py (clifford i) x y) = ![0, 0, -sin y / √2, cos y / √2] := by
  ext i; fin_cases i <;> simp [clifford, py]

theorem clifford_gE (x y : ℝ) : gE clifford x y = 1 / 2 := by
  have h := congrFun (clifford_px x y)
  simp only [gE, h, Fin.sum_univ_four]
  simp [div_pow]
  linarith [sin_sq_add_cos_sq x]

theorem clifford_gF (x y : ℝ) : gF clifford x y = 0 := by
  have h := congrFun (clifford_px x y)
  have h' := congrFun (clifford_py x y)
  simp only [gF, h, h', Fin.sum_univ_four]
  simp

theorem clifford_gG (x y : ℝ) : gG clifford x y = 1 / 2 := by
  have h := congrFun (clifford_py x y)
  simp only [gG, h, Fin.sum_univ_four]
  simp [div_pow]
  linarith [sin_sq_add_cos_sq y]

theorem clifford_areaDensity (x y : ℝ) : areaDensity clifford x y = 1 / 2 := by
  rw [areaDensity, clifford_gE, clifford_gF, clifford_gG]
  rw [show (1 / 2 * (1 / 2) - 0 ^ 2 : ℝ) = (1 / 2) ^ 2 by norm_num]
  exact sqrt_sq (by norm_num)

theorem clifford_surfaceIntegral (f : ℝ → ℝ → ℝ) : surfaceIntegral clifford f =
    (∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, f x y) / 2 := by
  simp only [surfaceIntegral, clifford_areaDensity, intervalIntegral.integral_mul_const]
  ring

theorem clifford_energy (f : ℝ → ℝ → ℝ) : energy clifford f =
    ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, (px f x y ^ 2 + py f x y ^ 2) := by
  have : gradSq clifford f = fun x y => 2 * (px f x y ^ 2 + py f x y ^ 2) := by
    ext x y
    rw [gradSq, clifford_gE, clifford_gF, clifford_gG, clifford_areaDensity]
    ring
  rw [energy, this, clifford_surfaceIntegral]
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- The Clifford torus lies in `S³` and its coordinates satisfy `Δ X = -2 X`. -/
theorem clifford_isMinimalInSphere : IsMinimalInSphere clifford := by
  refine ⟨fun x y => ?_, fun x y => by rw [clifford_areaDensity]; norm_num, fun i x y => ?_⟩
  · simp [Fin.sum_univ_four, clifford, div_pow]
    linarith [sin_sq_add_cos_sq x, sin_sq_add_cos_sq y]
  · have h1 : ∀ s t, px (clifford i) s t = ![-sin s / √2, cos s / √2, 0, 0] i :=
      fun s t => congrFun (clifford_px s t) i
    have h2 : ∀ s t, py (clifford i) s t = ![0, 0, -sin t / √2, cos t / √2] i :=
      fun s t => congrFun (clifford_py s t) i
    simp only [laplacian, clifford_gE, clifford_gF, clifford_gG, clifford_areaDensity, h1, h2]
    fin_cases i <;> simp [px, py, clifford] <;> ring

/-- The Clifford torus is embedded: distinct points of the torus have distinct images. -/
theorem clifford_embedded {x y x' y' : ℝ} (h : ∀ i, clifford i x y = clifford i x' y') :
    (x : Angle) = x' ∧ (y : Angle) = y' := by
  have h2 : √2 ≠ 0 := by positivity
  have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3
  simp only [clifford, Matrix.cons_val, div_left_inj₀ h2] at e0 e1 e2 e3
  exact ⟨Angle.cos_sin_inj e0 e1, Angle.cos_sin_inj e2 e3⟩

/-- **Yau's conjecture holds for the Clifford torus:** its first eigenvalue is exactly `2`. -/
theorem clifford_isFirstEigenvalue : IsFirstEigenvalue clifford 2 := by
  refine ⟨fun f hf => ?_, fun x _ => cos x, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h0 := hf.integral_zero
    rw [clifford_surfaceIntegral, div_eq_zero_iff, or_iff_left two_ne_zero] at h0
    rw [mass, clifford_surfaceIntegral, clifford_energy, mul_div_cancel₀ _ two_ne_zero]
    exact poincare_torus hf.contDiff hf.periodic_x hf.periodic_y h0
  · exact contDiff_cos.comp contDiff_fst
  · intro x _; exact cos_add_two_pi x
  · intro _ _; rfl
  · rw [clifford_surfaceIntegral]; simp
  · rw [mass, clifford_surfaceIntegral]
    simp only [integral_cos_sq, intervalIntegral.integral_const, sin_two_pi, sin_zero, sub_zero,
      mul_zero, zero_add, smul_eq_mul]
    positivity
  · rw [mass, clifford_surfaceIntegral, clifford_energy]
    simp only [px, py, deriv_const, Real.deriv_cos, neg_sq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, integral_cos_sq,
      integral_sin_sq, intervalIntegral.integral_const]
    simp
    ring

end Yau
