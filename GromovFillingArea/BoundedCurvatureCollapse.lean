/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.LinearCombination

/-!
# Collapse with bounded curvature, for fillings of the circle

Cheeger and Gromov study metrics whose injectivity radius tends to `0` while the curvature stays
bounded. On a surface the collapsing directions are circles round thin handles. This file holds the
quantitative steps of a study of such handles in fillings of the circle of length `2π`.

* `area_ge_of_curvature_ge`: Gauss-Bonnet with curvature at least `-lam` prices the genus.
  `two_pi_le_area_of_curvature_ge` is the case where the price is already `2π`.
* `neck_*`: a neck of constant curvature `-κ²` and waist radius `a` that replaces two caps of
  angular radius `ρ` on the unit sphere. `handle_cost_eq` gives its exact cost in area,
  `handle_cost_neg_iff` the break-even waist, `neck_radial_contracts` the estimate showing that
  the neck makes no shortcut between two points of one mouth.
* `sq_loop_ge_*`: a short loop lowers the genus or cuts off a bubble, so a near-minimal filling
  has none.

Gauss-Bonnet, the surgery inequality and the isoperimetric inequality of Bol and Fiala enter as
hypotheses on real numbers or integrals. Surfaces are not modelled here.
-/

open Real MeasureTheory

@[expose] public section

noncomputable section

namespace BoundedCurvatureCollapse

/-! ### The price of genus under a lower curvature bound -/

/-- If `K ≥ -lam` and Gauss-Bonnet holds for genus `g` with one boundary circle of total geodesic
curvature `k`, then `lam * Area ≥ 2π(2g - 1) + k`. For a filling without shortcuts `k ≤ 0`. -/
theorem area_ge_of_curvature_ge {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsFiniteMeasure μ] {K : M → ℝ} (hK : Integrable K μ) {lam k : ℝ} {g : ℕ}
    (hlam : ∀ᵐ x ∂μ, -lam ≤ K x)
    (gaussBonnet : ∫ x, K x ∂μ + k = 2 * π * (1 - 2 * g)) :
    2 * π * (2 * g - 1) + k ≤ lam * μ.real Set.univ := by
  have h := integral_mono_ae (integrable_const (-lam)) hK hlam
  rw [integral_const, smul_eq_mul] at h
  linarith

/-- A filling of genus `g` whose curvature is at least `-(2g - 1) - k / 2π` has area at least
`2π`. For geodesic boundary the condition reads `K ≥ -(2g - 1)`. -/
theorem two_pi_le_area_of_curvature_ge {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsFiniteMeasure μ] {K : M → ℝ} (hK : Integrable K μ) {lam k : ℝ} {g : ℕ} (h0 : 0 < lam)
    (hlam : ∀ᵐ x ∂μ, -lam ≤ K x)
    (gaussBonnet : ∫ x, K x ∂μ + k = 2 * π * (1 - 2 * g))
    (hsmall : 2 * π * lam ≤ 2 * π * (2 * g - 1) + k) :
    2 * π ≤ μ.real Set.univ := by
  have h := area_ge_of_curvature_ge μ hK hlam gaussBonnet
  exact le_of_mul_le_mul_left (by linarith) h0

/-! ### Necks of constant negative curvature -/

/-- Radius (circumference over `2π`) of the neck at distance `t` from its waist. -/
def neck (κ a t : ℝ) : ℝ := a * cosh (κ * t)

theorem hasDerivAt_neck (κ a t : ℝ) : HasDerivAt (neck κ a) (a * κ * sinh (κ * t)) t := by
  have h := (((hasDerivAt_id t).const_mul κ).cosh).const_mul a
  exact h.congr_deriv (by simp only [id]; ring)

/-- The Jacobi equation `f'' = κ² f`: the neck has curvature exactly `-κ²`. -/
theorem neck_jacobi (κ a t : ℝ) :
    HasDerivAt (fun s => a * κ * sinh (κ * s)) (κ ^ 2 * neck κ a t) t := by
  have h := (((hasDerivAt_id t).const_mul κ).sinh).const_mul (a * κ)
  exact h.congr_deriv (by simp only [id, neck]; ring)

/-- Area of a neck of half length `T`. -/
theorem integral_neck {κ : ℝ} (hκ : κ ≠ 0) (a T : ℝ) :
    ∫ t in (-T)..T, 2 * π * neck κ a t = 4 * π * a * sinh (κ * T) / κ := by
  have hd : ∀ t ∈ Set.uIcc (-T) T,
      HasDerivAt (fun s => 2 * π * a / κ * sinh (κ * s)) (2 * π * neck κ a t) t := by
    intro t _
    have h := (((hasDerivAt_id t).const_mul κ).sinh).const_mul (2 * π * a / κ)
    exact h.congr_deriv (by simp only [id, neck]; field_simp)
  have hc : Continuous fun t => 2 * π * neck κ a t := by unfold neck; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
    mul_neg, sinh_neg]
  ring

/-- `C¹` matching with the unit sphere at angular radius `ρ` fixes the curvature of the neck. -/
theorem neck_curvature {κ a T ρ : ℝ} (hr : neck κ a T = sin ρ)
    (hs : a * κ * sinh (κ * T) = cos ρ) :
    κ ^ 2 * (sin ρ ^ 2 - a ^ 2) = cos ρ ^ 2 := by
  rw [← hr, ← hs, neck]
  linear_combination (κ ^ 2 * a ^ 2) * cosh_sq (κ * T)

/-- The change of area when two caps of angular radius `ρ` are replaced by a neck. -/
def handleCost (κ a T ρ : ℝ) : ℝ :=
  (∫ t in (-T)..T, 2 * π * neck κ a t) - 2 * (2 * π * (1 - cos ρ))

/-- **Exact cost of a handle**: `4π (1 - cos ρ - a²) / cos ρ`. -/
theorem handle_cost_eq {κ a T ρ : ℝ} (hκ : κ ≠ 0) (hc : 0 < cos ρ) (hr : neck κ a T = sin ρ)
    (hs : a * κ * sinh (κ * T) = cos ρ) :
    handleCost κ a T ρ = 4 * π * (1 - cos ρ - a ^ 2) / cos ρ := by
  have h1 := neck_curvature hr hs
  have h2 : 4 * π * a * sinh (κ * T) / κ = 4 * π * (sin ρ ^ 2 - a ^ 2) / cos ρ := by
    rw [div_eq_div_iff hκ hc.ne']
    have h3 : κ * (a * sinh (κ * T) * cos ρ - (sin ρ ^ 2 - a ^ 2) * κ) = 0 := by
      linear_combination cos ρ * hs - h1
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hκ
    · linear_combination 4 * π * h
  rw [handleCost, integral_neck hκ, h2, sin_sq]
  field_simp
  ring

/-- A handle saves area exactly when its waist is wider than `√(1 - cos ρ)`. In particular
collapsing handles, `a → 0`, always cost area. -/
theorem handle_cost_neg_iff {κ a T ρ : ℝ} (hκ : κ ≠ 0) (hc : 0 < cos ρ)
    (hr : neck κ a T = sin ρ) (hs : a * κ * sinh (κ * T) = cos ρ) :
    handleCost κ a T ρ < 0 ↔ 1 - cos ρ < a ^ 2 := by
  rw [handle_cost_eq hκ hc hr hs, div_lt_iff₀ hc, zero_mul]
  constructor <;> intro h <;> nlinarith [pi_pos]

/-- The cost never goes below `-ℓ² / π`, with `ℓ = 2πa` the waist: the surgery floor. -/
theorem surgery_floor_le_handle_cost {κ a T ρ : ℝ} (hκ : κ ≠ 0) (hc : 0 < cos ρ)
    (hr : neck κ a T = sin ρ) (hs : a * κ * sinh (κ * T) = cos ρ) (ha : a ^ 2 ≤ 1) :
    -(2 * π * a) ^ 2 / π ≤ handleCost κ a T ρ := by
  rw [handle_cost_eq hκ hc hr hs, div_le_div_iff₀ pi_pos hc]
  have h : 0 ≤ 4 * π ^ 2 * ((1 - cos ρ) * (1 - a ^ 2)) := by
    have := cos_le_one ρ
    exact mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  nlinarith [h]

/-- Sending the circle of radius `f` in the neck to the circle of the same length in the spherical
cap does not stretch: `f'² ≤ 1 - f²`, where `√(1 - f²)` is the rate of the cap. So a path through
the neck that returns to its own mouth is no shorter than the arc across the cap. -/
theorem neck_radial_contracts {κ a T ρ t : ℝ} (hr : neck κ a T = sin ρ)
    (hs : a * κ * sinh (κ * T) = cos ρ) (ht : cosh (κ * t) ≤ cosh (κ * T)) :
    (a * κ * sinh (κ * t)) ^ 2 ≤ 1 - neck κ a t ^ 2 := by
  have h1 : cosh (κ * t) ^ 2 ≤ cosh (κ * T) ^ 2 :=
    pow_le_pow_left₀ (cosh_pos _).le ht 2
  have h2 : (a * κ * sinh (κ * T)) ^ 2 + neck κ a T ^ 2 = 1 := by
    rw [hr, hs]; linarith [sin_sq_add_cos_sq ρ]
  have h3 : 0 ≤ (a ^ 2 * κ ^ 2 + a ^ 2) * (cosh (κ * T) ^ 2 - cosh (κ * t) ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have key : ∀ x, (a * κ * sinh x) ^ 2 + (a * cosh x) ^ 2 =
      (a ^ 2 * κ ^ 2 + a ^ 2) * cosh x ^ 2 - a ^ 2 * κ ^ 2 := by
    intro x
    linear_combination -(a ^ 2 * κ ^ 2) * cosh_sq x
  have k1 := key (κ * t)
  have k2 := key (κ * T)
  unfold neck at *
  linarith

/-! ### Near-minimal fillings do not collapse -/

/-- Cutting a non-contractible loop of length `ℓ` and capping both sides lowers the genus. With
`I'` the least area in lower genus, `ℓ² ≥ π (I' - A)`. -/
theorem sq_loop_ge_of_surgery {A I' ℓ : ℝ} (surgery : I' ≤ A + ℓ ^ 2 / π) :
    π * (I' - A) ≤ ℓ ^ 2 := by
  have h : I' - A ≤ ℓ ^ 2 / π := by linarith
  rw [le_div_iff₀ pi_pos] at h
  linarith

/-- A contractible geodesic loop bounds a disk of area `D` with `lam * D ≥ π` by Gauss-Bonnet.
If also `lam * D ≤ 3π`, the inequality of Bol and Fiala gives `ℓ² ≥ 3π² / lam`. -/
theorem sq_loop_ge_of_disk {D ℓ lam : ℝ} (hlam : 0 < lam) (h1 : π ≤ lam * D)
    (h3 : lam * D ≤ 3 * π) (bol : D * (4 * π - lam * D) ≤ ℓ ^ 2) :
    3 * π ^ 2 / lam ≤ ℓ ^ 2 := by
  rw [div_le_iff₀ hlam]
  have h := mul_le_mul_of_nonneg_right bol hlam.le
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)]

/-- If the disk is larger, `lam * D ≥ 3π`, it is a bubble: cutting it off saves area. A filling
within `π / lam` of the least area `I` of its genus then has `ℓ² ≥ 4π² / lam`. -/
theorem sq_loop_ge_of_bubble {A I D ℓ lam : ℝ} (hlam : 0 < lam) (h3 : 3 * π ≤ lam * D)
    (near : A ≤ I + π / lam) (surgery : I ≤ A - D + ℓ ^ 2 / (2 * π)) :
    4 * π ^ 2 / lam ≤ ℓ ^ 2 := by
  have h1 : 3 * π / lam ≤ D := by rw [div_le_iff₀ hlam]; linarith
  have h2 : 2 * π / lam ≤ ℓ ^ 2 / (2 * π) := by
    have : 3 * π / lam = 2 * π / lam + π / lam := by ring
    linarith
  rw [le_div_iff₀ (by positivity)] at h2
  calc 4 * π ^ 2 / lam = 2 * π / lam * (2 * π) := by ring
    _ ≤ ℓ ^ 2 := h2

/-- **No collapse.** Every loop falls in one of the three cases above, so in a near-minimal
filling `ℓ² ≥ min (3π² / lam) (π (I' - A))`. -/
theorem sq_loop_ge {A I I' ℓ lam : ℝ} (hlam : 0 < lam) (near : A ≤ I + π / lam)
    (cases : I' ≤ A + ℓ ^ 2 / π ∨ ∃ D, π ≤ lam * D ∧ D * (4 * π - lam * D) ≤ ℓ ^ 2 ∧
      I ≤ A - D + ℓ ^ 2 / (2 * π)) :
    min (3 * π ^ 2 / lam) (π * (I' - A)) ≤ ℓ ^ 2 := by
  rcases cases with h | ⟨D, h1, hb, hs⟩
  · exact (min_le_right _ _).trans (sq_loop_ge_of_surgery h)
  · refine (min_le_left _ _).trans ?_
    rcases le_total (lam * D) (3 * π) with h | h
    · exact sq_loop_ge_of_disk hlam h1 h hb
    · refine le_trans ?_ (sq_loop_ge_of_bubble hlam h near hs)
      gcongr
      norm_num

end BoundedCurvatureCollapse

end

end
