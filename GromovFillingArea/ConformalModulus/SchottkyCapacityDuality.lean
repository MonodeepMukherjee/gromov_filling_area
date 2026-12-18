/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Schottky doubles, extremal length and the length–area bound

Attack #11 on Gromov's filling area conjecture uses conformal modulus (extremal length) of
curve families joining boundary arcs. This module proves the pieces that are genuinely
theorems, in an abstract measure-theoretic form.

## Schottky double

A filling `M` sits in its double `Σ` as a fundamental domain of a measure-preserving reflection
`τ` with `τ ⁻¹' M = Mᶜ`.

* `measure_univ_eq_two_mul`: `Area(Σ) = 2 Area(M)`.
* `lintegral_eq_two_mul_of_symm`: a `τ`-symmetric density (e.g. the Dirichlet energy density
  of a reflection-symmetric harmonic function) has `∫_Σ = 2 ∫_M`.

## Extremal length

Curves are modelled by their arc-length measures `ν`; a density `ρ` is admissible for a family
`Γ` if `∫ ρ dν ≥ 1` for every `ν ∈ Γ`, and `modulus μ Γ = ⨅ admissible ρ, ∫ ρ² dμ`.

* `modulus_le`, `modulus_mono`: basic order properties.
* `modulus_mul_sq_le_area`: if every curve in `Γ` has length `≥ ℓ`, then
  `Mod(Γ) · ℓ² ≤ Area` (test `ρ ≡ 1/ℓ`). For boundary arcs `A₀, A₁` of a filling with
  `d_M ≥ d_{S¹}` on the boundary, `ℓ = d_{S¹}(A₀, A₁)`.

## Radial length–area (Cauchy–Schwarz)

* `sq_le_integral_mul_integral_inv`: `(b - a)² ≤ (∫ c) (∫ 1/c)` for positive continuous `c`.
  For a rotationally symmetric annulus with circle lengths `c(r)`, this reads
  `Area ≥ (b - a)² · Mod(radial curves)` with `Mod = (∫ dr / c)⁻¹`.
* `integral_hemisphere_profile`: `∫₀^{π/2} 2π sin r dr = 2π` (hemisphere area from its
  circle-length profile), and `hemisphere_annulus_area`: `∫ₐ^{π/2} 2π sin r dr = 2π cos a`.

None of this yields `Area ≥ 2π`: on the round hemisphere the best single-family bound
`sup_α Mod(α)(π - α)²` is about `3.962` (see `SCHOTTKY_MODULUS_RESULTS.md`).
-/

@[expose] public section

open Set Real MeasureTheory
open scoped ENNReal

namespace GromovFillingArea.ConformalModulus

/-! ### Schottky double -/

section Double

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {τ : α → α} {M : Set α}

/-- **Area doubling.** -/
theorem measure_univ_eq_two_mul (hτ : MeasurePreserving τ μ μ) (hM : MeasurableSet M)
    (hrefl : τ ⁻¹' M = Mᶜ) : μ univ = 2 * μ M := by
  have h1 : μ Mᶜ = μ M := by rw [← hrefl, hτ.measure_preimage hM.nullMeasurableSet]
  rw [← measure_add_measure_compl hM, h1, two_mul]

/-- **Reflection symmetry.** A `τ`-invariant density integrates to twice its integral over
the fundamental domain `M`. -/
theorem lintegral_eq_two_mul_of_symm (hτ : MeasurePreserving τ μ μ) (hM : MeasurableSet M)
    (hrefl : τ ⁻¹' M = Mᶜ) {f : α → ℝ≥0∞} (hf : Measurable f) (hsym : ∀ x, f (τ x) = f x) :
    ∫⁻ x, f x ∂μ = 2 * ∫⁻ x in M, f x ∂μ := by
  have h : ∫⁻ x in Mᶜ, f x ∂μ = ∫⁻ x in M, f x ∂μ := by
    rw [← hrefl, ← hτ.setLIntegral_comp_preimage hM hf]
    simp only [hsym]
  rw [← lintegral_add_compl f hM, h, two_mul]

end Double

/-! ### Extremal length -/

section Modulus

variable {α : Type*} [MeasurableSpace α]

/-- `ρ` is admissible for the curve family `Γ` (curves given by arc-length measures). -/
def Admissible (Γ : Set (Measure α)) (ρ : α → ℝ≥0∞) : Prop :=
  Measurable ρ ∧ ∀ ν ∈ Γ, 1 ≤ ∫⁻ x, ρ x ∂ν

/-- The conformal modulus `Mod(Γ) = ⨅ admissible ρ, ∫ ρ² dμ`. -/
noncomputable def modulus (μ : Measure α) (Γ : Set (Measure α)) : ℝ≥0∞ :=
  ⨅ (ρ : α → ℝ≥0∞) (_ : Admissible Γ ρ), ∫⁻ x, ρ x ^ 2 ∂μ

theorem modulus_le {μ : Measure α} {Γ : Set (Measure α)} {ρ : α → ℝ≥0∞}
    (h : Admissible Γ ρ) : modulus μ Γ ≤ ∫⁻ x, ρ x ^ 2 ∂μ :=
  iInf₂_le ρ h

/-- A larger family has larger modulus. -/
theorem modulus_mono (μ : Measure α) {Γ Γ' : Set (Measure α)} (h : Γ ⊆ Γ') :
    modulus μ Γ ≤ modulus μ Γ' :=
  le_iInf₂ fun _ hρ => modulus_le ⟨hρ.1, fun ν hν => hρ.2 ν (h hν)⟩

/-- **Length–area bound.** If every curve of `Γ` has length at least `ℓ`, then
`Mod(Γ) · ℓ² ≤ Area`. -/
theorem modulus_mul_sq_le_area (μ : Measure α) (Γ : Set (Measure α)) {ℓ : ℝ≥0∞}
    (h0 : ℓ ≠ 0) (htop : ℓ ≠ ∞) (hlen : ∀ ν ∈ Γ, ℓ ≤ ν univ) :
    modulus μ Γ * ℓ ^ 2 ≤ μ univ := by
  have hadm : Admissible Γ (fun _ => ℓ⁻¹) := ⟨measurable_const, fun ν hν => by
    rw [lintegral_const]
    calc (1 : ℝ≥0∞) = ℓ⁻¹ * ℓ := (ENNReal.inv_mul_cancel h0 htop).symm
      _ ≤ ℓ⁻¹ * ν univ := by gcongr; exact hlen ν hν⟩
  calc modulus μ Γ * ℓ ^ 2 ≤ (∫⁻ _, ℓ⁻¹ ^ 2 ∂μ) * ℓ ^ 2 := by
        gcongr
        exact modulus_le hadm
    _ = μ univ * (ℓ⁻¹ * ℓ) ^ 2 := by rw [lintegral_const]; ring
    _ = μ univ := by rw [ENNReal.inv_mul_cancel h0 htop]; simp

end Modulus

/-! ### Radial length–area -/

theorem two_le_add_inv {t : ℝ} (ht : 0 < t) : 2 ≤ t + t⁻¹ := by
  have h := sq_nonneg (t - 1)
  have e : t + t⁻¹ = (t ^ 2 + 1) / t := by field_simp
  rw [e, le_div_iff₀ ht]
  nlinarith

/-- **Cauchy–Schwarz length–area inequality** `(b - a)² ≤ (∫ c)(∫ 1/c)`. -/
theorem sq_le_integral_mul_integral_inv {a b : ℝ} (hab : a ≤ b) {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < c x) :
    (b - a) ^ 2 ≤ (∫ x in a..b, c x) * ∫ x in a..b, (c x)⁻¹ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hci : IntervalIntegrable c volume a b := hc.intervalIntegrable_of_Icc hab
  have hii : IntervalIntegrable (fun x => (c x)⁻¹) volume a b :=
    (hc.inv₀ fun x hx => (hpos x hx).ne').intervalIntegrable_of_Icc hab
  set X := ∫ x in a..b, c x
  set Y := ∫ x in a..b, (c x)⁻¹
  have hX : 0 < X :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hci
      (fun x hx => hpos x (Ioo_subset_Icc_self hx)) hlt
  have key : ∀ l : ℝ, 0 < l → 2 * (b - a) ≤ l * X + l⁻¹ * Y := by
    intro l hl
    have hint : IntervalIntegrable (fun x => l * c x + l⁻¹ * (c x)⁻¹) volume a b :=
      (hci.const_mul l).add (hii.const_mul l⁻¹)
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
      (fun x hx => by
        have ht : 0 < l * c x := mul_pos hl (hpos x hx)
        have h2 := two_le_add_inv ht
        rwa [mul_inv] at h2)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add (hci.const_mul l) (hii.const_mul l⁻¹),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    linarith
  have hl : 0 < (b - a) / X := div_pos (by linarith) hX
  have h := key _ hl
  rw [inv_div, div_mul_cancel₀ _ hX.ne'] at h
  have h' : b - a ≤ X * Y / (b - a) := by
    have : X / (b - a) * Y = X * Y / (b - a) := by ring
    linarith
  rw [le_div_iff₀ (by linarith)] at h'
  nlinarith

/-- The round hemisphere's circle-length profile integrates to its area `2π`. -/
theorem integral_hemisphere_profile : ∫ r in (0 : ℝ)..π / 2, 2 * π * sin r = 2 * π := by
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi_div_two]
  ring

/-- Area of the hemispherical annulus `a ≤ r ≤ π/2`. -/
theorem hemisphere_annulus_area (a : ℝ) :
    ∫ r in a..π / 2, 2 * π * sin r = 2 * π * cos a := by
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_pi_div_two]
  ring

/-- **Radial modulus bound on the hemisphere.** For `0 < a ≤ π/2`, the annulus area
`2π cos a` is at least `(π/2 - a)²` times the radial modulus `(∫ dr / (2π sin r))⁻¹`. -/
theorem hemisphere_radial_length_area {a : ℝ} (ha : 0 < a) (ha' : a ≤ π / 2) :
    (π / 2 - a) ^ 2 ≤ 2 * π * cos a * ∫ r in a..π / 2, (2 * π * sin r)⁻¹ := by
  rw [← hemisphere_annulus_area]
  refine sq_le_integral_mul_integral_inv ha' (by fun_prop) fun x hx => ?_
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi (by linarith [hx.1])
    (by linarith [hx.2, pi_pos])
  positivity

end GromovFillingArea.ConformalModulus
