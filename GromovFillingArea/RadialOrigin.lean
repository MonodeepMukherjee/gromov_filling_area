/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RadialIsothermal
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The radial map at the centre of the disk

For `g : ℝ → ℝ`, the map `x ↦ g ‖x‖ • x` on `ℂ` is strictly differentiable at `0` with
derivative `c • id` as soon as `g s → c` and `s · g' (s) → 0` as `s → 0⁺`
(`hasStrictFDerivAt_radial_zero`). For the isothermal radius `g (s) = R (s) / s` one has
`s g' = g · (f (R) / R - 1)`, so the second condition is `f (r) / r → 1`: the rotational
metric is Euclidean to first order at the centre.

`radial_conformal_zero` then transports a Euclidean metric norm of `Ψ` at `0` into a
conformal one, with factor `c`, for `Ψ ∘ T`.
-/

open Metric Filter Topology Set Asymptotics
open MetricChainRule

@[expose] public section

noncomputable section

namespace RadialOrigin

variable {M : Type*} [MetricSpace M]

/-- Mean value bound: if `|ξ g' ξ| ≤ ε` on `(0, δ)` then for `0 < a ≤ b < δ`,
`a · |g b - g a| ≤ ε (b - a)`. -/
theorem mul_abs_sub_le {g : ℝ → ℝ} {ε δ : ℝ}
    (hg : ∀ s ∈ Ioo 0 δ, DifferentiableAt ℝ g s ∧ |s * deriv g s| ≤ ε)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < δ) :
    a * |g b - g a| ≤ ε * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hcont : ContinuousOn g (Icc a b) := fun s hs =>
    (hg s ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩).1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Ioo a b) := fun s hs =>
    (hg s ⟨ha.trans hs.1, hs.2.trans hb⟩).1.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt hcont hdiff
  have hξ0 : 0 < ξ := ha.trans hξ.1
  have hbound := (hg ξ ⟨hξ0, hξ.2.trans hb⟩).2
  have hba : 0 < b - a := sub_pos.2 hlt
  have hgb : g b - g a = deriv g ξ * (b - a) := by
    rw [hslope]; field_simp
  rw [hgb, abs_mul, abs_of_pos hba, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hba.le
  calc a * |deriv g ξ| ≤ ξ * |deriv g ξ| :=
        mul_le_mul_of_nonneg_right hξ.1.le (abs_nonneg _)
    _ = |ξ * deriv g ξ| := by rw [abs_mul, abs_of_pos hξ0]
    _ ≤ ε := hbound

/-- The one-sided core estimate, for `‖x₂‖ ≤ ‖x₁‖`. -/
theorem core_bound {g : ℝ → ℝ} {c ε δ : ℝ} (hε : 0 ≤ ε)
    (hgc : ∀ s ∈ Ioo 0 δ, |g s - c| ≤ ε)
    (hg : ∀ s ∈ Ioo 0 δ, DifferentiableAt ℝ g s ∧ |s * deriv g s| ≤ ε)
    {x₁ x₂ : ℂ} (h₁ : ‖x₁‖ < δ) (h₂₁ : ‖x₂‖ ≤ ‖x₁‖) :
    ‖g ‖x₁‖ • x₁ - g ‖x₂‖ • x₂ - c • (x₁ - x₂)‖ ≤ (2 * ε) * ‖x₁ - x₂‖ := by
  rcases (norm_nonneg x₁).eq_or_lt with h0 | hpos
  · have hx₁ : x₁ = 0 := norm_eq_zero.1 h0.symm
    have hx₂ : x₂ = 0 := norm_eq_zero.1 (le_antisymm (h0 ▸ h₂₁) (norm_nonneg _))
    simp [hx₁, hx₂]
  have hdecomp : g ‖x₁‖ • x₁ - g ‖x₂‖ • x₂ - c • (x₁ - x₂) =
      (g ‖x₁‖ - c) • (x₁ - x₂) + (g ‖x₁‖ - g ‖x₂‖) • x₂ := by
    simp only [sub_smul, smul_sub]; abel
  rw [hdecomp]
  have hA : ‖(g ‖x₁‖ - c) • (x₁ - x₂)‖ ≤ ε * ‖x₁ - x₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hgc _ ⟨hpos, h₁⟩) (norm_nonneg _)
  have hB : ‖(g ‖x₁‖ - g ‖x₂‖) • x₂‖ ≤ ε * ‖x₁ - x₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    rcases (norm_nonneg x₂).eq_or_lt with h20 | h2pos
    · rw [← h20, zero_mul]; positivity
    calc ‖x₂‖ * |g ‖x₁‖ - g ‖x₂‖| ≤ ε * (‖x₁‖ - ‖x₂‖) :=
          mul_abs_sub_le hg h2pos h₂₁ h₁
      _ ≤ ε * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) hε
  calc _ ≤ ‖(g ‖x₁‖ - c) • (x₁ - x₂)‖ + ‖(g ‖x₁‖ - g ‖x₂‖) • x₂‖ := norm_add_le _ _
    _ ≤ ε * ‖x₁ - x₂‖ + ε * ‖x₁ - x₂‖ := add_le_add hA hB
    _ = (2 * ε) * ‖x₁ - x₂‖ := by ring

/-- **Strict differentiability of the radial map at the centre.** -/
theorem hasStrictFDerivAt_radial_zero {g : ℝ → ℝ} {c : ℝ}
    (hgc : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ, |g s - c| ≤ ε)
    (hg : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ, DifferentiableAt ℝ g s ∧ |s * deriv g s| ≤ ε) :
    HasStrictFDerivAt (fun x : ℂ => g ‖x‖ • x) (c • ContinuousLinearMap.id ℝ ℂ) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hgc (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / 2) (by positivity)
  have hgc' : ∀ s ∈ Ioo 0 (min δ₁ δ₂), |g s - c| ≤ ε / 2 := fun s hs =>
    h₁ s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hg' : ∀ s ∈ Ioo 0 (min δ₁ δ₂), DifferentiableAt ℝ g s ∧ |s * deriv g s| ≤ ε / 2 :=
    fun s hs => h₂ s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {p} hp => ?_⟩
  obtain ⟨x₁, x₂⟩ := p
  rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right] at hp
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  have he : 2 * (ε / 2) = ε := by ring
  rcases le_total ‖x₂‖ ‖x₁‖ with h | h
  · simpa [he] using core_bound (by positivity) hgc' hg' hp.1 h
  · have hc := core_bound (by positivity) hgc' hg' hp.2 h
    rw [he, norm_sub_rev x₂ x₁] at hc
    calc _ = ‖g ‖x₂‖ • x₂ - g ‖x₁‖ • x₁ - c • (x₂ - x₁)‖ := by
          rw [← norm_neg]; congr 1; rw [smul_sub, smul_sub]; abel
      _ ≤ ε * ‖x₁ - x₂‖ := hc

/-- **Conformality at the centre.** If `Ψ` is Euclidean to first order at `0`
(metric norm `‖v‖`) and `g s → c ≥ 0` with `s g' (s) → 0`, then `Ψ ∘ (x ↦ g ‖x‖ • x)` has
metric norm `c ‖v‖` at `0`. -/
theorem radial_conformal_zero {Ψ : ℂ → M} {g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hgc : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ, |g s - c| ≤ ε)
    (hg : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ, DifferentiableAt ℝ g s ∧ |s * deriv g s| ≤ ε)
    (hΨ : HasMetricNormAt Ψ (fun v => ‖v‖) 0) :
    HasMetricNormAt (Ψ ∘ fun x : ℂ => g ‖x‖ • x) (fun v => c * ‖v‖) 0 := by
  have hT := hasStrictFDerivAt_radial_zero hgc hg
  have h0 : (fun x : ℂ => g ‖x‖ • x) 0 = 0 := by simp
  rw [← h0] at hΨ
  have h := HasMetricNormAt.comp (T := fun x : ℂ => g ‖x‖ • x) zero_le_one
    (fun u v => by rw [one_mul]; exact abs_norm_sub_norm_le u v) hΨ hT
  refine h.congr fun v => ?_
  simp [Real.norm_eq_abs, abs_of_nonneg hc]

end RadialOrigin

end
