/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# A chain rule for strict metric norms

`HasMetricNormAt Ψ N p` says that the map `Ψ : ℂ → M` into a metric space is *strictly
metrically differentiable* at `p` with "metric norm" `N`: for points `x₁, x₂` near `p`,
`dist (Ψ x₁) (Ψ x₂) = N (x₁ - x₂) + o(‖x₁ - x₂‖)`. A Riemannian metric `g` on a chart is the
case `N v = √(g_p(v, v))`; a conformal map with factor `λ` is the case `N v = λ(p) ‖v‖`.

* `HasMetricNormAt.comp`: precomposition with a strictly differentiable `T` turns the metric
  norm `N` at `T z` into `N ∘ T'` at `z`, provided `N` is Lipschitz.
* `HasMetricNormAt.conformal`: if `N v = λ ‖v‖`, this is exactly the conformality hypothesis
  of `ConformalHemisphereFilling.eight_le_muH_of_conformal_hemisphere`.
-/

open Metric Filter Topology

@[expose] public section

noncomputable section

namespace MetricChainRule

variable {M : Type*} [MetricSpace M]

/-- Strict metric differentiability of `Ψ` at `p` with metric norm `N`. -/
def HasMetricNormAt (Ψ : ℂ → M) (N : ℂ → ℝ) (p : ℂ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x₁ ∈ ball p δ, ∀ x₂ ∈ ball p δ,
    |dist (Ψ x₁) (Ψ x₂) - N (x₁ - x₂)| ≤ ε * ‖x₁ - x₂‖

/-- A metric norm of the form `λ ‖v‖` is the conformality estimate. -/
theorem HasMetricNormAt.conformal {Ψ : ℂ → M} {lam : ℝ} {p : ℂ}
    (h : HasMetricNormAt Ψ (fun v => lam * ‖v‖) p) :
    ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball p δ, ∀ w₂ ∈ ball p δ,
      |dist (Ψ w₁) (Ψ w₂) - lam * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖ := h

/-- Metric norms can be changed by any function agreeing with them. -/
theorem HasMetricNormAt.congr {Ψ : ℂ → M} {N N' : ℂ → ℝ} {p : ℂ}
    (h : HasMetricNormAt Ψ N p) (hN : ∀ v, N v = N' v) : HasMetricNormAt Ψ N' p := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h ε hε
  exact ⟨δ, hδ, fun x₁ h₁ x₂ h₂ => by rw [← hN]; exact h x₁ h₁ x₂ h₂⟩

/-- Strict differentiability gives a uniform two-point estimate near `z`. -/
theorem strict_two_point {T : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ} (hT : HasStrictFDerivAt T L z)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x₁ ∈ ball z δ, ∀ x₂ ∈ ball z δ,
      ‖T x₁ - T x₂ - L (x₁ - x₂)‖ ≤ ε * ‖x₁ - x₂‖ := by
  have h := (hT.isLittleO.def hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ, hδ, fun x₁ h₁ x₂ h₂ => ?_⟩
  have hd : dist (x₁, x₂) (z, z) < δ := by
    rw [Prod.dist_eq]; exact max_lt h₁ h₂
  exact hball hd

/-- **Chain rule.** If `Ψ` has metric norm `N` at `T z`, `N` is `C`-Lipschitz and `T` has
strict derivative `L` at `z`, then `Ψ ∘ T` has metric norm `N ∘ L` at `z`. -/
theorem HasMetricNormAt.comp {Ψ : ℂ → M} {N : ℂ → ℝ} {T : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hNL : ∀ u v, |N u - N v| ≤ C * ‖u - v‖)
    (hΨ : HasMetricNormAt Ψ N (T z)) (hT : HasStrictFDerivAt T L z) :
    HasMetricNormAt (Ψ ∘ T) (fun v => N (L v)) z := by
  intro ε hε
  set K := ‖L‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  set ε₁ := min 1 (ε / (2 * (C + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
  obtain ⟨δΨ, hδΨ, hΨb⟩ := hΨ (ε / (2 * K)) (by positivity)
  obtain ⟨δT, hδT, hTb⟩ := strict_two_point hT hε₁0
  obtain ⟨δc, hδc, hcont⟩ := Metric.continuousAt_iff.1 hT.continuousAt δΨ hδΨ
  refine ⟨min δT δc, lt_min hδT hδc, fun x₁ h₁ x₂ h₂ => ?_⟩
  have h₁T : x₁ ∈ ball z δT := ball_subset_ball (min_le_left _ _) h₁
  have h₂T : x₂ ∈ ball z δT := ball_subset_ball (min_le_left _ _) h₂
  have h₁c : T x₁ ∈ ball (T z) δΨ := hcont (ball_subset_ball (min_le_right _ _) h₁)
  have h₂c : T x₂ ∈ ball (T z) δΨ := hcont (ball_subset_ball (min_le_right _ _) h₂)
  set v := x₁ - x₂
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  have hrem := hTb x₁ h₁T x₂ h₂T
  have hTv : ‖T x₁ - T x₂‖ ≤ K * ‖v‖ := by
    have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
    calc ‖T x₁ - T x₂‖ = ‖(T x₁ - T x₂ - L v) + L v‖ := by rw [sub_add_cancel]
      _ ≤ ‖T x₁ - T x₂ - L v‖ + ‖L v‖ := norm_add_le _ _
      _ ≤ ε₁ * ‖v‖ + ‖L‖ * ‖v‖ := add_le_add hrem (L.le_opNorm v)
      _ ≤ 1 * ‖v‖ + ‖L‖ * ‖v‖ := by gcongr
      _ = K * ‖v‖ := by rw [hK]; ring
  have hA := hΨb _ h₁c _ h₂c
  have hB := hNL (T x₁ - T x₂) (L v)
  have hε₁2 : ε₁ ≤ ε / (2 * (C + 1)) := min_le_right _ _
  have hCε : C * ε₁ ≤ ε / 2 := by
    calc C * ε₁ ≤ (C + 1) * (ε / (2 * (C + 1))) := by
          apply mul_le_mul (by linarith) hε₁2 hε₁0.le (by linarith)
      _ = ε / 2 := by field_simp
  have hA' : ε / (2 * K) * ‖T x₁ - T x₂‖ ≤ ε / 2 * ‖v‖ := by
    calc ε / (2 * K) * ‖T x₁ - T x₂‖ ≤ ε / (2 * K) * (K * ‖v‖) := by gcongr
      _ = ε / 2 * ‖v‖ := by field_simp
  have hB' : C * ‖T x₁ - T x₂ - L v‖ ≤ ε / 2 * ‖v‖ := by
    calc C * ‖T x₁ - T x₂ - L v‖ ≤ C * (ε₁ * ‖v‖) := by gcongr
      _ = (C * ε₁) * ‖v‖ := by ring
      _ ≤ ε / 2 * ‖v‖ := by gcongr
  simp only [Function.comp_apply]
  calc |dist (Ψ (T x₁)) (Ψ (T x₂)) - N (L v)|
      ≤ |dist (Ψ (T x₁)) (Ψ (T x₂)) - N (T x₁ - T x₂)| + |N (T x₁ - T x₂) - N (L v)| :=
        abs_sub_le _ _ _
    _ ≤ ε / 2 * ‖v‖ + ε / 2 * ‖v‖ := add_le_add (hA.trans hA') (hB.trans hB')
    _ = ε * ‖v‖ := by ring

end MetricChainRule

end
