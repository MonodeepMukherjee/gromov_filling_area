/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovCyclicFromDistance

/-!
# Assembling `PointData` from its two halves (route F, M5 assembly)

`IvanovCyclicFromDistance.PointData` mixes two kinds of data at a point `x` that share the same
witnesses `a b c d β ψ`:

* `ArcsAt`: the frame with `ρ x = det`, and the centred chart's shortest-path arcs `γᵢ` with
  their limits, interior bounds, endpoints, injectivity, and boundary-angle order;
* `CovsAt`: the frame covectors of `fᵢ` and `f n` at `x`, in directions `polar 1 (ψᵢ + β)`.

This file states the two halves separately, proves that `PointData` is exactly their
conjunction under an existential, and lifts that to an a.e. statement. The geometric inputs
(a.e. gradient of `d(pᵢ, ·)` for `CovsAt`, and the centred chart for `ArcsAt`) remain the
open pieces of M5; this file only assembles them.
-/

open Real Set MeasureTheory Filter Topology Complex
open GreenBox IvanovPolar IvanovPeriodic IvanovPolygon IvanovPolarDisk
open IvanovCyclicFromDistance

@[expose] public section

noncomputable section

namespace IvanovPointAssembly

/-- Arc half of `PointData`: the frame and the centred-chart shortest-path arcs at `x`. -/
def ArcsAt (n : ℕ) (ρ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (a b c d : ℝ)
    (γ : ℕ → ℝ → ℂ) (θ ψ : ℕ → ℝ) : Prop :=
  ρ x = a * d - b * c ∧ 0 ≤ a * d - b * c ∧
  (∀ i < n, ContinuousOn (γ i) (Ioc 0 1)) ∧
  (∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ≠ 0) ∧
  (∀ i < n,
    Tendsto (fun t => γ i t / (‖γ i t‖ : ℂ)) (𝓝[>] 0) (𝓝 (Complex.exp (ψ i * I)))) ∧
  (∀ i < n, Tendsto (γ i) (𝓝[>] 0) (𝓝 0)) ∧
  (∀ i < n, ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ i t‖ < 1) ∧
  (∀ i < n, γ i 1 = Complex.exp (θ i * I)) ∧
  (∀ i < n, ∀ j < n, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
    γ i s = γ j t → i = j ∧ s = t) ∧
  (∀ i j, i < j → j < n → θ i < θ j) ∧ (∀ i < n, θ i < θ 0 + 2 * π)

/-- Covector half of `PointData`: the frame covectors of `fᵢ` and `f n` at `x`. -/
def CovsAt (n : ℕ) (f : ℕ → ℝ × ℝ → ℝ) (x : ℝ × ℝ) (a b c d β : ℝ) (ψ : ℕ → ℝ) : Prop :=
  (∀ i < n, IsFrameCovector (fderiv ℝ (f i) x) (polar 1 (ψ i + β)) a b c d) ∧
  IsFrameCovector (fderiv ℝ (f n) x) (polar 1 (ψ 0 + β)) a b c d

/-- `PointData` is exactly the existence of shared witnesses for `ArcsAt` and `CovsAt`. -/
theorem pointData_iff (n : ℕ) (ρ : ℝ × ℝ → ℝ) (f : ℕ → ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    PointData n ρ f x ↔
      ∃ a b c d β : ℝ, ∃ γ : ℕ → ℝ → ℂ, ∃ θ ψ : ℕ → ℝ,
        ArcsAt n ρ x a b c d γ θ ψ ∧ CovsAt n f x a b c d β ψ := by
  constructor
  · rintro ⟨a, b, c, d, β, γ, θ, ψ, hρ, hdet, hc, h0, hdir, hγ0, hin, hend, hinj, hθ, hθw,
      hf, hfn⟩
    exact ⟨a, b, c, d, β, γ, θ, ψ, ⟨hρ, hdet, hc, h0, hdir, hγ0, hin, hend, hinj, hθ, hθw⟩,
      ⟨hf, hfn⟩⟩
  · rintro ⟨a, b, c, d, β, γ, θ, ψ, ⟨hρ, hdet, hc, h0, hdir, hγ0, hin, hend, hinj, hθ, hθw⟩,
      ⟨hf, hfn⟩⟩
    exact ⟨a, b, c, d, β, γ, θ, ψ, hρ, hdet, hc, h0, hdir, hγ0, hin, hend, hinj, hθ, hθw,
      hf, hfn⟩

/-- Almost everywhere, the two halves give `PointData`. This is the `point` field of
`DistanceChart`, assembled from its parts. -/
theorem point_of_parts {μ : Measure (ℝ × ℝ)} (n : ℕ) (ρ : ℝ × ℝ → ℝ) (f : ℕ → ℝ × ℝ → ℝ)
    (h : ∀ᵐ x ∂μ, ∃ a b c d β : ℝ, ∃ γ : ℕ → ℝ → ℂ, ∃ θ ψ : ℕ → ℝ,
      ArcsAt n ρ x a b c d γ θ ψ ∧ CovsAt n f x a b c d β ψ) :
    ∀ᵐ x ∂μ, PointData n ρ f x :=
  h.mono fun x hx => (pointData_iff n ρ f x).2 hx

end IvanovPointAssembly

end
