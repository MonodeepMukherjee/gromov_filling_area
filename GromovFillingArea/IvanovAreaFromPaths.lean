/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovGradFromPaths

/-!
# Ivanov's sharp bound for disk models, from shortest-path fans

`ShortestFan n A f z` bundles the shortest-path data at an interior point `z` used by
`IvanovGradFromPaths.hgrad_at`: geodesics `γ i` leaving `z` with `g`-unit velocity, along which
`f i` drops at unit speed, whose rescalings are disjoint arcs ending at boundary points
`e^{iθᵢ}` in increasing cyclic order.

`two_pi_le_area_of_paths`: if at a.e. box point the frame `A (chart x)` is positive and comes
from an invertible `Ae`, and a shortest fan exists there, then `2π ≤ ∫_box det A · (1 - r)`.
This replaces the `hgrad` hypothesis of `IvanovCyclicAE.two_pi_le_area_of_frames` by
geometric data. Still hypotheses: the fan itself (existence of disjoint shortest paths from
a.e. point to the `n` boundary points, i.e. the Riemannian model of `f i = d(pᵢ, ·)`).
-/

open Set Filter Topology Complex Real MeasureTheory IvanovFrameOrder IvanovPolarChart
  IvanovCyclicAssembly

@[expose] public section

noncomputable section

namespace IvanovAreaFromPaths

/-- Shortest-path fan data at `z` for the functions `f 0, …, f (n-1)`. -/
def ShortestFan (n : ℕ) (A : ℂ ≃L[ℝ] ℂ) (f : ℕ → ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ (γ : ℕ → ℝ → ℂ) (v : ℕ → ℂ) (L θ : ℕ → ℝ), (∀ i < n, 0 < L i) ∧
    (∀ i < n, v i ≠ 0) ∧
    (∀ i < n, ‖(fderiv ℝ (f i) z).comp (A.symm : ℂ →L[ℝ] ℂ)‖ ≤ 1) ∧
    (∀ i < n, ‖A (v i)‖ = 1) ∧ (∀ i < n, γ i 0 = z) ∧
    (∀ i < n, HasDerivWithinAt (γ i) (v i) (Ici 0) 0) ∧
    (∀ i < n, ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), f i (γ i t) = f i z - t) ∧
    (∀ i < n, ContinuousOn (fun t => γ i (L i * t)) (Ioc 0 1)) ∧
    (∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, ‖γ i (L i * t)‖ ≤ 1) ∧
    (∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, γ i (L i * t) ≠ z) ∧
    (∀ i < n, ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ i (L i * t)‖ < 1) ∧
    (∀ i < n, γ i (L i) = exp (θ i * I)) ∧
    (∀ i < n, ∀ j < n, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      γ i (L i * s) = γ j (L j * t) → i = j ∧ s = t) ∧
    (∀ i j, i < j → j < n → θ i < θ j) ∧ (∀ i < n, θ i < θ 0 + 2 * π)

/-- Interior box points are charted into the open disk. -/
theorem norm_chart_lt {x : ℝ × ℝ} (hr : x.2 ∈ Ioo (0 : ℝ) 1) : ‖chart x‖ < 1 := by
  rw [chart, clamp01_of_mem ⟨hr.1.le, hr.2.le⟩, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr.2])]
  linarith [hr.1]

/-- The dual-norm field of `ShortestFan`: if `f`, read in the frame (`f ∘ A⁻¹`), is
1-Lipschitz near `A z` (as `d(p, ·)` is for the metric frozen at `z`), then its derivative
has dual `g`-norm at most one. -/
theorem norm_fderiv_comp_symm_le {A : ℂ ≃L[ℝ] ℂ} {f : ℂ → ℝ} {z : ℂ} {s : Set ℂ}
    (hf : DifferentiableAt ℝ f z) (hs : s ∈ 𝓝 (A z)) (hL : LipschitzOnWith 1 (f ∘ A.symm) s) :
    ‖(fderiv ℝ f z).comp (A.symm : ℂ →L[ℝ] ℂ)‖ ≤ 1 := by
  have hf' : HasFDerivAt f (fderiv ℝ f z) (A.symm (A z)) := by
    rw [A.symm_apply_apply]; exact hf.hasFDerivAt
  have hh := (hf'.comp (A z) A.symm.hasFDerivAt).fderiv
  rw [← hh]
  exact_mod_cast norm_fderiv_le_of_lipschitzOn ℝ hs hL

/-- A shortest fan gives the ordered frame-gradient form (`hgrad` at one point). -/
theorem hgrad_of_fan {n : ℕ} {A : ℂ ≃L[ℝ] ℂ} {f : ℕ → ℂ → ℝ} {z : ℂ} (hz : ‖z‖ < 1)
    (hf : ∀ i < n, DifferentiableAt ℝ (f i) z) (h : ShortestFan n A f z) :
    ∃ ψ : ℕ → ℝ, (∀ i j, i < j → j < n → ψ i ≤ ψ j) ∧ (∀ i < n, ψ i ≤ ψ 0 + 2 * π) ∧
      ∀ i < n, ∀ u, fderiv ℝ (f i) z u =
        -((exp (frameAngle (A : ℂ →L[ℝ] ℂ) (ψ i) * I)).re * (A u).re +
          (exp (frameAngle (A : ℂ →L[ℝ] ℂ) (ψ i) * I)).im * (A u).im) := by
  obtain ⟨γ, v, L, θ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact IvanovGradFromPaths.hgrad_at A f hz γ v L θ h1 h2 hf h3 h4 h5 h6 h7 h8 h9 h10 h11
    h12 h13 h14 h15

/-- **Ivanov's sharp bound for disk models, from shortest-path fans.** -/
theorem two_pi_le_area_of_paths (A : ℂ → (ℂ →L[ℝ] ℂ))
    (hA : ∀ᵐ x ∂(volume.restrict IvanovPolar.box), IsPositive (A (chart x)))
    {K : NNReal} (f : ℕ → ℕ → ℂ → ℝ)
    (hL : ∀ n, 2 ≤ n → ∀ i ≤ n, LipschitzWith K (f n i))
    (hb : ∀ n, 2 ≤ n → ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * π),
      f n i (exp (θ * I)) = IvanovPeriodic.cdist (θ - i * (2 * π / n)))
    (hfn : ∀ n, 2 ≤ n → f n n = f n 0)
    (hfan : ∀ n, 2 ≤ n → ∀ᵐ x ∂(volume.restrict IvanovPolar.box), x.2 ∈ Ioo (0 : ℝ) 1 →
      ∃ Ae : ℂ ≃L[ℝ] ℂ, (Ae : ℂ →L[ℝ] ℂ) = A (chart x) ∧ ShortestFan n Ae (f n) (chart x))
    (hρ : IntegrableOn (fun x : ℝ × ℝ => detC (A (chart x)) * (1 - x.2)) IvanovPolar.box) :
    2 * π ≤ ∫ x in IvanovPolar.box, detC (A (chart x)) * (1 - x.2) := by
  refine IvanovCyclicAE.two_pi_le_area_of_frames A hA f hL hb hfn (fun n hn => ?_) hρ
  filter_upwards [hfan n hn] with x hx hr hd
  obtain ⟨Ae, hAe, hF⟩ := hx hr
  have := hgrad_of_fan (norm_chart_lt hr) hd hF
  have hAu : ∀ u, Ae u = A (chart x) u := fun u => by rw [← hAe]; rfl
  simpa only [hAe, hAu] using this

end IvanovAreaFromPaths
