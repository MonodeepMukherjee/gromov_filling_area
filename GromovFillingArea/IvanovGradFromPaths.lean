/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovCyclicAE
public import GromovFillingArea.IvanovFrameGradient
public import GromovFillingArea.PlanarMobius

/-!
# The `hgrad` hypothesis of `IvanovCyclicAE.two_pi_le_area_of_frames` from shortest paths

* `tendsto_dir_of_hasDerivWithinAt`: a curve leaving `z` with velocity `v ≠ 0` has unit
  directions `(γ t - z)/‖γ t - z‖ → v/‖v‖`.
* `tendsto_comp_mul`: rescaling the parameter `t ↦ L t` (`L > 0`) keeps limits at `0⁺`; this
  bridges a unit-speed geodesic on `[0, L]` to the `(0, 1]`-arc parameter of
  `PlanarMobius.dir_order_at`.
* `frame_grad_at`: `fderiv_eq_frame` + `frame_unit`: the gradient of a distance-type function
  has the frame form `-⟪e^{iΦ(ψ)}, A ·⟫` for any `ψ` with `v = s e^{iψ}`, `s > 0`.
* `hgrad_at`: at an interior point, disjoint shortest arcs to boundary points in increasing
  cyclic order give the existential of `hgrad` (ordered `ψ` via `dir_order_at`).
-/

open Set Filter Topology Complex Real IvanovFrameOrder

@[expose] public section

noncomputable section

namespace IvanovGradFromPaths

/-- Unit directions of a curve with nonzero one-sided velocity converge to `v/‖v‖`. -/
theorem tendsto_dir_of_hasDerivWithinAt {γ : ℝ → ℂ} {v z : ℂ} (hv : v ≠ 0) (hγ0 : γ 0 = z)
    (hγ : HasDerivWithinAt γ v (Ici 0) 0) :
    Tendsto (fun t => (γ t - z) / (‖γ t - z‖ : ℂ)) (𝓝[>] 0) (𝓝 (v / (‖v‖ : ℂ))) := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.1 hγ
  have hsub : Ioi (0 : ℝ) ⊆ Ici 0 \ {0} := fun t (ht : 0 < t) =>
    ⟨mem_Ici.2 ht.le, fun h => ht.ne' h⟩
  replace h1 := h1.mono_left (nhdsWithin_mono _ hsub)
  have hN : ContinuousAt (fun q : ℂ => q / (‖q‖ : ℂ)) v :=
    continuousAt_id.div (continuous_ofReal.comp continuous_norm).continuousAt
      (by simpa using hv)
  refine (hN.tendsto.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp, slope, vsub_eq_sub, sub_zero, hγ0]
  rw [Complex.real_smul, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 ht), ofReal_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast (inv_pos.2 ht).ne')

/-- Rescaling the parameter by `L > 0` keeps limits at `0⁺`. -/
theorem tendsto_comp_mul {α : Type*} {g : ℝ → α} {L : ℝ} (hL : 0 < L) {l : Filter α}
    (h : Tendsto g (𝓝[>] 0) l) : Tendsto (fun t => g (L * t)) (𝓝[>] 0) l := by
  refine h.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : Tendsto (fun t : ℝ => L * t) (𝓝 0) (𝓝 (L * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun t ht => mul_pos hL ht

/-- The unit direction of `v = s e^{iψ}` (`s > 0`) is `e^{iψ}`. -/
theorem dir_eq {v : ℂ} {s ψ : ℝ} (hs : 0 < s) (hv : v = s * exp (ψ * I)) :
    v / (‖v‖ : ℂ) = exp (ψ * I) := by
  have hn : ‖v‖ = s := by
    rw [hv, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
  rw [hn, hv, mul_div_cancel_left₀ _ (by exact_mod_cast hs.ne')]

/-- Directions of a rescaled geodesic `t ↦ γ (L t)` at `0⁺`. -/
theorem tendsto_dir_rescaled {γ : ℝ → ℂ} {v z : ℂ} {L : ℝ} (hL : 0 < L) (hv : v ≠ 0)
    (hγ0 : γ 0 = z) (hγ : HasDerivWithinAt γ v (Ici 0) 0) :
    Tendsto (fun t => (γ (L * t) - z) / (‖γ (L * t) - z‖ : ℂ)) (𝓝[>] 0)
      (𝓝 (exp (arg v * I))) := by
  have := tendsto_comp_mul hL (tendsto_dir_of_hasDerivWithinAt hv hγ0 hγ)
  rwa [dir_eq (norm_pos_iff.2 hv) (norm_mul_exp_arg_mul_I v).symm] at this

/-- A rescaled geodesic tends to its start point at `0⁺`. -/
theorem tendsto_rescaled {γ : ℝ → ℂ} {v z : ℂ} {L : ℝ} (hL : 0 < L) (hγ0 : γ 0 = z)
    (hγ : HasDerivWithinAt γ v (Ici 0) 0) :
    Tendsto (fun t => γ (L * t)) (𝓝[>] 0) (𝓝 z) := by
  have h := hγ.continuousWithinAt.tendsto
  rw [hγ0] at h
  exact tendsto_comp_mul hL (h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))

/-- **Frame gradient at one point**, in the form `hgrad` asks for. -/
theorem frame_grad_at (A : ℂ ≃L[ℝ] ℂ) {f : ℂ → ℝ} {z v : ℂ} {γ : ℝ → ℂ} {s ψ : ℝ}
    (hs : 0 < s) (hvψ : v = s * exp (ψ * I)) (hf : DifferentiableAt ℝ f z)
    (hnorm : ‖(fderiv ℝ f z).comp (A.symm : ℂ →L[ℝ] ℂ)‖ ≤ 1) (hv : ‖A v‖ = 1)
    (hγ0 : γ 0 = z) (hγ : HasDerivWithinAt γ v (Ici 0) 0)
    (hlin : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), f (γ t) = f z - t) (u : ℂ) :
    fderiv ℝ f z u =
      -((exp (frameAngle (A : ℂ →L[ℝ] ℂ) ψ * I)).re * (A u).re +
        (exp (frameAngle (A : ℂ →L[ℝ] ℂ) ψ * I)).im * (A u).im) := by
  rw [IvanovFrameGradient.fderiv_eq_frame A hf hnorm hv hγ0 hγ hlin u]
  have hu := IvanovCyclicAssembly.frame_unit (A := (A : ℂ →L[ℝ] ℂ)) hs hvψ hv
  simp only [ContinuousLinearEquiv.coe_coe] at hu
  rw [hu, Complex.inner]
  simp only [conj_re, conj_im, mul_re]
  ring

/-- **`hgrad` at one interior point** from shortest paths. Geodesics `γ i` leave `z` with
`g`-unit velocity `v i ≠ 0` (`f i` drops at unit speed along them, dual norm `≤ 1`); their
rescalings `t ↦ γ i (L i t)` are disjoint arcs ending at `e^{iθᵢ}` with `θ` increasing within
one turn. Then the frame form holds with ordered directions. -/
theorem hgrad_at {n : ℕ} (A : ℂ ≃L[ℝ] ℂ) (f : ℕ → ℂ → ℝ) {z : ℂ} (hz : ‖z‖ < 1)
    (γ : ℕ → ℝ → ℂ) (v : ℕ → ℂ) (L θ : ℕ → ℝ) (hL : ∀ i < n, 0 < L i)
    (hv0 : ∀ i < n, v i ≠ 0) (hf : ∀ i < n, DifferentiableAt ℝ (f i) z)
    (hnorm : ∀ i < n, ‖(fderiv ℝ (f i) z).comp (A.symm : ℂ →L[ℝ] ℂ)‖ ≤ 1)
    (hv : ∀ i < n, ‖A (v i)‖ = 1) (hγ0 : ∀ i < n, γ i 0 = z)
    (hγ : ∀ i < n, HasDerivWithinAt (γ i) (v i) (Ici 0) 0)
    (hlin : ∀ i < n, ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), f i (γ i t) = f i z - t)
    (hc : ∀ i < n, ContinuousOn (fun t => γ i (L i * t)) (Ioc 0 1))
    (hbdd : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, ‖γ i (L i * t)‖ ≤ 1)
    (hne : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, γ i (L i * t) ≠ z)
    (hin : ∀ i < n, ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ i (L i * t)‖ < 1)
    (hend : ∀ i < n, γ i (L i) = exp (θ i * I))
    (hinj : ∀ i < n, ∀ j < n, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      γ i (L i * s) = γ j (L j * t) → i = j ∧ s = t)
    (hθ : ∀ i j, i < j → j < n → θ i < θ j) (hθw : ∀ i < n, θ i < θ 0 + 2 * π) :
    ∃ ψ : ℕ → ℝ, (∀ i j, i < j → j < n → ψ i ≤ ψ j) ∧ (∀ i < n, ψ i ≤ ψ 0 + 2 * π) ∧
      ∀ i < n, ∀ u, fderiv ℝ (f i) z u =
        -((exp (frameAngle (A : ℂ →L[ℝ] ℂ) (ψ i) * I)).re * (A u).re +
          (exp (frameAngle (A : ℂ →L[ℝ] ℂ) (ψ i) * I)).im * (A u).im) := by
  obtain ⟨ψ', hexp, hmono, hwrap⟩ := PlanarMobius.dir_order_at hz
    (fun i t => γ i (L i * t)) θ (fun i => arg (v i)) hc hbdd hne
    (fun i hi => tendsto_dir_rescaled (hL i hi) (hv0 i hi) (hγ0 i hi) (hγ i hi))
    (fun i hi => tendsto_rescaled (hL i hi) (hγ0 i hi) (hγ i hi)) hin
    (fun i hi => by simpa using hend i hi)
    (fun i hi j hj hij s hs t ht h => hij (by rw [(hinj i hi j hj s hs t ht h).1])) hθ hθw
  refine ⟨ψ', hmono, hwrap, fun i hi u => ?_⟩
  have hvψ : v i = (‖v i‖ : ℂ) * exp (ψ' i * I) := by
    rw [hexp i hi, norm_mul_exp_arg_mul_I]
  exact frame_grad_at A (norm_pos_iff.2 (hv0 i hi)) hvψ (hf i hi) (hnorm i hi) (hv i hi)
    (hγ0 i hi) (hγ i hi) (hlin i hi) u

end IvanovGradFromPaths
