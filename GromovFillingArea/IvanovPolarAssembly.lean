/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovPeriodicBoundary
public import GromovFillingArea.GreenLipschitz
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Ivanov route, assembly on the polar box: `2π(1 - 2/n) ≤ Area`

Ivanov §4 (arXiv:0910.2257) on a disk in polar coordinates `(θ, r) ∈ [0, 2π] × [0, 1]`,
with `r = 0` the boundary circle and `r = 1` the centre. Given `n ≥ 2` Lipschitz functions
`fᵢ` (Ivanov: `fᵢ = d(pᵢ, ·)` for equally spaced boundary points `pᵢ`) such that

* on the boundary edge, `fᵢ(θ, 0)` is the circle distance from `iε` to `θ`, `ε = 2π/n`;
* they are `2π`-periodic in `θ` (the two side edges are glued) and constant on the centre edge;
* pointwise a.e., `Σᵢ det D(fᵢ, fᵢ₊₁) ≤ 2π ρ` (Ivanov's Prop. 3.7: true when the `dfᵢ` are unit
  covectors in cyclic order and `ρ` is the area density, see `IvanovPolarDisk`),

the area `∫ ρ` is at least `2π(1 - 2/n)`. Green's theorem for Lipschitz maps
(`GreenLipschitz.integral_jac_eq_bdryLip`) turns each `∫∫ det D(fᵢ, fᵢ₊₁)` into its boundary term;
the side edges cancel, the centre edge contributes `0`, and the boundary edge gives Ivanov's
rectangle `2ε(π - ε)` (`IvanovPeriodic.boundary_term_shift`).

* `bdryLip_polar`: the boundary term of the polar box is the boundary-edge integral.
* `integral_jac_polar`: `∫∫ det D(fᵢ, fᵢ₊₁) = 2ε(π - ε)`.
* `ivanov_polar_bound`: **`2π(1 - 2/n) ≤ ∫_box ρ`**.
-/

@[expose] public section

namespace IvanovPolar

open Real Set MeasureTheory intervalIntegral GreenBox GreenLipschitz IvanovPeriodic

/-- Edge integrals only see the values on the edge. -/
theorem edge_congr {u u' v v' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ s ∈ Icc a b, u s = u' s) (hv : ∀ s ∈ Icc a b, v s = v' s) :
    ∫ s in a..b, u s * deriv v s = ∫ s in a..b, u' s * deriv v' s := by
  refine integral_congr_uIoo fun t ht => ?_
  rw [uIoo_of_le hab] at ht
  have hev : v =ᶠ[nhds t] v' := Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
    (fun s hs => hv s (Ioo_subset_Icc_self hs))
  simp only [hu t (Ioo_subset_Icc_self ht), hev.deriv_eq]

/-- On the polar box the side edges cancel and the centre edge contributes nothing. -/
theorem bdryLip_polar {F₁ F₂ : ℝ × ℝ → ℝ}
    (hp₁ : ∀ r ∈ Icc (0 : ℝ) 1, F₁ (2 * π, r) = F₁ (0, r))
    (hp₂ : ∀ r ∈ Icc (0 : ℝ) 1, F₂ (2 * π, r) = F₂ (0, r))
    (ht₂ : ∀ θ ∈ Icc 0 (2 * π), F₂ (θ, 1) = F₂ (0, 1)) :
    bdryLip F₁ F₂ 0 0 (2 * π) 1 =
      ∫ θ in (0 : ℝ)..2 * π, F₁ (θ, 0) * deriv (fun s => F₂ (s, 0)) θ := by
  have htop : (∫ θ in (0 : ℝ)..2 * π, F₁ (θ, 1) * deriv (fun s => F₂ (s, 1)) θ) = 0 := by
    rw [edge_congr two_pi_pos.le (fun _ _ => rfl) (v' := fun _ => F₂ (0, 1)) ht₂]
    simp
  have hside : (∫ r in (0 : ℝ)..1, F₁ (2 * π, r) * deriv (fun s => F₂ (2 * π, s)) r) =
      ∫ r in (0 : ℝ)..1, F₁ (0, r) * deriv (fun s => F₂ (0, s)) r :=
    edge_congr zero_le_one hp₁ hp₂
  simp only [bdryLip, htop, hside]
  ring

/-- **Per-pair identity.** `∫∫ det D(fᵢ, fᵢ₊₁) = 2ε(π - ε)` on the polar box. -/
theorem integral_jac_polar {K : NNReal} {F₁ F₂ : ℝ × ℝ → ℝ} (h₁ : LipschitzWith K F₁)
    (h₂ : LipschitzWith K F₂) {a ε : ℝ} (hε : 0 < ε) (hεπ : ε ≤ π)
    (hb₁ : ∀ θ ∈ Icc 0 (2 * π), F₁ (θ, 0) = cdist (θ - a))
    (hb₂ : ∀ θ ∈ Icc 0 (2 * π), F₂ (θ, 0) = cdist (θ - (a + ε)))
    (hp₁ : ∀ r ∈ Icc (0 : ℝ) 1, F₁ (2 * π, r) = F₁ (0, r))
    (hp₂ : ∀ r ∈ Icc (0 : ℝ) 1, F₂ (2 * π, r) = F₂ (0, r))
    (ht₂ : ∀ θ ∈ Icc 0 (2 * π), F₂ (θ, 1) = F₂ (0, 1)) :
    (∫ θ in (0 : ℝ)..2 * π, ∫ r in (0 : ℝ)..1, jac F₁ F₂ (θ, r)) = 2 * ε * (π - ε) := by
  rw [integral_jac_eq_bdryLip h₁ h₂ two_pi_pos.le zero_le_one, bdryLip_polar hp₁ hp₂ ht₂,
    edge_congr two_pi_pos.le hb₁ (v' := fun s => cdist (s - (a + ε))) hb₂]
  exact boundary_term_shift a hε hεπ

/-- The Jacobian of two `K`-Lipschitz maps is bounded by `2K²`. -/
theorem norm_jac_le {K : NNReal} {F₁ F₂ : ℝ × ℝ → ℝ} (h₁ : LipschitzWith K F₁)
    (h₂ : LipschitzWith K F₂) (x : ℝ × ℝ) : ‖jac F₁ F₂ x‖ ≤ 2 * (K : ℝ) ^ 2 := by
  have hv : ∀ {F : ℝ × ℝ → ℝ}, LipschitzWith K F → ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 →
      ‖fderiv ℝ F x v‖ ≤ K := by
    intro F hF v hv
    exact ((fderiv ℝ F x).le_opNorm v).trans
      (by nlinarith [norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hF, norm_nonneg v,
        norm_nonneg (fderiv ℝ F x)])
  have e₁ : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp
  have e₂ : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp
  have a := hv h₁ _ e₁
  have b := hv h₂ _ e₂
  have c := hv h₁ _ e₂
  have d := hv h₂ _ e₁
  unfold jac
  calc _ ≤ ‖fderiv ℝ F₁ x (1, 0) * fderiv ℝ F₂ x (0, 1)‖ +
        ‖fderiv ℝ F₁ x (0, 1) * fderiv ℝ F₂ x (1, 0)‖ := norm_sub_le _ _
    _ = ‖fderiv ℝ F₁ x (1, 0)‖ * ‖fderiv ℝ F₂ x (0, 1)‖ +
        ‖fderiv ℝ F₁ x (0, 1)‖ * ‖fderiv ℝ F₂ x (1, 0)‖ := by rw [norm_mul, norm_mul]
    _ ≤ K * K + K * K := add_le_add (mul_le_mul a b (norm_nonneg _) K.2)
        (mul_le_mul c d (norm_nonneg _) K.2)
    _ = 2 * (K : ℝ) ^ 2 := by ring

theorem measurable_jac (F₁ F₂ : ℝ × ℝ → ℝ) : Measurable (jac F₁ F₂) := by
  unfold jac
  exact ((measurable_fderiv_apply_const ℝ F₁ _).mul (measurable_fderiv_apply_const ℝ F₂ _)).sub
    ((measurable_fderiv_apply_const ℝ F₁ _).mul (measurable_fderiv_apply_const ℝ F₂ _))

/-- The polar box. -/
noncomputable def box : Set (ℝ × ℝ) := Icc 0 (2 * π) ×ˢ Icc 0 1

theorem volume_box_ne_top : volume box ≠ ⊤ :=
  (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

theorem integrableOn_jac {K : NNReal} {F₁ F₂ : ℝ × ℝ → ℝ} (h₁ : LipschitzWith K F₁)
    (h₂ : LipschitzWith K F₂) : IntegrableOn (jac F₁ F₂) box :=
  Measure.integrableOn_of_bounded volume_box_ne_top
    (measurable_jac F₁ F₂).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_jac_le h₁ h₂))

/-- Fubini on the box: the set integral is the iterated interval integral. -/
theorem setIntegral_box {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g box) :
    ∫ x in box, g x = ∫ θ in (0 : ℝ)..2 * π, ∫ r in (0 : ℝ)..1, g (θ, r) := by
  rw [box, Measure.volume_eq_prod, setIntegral_prod g (by rwa [← Measure.volume_eq_prod]),
    integral_of_le two_pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  congr 1
  funext θ
  rw [integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- **Ivanov's bound on the polar box.** `n ≥ 2` Lipschitz functions with circle-distance
boundary values at equally spaced points, periodic in `θ`, constant at the centre, and with
`Σᵢ det D(fᵢ, fᵢ₊₁) ≤ 2πρ` a.e., force `2π(1 - 2/n) ≤ ∫_box ρ`. -/
theorem ivanov_polar_bound {n : ℕ} (hn : 2 ≤ n) {K : NNReal} (f : ℕ → ℝ × ℝ → ℝ)
    (hL : ∀ i ≤ n, LipschitzWith K (f i))
    (hb : ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * π), f i (θ, 0) = cdist (θ - i * (2 * π / n)))
    (hper : ∀ i ≤ n, ∀ r ∈ Icc (0 : ℝ) 1, f i (2 * π, r) = f i (0, r))
    (htop : ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * π), f i (θ, 1) = f i (0, 1))
    {ρ : ℝ × ℝ → ℝ} (hρ : IntegrableOn ρ box)
    (hpt : ∀ᵐ x ∂(volume.restrict box),
      ∑ i ∈ Finset.range n, jac (f i) (f (i + 1)) x ≤ 2 * π * ρ x) :
    2 * π * (1 - 2 / n) ≤ ∫ x in box, ρ x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set ε := 2 * π / n with hεdef
  have hε : 0 < ε := div_pos two_pi_pos hn0
  have hεπ : ε ≤ π := by
    rw [hεdef, div_le_iff₀ hn0]; nlinarith [pi_pos]
  have hint : ∀ i ∈ Finset.range n, IntegrableOn (jac (f i) (f (i + 1))) box := fun i hi =>
    integrableOn_jac (hL i (Finset.mem_range.1 hi).le) (hL (i + 1) (Finset.mem_range.1 hi))
  have hpair : ∀ i ∈ Finset.range n, ∫ x in box, jac (f i) (f (i + 1)) x = 2 * ε * (π - ε) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [setIntegral_box (hint i hi)]
    refine integral_jac_polar (hL i hi'.le) (hL (i + 1) hi') hε hεπ (a := i * ε)
      (hb i hi'.le) (fun θ hθ => ?_) (hper i hi'.le) (hper (i + 1) hi') (htop (i + 1) hi')
    rw [hb (i + 1) hi' θ hθ]
    push_cast
    ring_nf
  have hsum : ∫ x in box, (∑ i ∈ Finset.range n, jac (f i) (f (i + 1)) x) =
      n * (2 * ε * (π - ε)) := by
    rw [MeasureTheory.integral_finsetSum _ hint, Finset.sum_congr rfl hpair, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hle : ∫ x in box, (∑ i ∈ Finset.range n, jac (f i) (f (i + 1)) x) ≤
      ∫ x in box, 2 * π * ρ x :=
    setIntegral_mono_ae_restrict (integrable_finsetSum _ hint) (hρ.const_mul _) hpt
  rw [hsum, MeasureTheory.integral_const_mul] at hle
  have hval : (n : ℝ) * (2 * ε * (π - ε)) = 2 * π * (2 * π * (1 - 2 / n)) := by
    rw [hεdef]; field_simp
  rw [hval] at hle
  exact le_of_mul_le_mul_left hle two_pi_pos

end IvanovPolar

end
