/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierCoverageCurve
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Analytic winding number = topological degree (M4, item 2)

Let `ι : S¹ → N` be a loop whose class is a product of squares in `π₁(N)`, and `g : N → ℂ`
continuous with `g (ι s) = z s` for a `C¹` curve `z`. If `y ∉ g(N)`, the direction map
`p ↦ (g p - y)/‖g p - y‖` is a map `N → S¹`. Its boundary degree equals the analytic
`windNumber z z' y`, because `φ s = arg (z 0 - y) + Im ∫₀ˢ z'/(z - y)` is a continuous lift
(`z s - y = (z 0 - y) exp (∫₀ˢ z'/(z - y))`). By the parity lemma the degree is even.

Consequence (`mem_range_of_windNumber_ne_zero`): for a dominated Fourier curve (`gap > 0`,
so `|windNumber| ≤ 1`), every point with nonzero winding number lies in `g(N)`.
-/

@[expose] public section

open MeasureTheory Set unitInterval TopologicalSurfaceFilling

namespace GromovFillingArea.FourierCoverage

open FourierJordan

/-- The log-derivative identity `z t - y = (z 0 - y) exp (∫₀ᵗ z'/(z - y))`. -/
theorem sub_eq_mul_exp_integral {z z' : ℝ → ℂ} (hz : ∀ s, HasDerivAt z (z' s) s)
    (hz' : Continuous z') {y : ℂ} (hy : ∀ s, z s ≠ y) (t : ℝ) :
    z t - y = (z 0 - y) * Complex.exp (∫ s in (0 : ℝ)..t, z' s / (z s - y)) := by
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun s => (hz s).continuousAt
  set h : ℝ → ℂ := fun s => z' s / (z s - y) with hh
  have hhc : Continuous h := hz'.div (hzc.sub continuous_const) fun s => sub_ne_zero.2 (hy s)
  set G : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, h s with hG
  have hGd : ∀ t, HasDerivAt G (h t) t := fun t =>
    (hhc.integral_hasStrictDerivAt 0 t).hasDerivAt
  set F : ℝ → ℂ := fun t => Complex.exp (-G t) * (z t - y) with hF
  have hFd : ∀ t, HasDerivAt F 0 t := by
    intro t
    have h1 := (((hGd t).neg).cexp).mul ((hz t).sub_const y)
    refine h1.congr_deriv ?_
    have hne : z t - y ≠ 0 := sub_ne_zero.2 (hy t)
    simp only [hh]
    field_simp
    ring
  have hconst : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun t => (hFd t).differentiableAt) (fun t => (hFd t).deriv) _ _
  have hG0 : G 0 = 0 := by simp [hG]
  simp only [hF, hG0, neg_zero, Complex.exp_zero, one_mul] at hconst
  change z t - y = (z 0 - y) * Complex.exp (G t)
  rw [← hconst, mul_comm, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    one_mul]

/-- Polar form: `(A e^G)/‖A e^G‖ = e^{i (arg A + Im G)}`. -/
theorem mul_exp_div_norm {A : ℂ} (hA : A ≠ 0) (G : ℂ) :
    A * Complex.exp G / (‖A * Complex.exp G‖ : ℂ) =
      Complex.exp (((Complex.arg A + G.im : ℝ) : ℂ) * Complex.I) := by
  have key : A * Complex.exp G = ((‖A‖ * Real.exp G.re : ℝ) : ℂ) *
      Complex.exp (((Complex.arg A + G.im : ℝ) : ℂ) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I A
    have h2 : Complex.exp G = (Real.exp G.re : ℂ) * Complex.exp ((G.im : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    rw [h2]
    push_cast
    rw [add_mul, Complex.exp_add]
    conv_lhs => rw [← h1]
    ring
  have hpos : 0 < ‖A‖ * Real.exp G.re := mul_pos (norm_pos_iff.2 hA) (Real.exp_pos _)
  rw [key, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have : ((‖A‖ * Real.exp G.re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp

/-- **Analytic winding number = boundary degree, hence even.** -/
theorem windNumber_even_of_notMem {N : Type*} [TopologicalSpace N] (ι : Circle2Pi → N)
    (hι : Continuous ι) (hrel : boundaryClass ι hι ∈ squares (FundamentalGroup N (ι 0)))
    {g : N → ℂ} (hg : Continuous g) {z z' : ℝ → ℂ} (hz : ∀ s, HasDerivAt z (z' s) s)
    (hz' : Continuous z') (hzg : ∀ s : ℝ, g (ι s) = z s) {y : ℂ} (hy : y ∉ range g) :
    ∃ k : ℤ, windNumber z z' y = k + k := by
  have hyN : ∀ p, g p - y ≠ 0 := fun p h => hy ⟨p, sub_eq_zero.1 h⟩
  have hzy : ∀ s, z s ≠ y := fun s h => hy ⟨ι s, (hzg s).trans h⟩
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun s => (hz s).continuousAt
  -- the direction map `N → S¹`
  set u : N → Circle := fun p => ⟨(g p - y) / (‖g p - y‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hyN p))])⟩
  have hu : Continuous u := by
    refine Continuous.subtype_mk ?_ _
    exact (hg.sub continuous_const).div
      (Complex.continuous_ofReal.comp (hg.sub continuous_const).norm)
      fun p => by exact_mod_cast norm_ne_zero_iff.2 (hyN p)
  set r : C(N, Circle2Pi) := ⟨fun p => AddCircle.homeomorphCircle'.symm (u p),
    AddCircle.homeomorphCircle'.symm.continuous.comp hu⟩
  -- the lift
  set h : ℝ → ℂ := fun s => z' s / (z s - y) with hh
  have hhc : Continuous h := hz'.div (hzc.sub continuous_const) fun s => sub_ne_zero.2 (hzy s)
  set φ : ℝ → ℝ := fun s => Complex.arg (z 0 - y) + (∫ t in (0 : ℝ)..s, h t).im with hφ
  have hφc : Continuous φ := by
    have : Continuous fun s => ∫ t in (0 : ℝ)..s, h t :=
      continuous_iff_continuousAt.2 fun s =>
        (hhc.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
    exact continuous_const.add (Complex.continuous_im.comp this)
  have hlift : ∀ s : ℝ, ((φ s : ℝ) : Circle2Pi) = r (ι s) := by
    intro s
    apply AddCircle.homeomorphCircle'.injective
    change AddCircle.homeomorphCircle' (φ s : Circle2Pi) =
      AddCircle.homeomorphCircle' (AddCircle.homeomorphCircle'.symm (u (ι s)))
    rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle'_apply_mk]
    apply Subtype.ext
    change Complex.exp ((φ s : ℂ) * Complex.I) = (g (ι s) - y) / (‖g (ι s) - y‖ : ℂ)
    rw [hzg, sub_eq_mul_exp_integral hz hz' hzy s,
      mul_exp_div_norm (sub_ne_zero.2 (hzy 0))]
  let f : C(I, ℝ) := ⟨fun t => φ (2 * Real.pi * t), hφc.comp (by fun_prop)⟩
  let γ : Path (r (ι 0)) (r (ι 0)) := (boundaryLoop ι hι).map r.continuous
  have hf : ((↑) : ℝ → Circle2Pi) ∘ f = γ := by
    funext t
    exact hlift _
  have hw := AddCircle.windingNumber_eq_div γ f hf
  have hmap : FundamentalGroup.map r (ι 0) (boundaryClass ι hι) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := rfl
  have hval : (f 1 - f 0) / (2 * Real.pi) = windNumber z z' y := by
    change (φ (2 * Real.pi * ((1 : I) : ℝ)) - φ (2 * Real.pi * ((0 : I) : ℝ))) /
      (2 * Real.pi) = _
    simp only [Icc.coe_one, Icc.coe_zero, mul_one, mul_zero, hφ, intervalIntegral.integral_same,
      Complex.zero_im, add_zero, add_sub_cancel_left]
    rfl
  obtain ⟨k, hk⟩ := even_windingNumber_map_boundaryClass ι hι hrel r
  refine ⟨k, ?_⟩
  rw [← hval, ← hw]
  rw [hmap] at hk
  exact_mod_cast hk

/-- **Image containment (M4, item 2).** For a dominated Fourier boundary curve, every point
with nonzero winding number is in the image of any continuous extension `g` over a filling
whose boundary class is a product of squares. -/
theorem mem_range_of_windNumber_ne_zero {N : Type*} [TopologicalSpace N] (ι : Circle2Pi → N)
    (hι : Continuous ι) (hrel : boundaryClass ι hι ∈ squares (FundamentalGroup N (ι 0)))
    {g : N → ℂ} (hg : Continuous g) {a : ℕ → ℂ} {m : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hm0 : m 0 = 1) (hgap : 0 < gap a m n) (hzg : ∀ s : ℝ, g (ι s) = curve a m n s)
    {y : ℂ} (hy : windNumber (curve a m n) (dcurve a m n) y ≠ 0) : y ∈ range g := by
  by_contra hyr
  obtain ⟨k, hk⟩ := windNumber_even_of_notMem ι hι hrel hg (hasDerivAt_curve a m n)
    (continuous_dcurve a m n) hzg hyr
  have hle := abs_windNumber_curve_le hn hm0 hgap (y := y)
    fun s hs => hyr ⟨ι s, (hzg s).trans hs⟩
  rw [hk] at hle hy
  have h1 : |((k + k : ℤ) : ℝ)| ≤ 1 := by push_cast; exact hle
  have h2 : |k + k| ≤ 1 := by exact_mod_cast h1
  have h3 : k = 0 := by rw [abs_le] at h2; omega
  exact hy (by rw [h3]; simp)

end GromovFillingArea.FourierCoverage
