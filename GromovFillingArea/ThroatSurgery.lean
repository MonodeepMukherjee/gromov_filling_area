module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Throat surgery: the analytic core of the collar bound

On a conformal annulus of circumference `2 * π` let `f t` be the squared length of the level
circle at height `t`. Its area is at least `(1 / (2 * π)) * ∫ f`. Removing the part between two
levels and capping both ends with round hemispheres costs `(f a + f b) / (2 * π)`.

* `gronwall_collar`: if every cut costs at least `V`, the collar is exponentially large.
* `exists_cheap_cut`: hence some cut costs at most `(∫ f) / (exp X - 1)`.
* `exists_cheap_cap`: the same for a throat whose whole inner side is removed.
* `area_ge_of_cuts`: summing over disjoint collars gives `2 * π * (1 - exp (-X)) ≤ A`.

The geometric input (surgery does not shorten boundary distances, and the sharp bound in genus
at most one) is not formalized here; it enters `area_ge_of_cuts` as the hypothesis `h_filled`.
-/

@[expose] public section

namespace GromovFillingArea.ThroatSurgery

open Set intervalIntegral

/-- If `V + ∫ h` over `[0, s]` is at most `h s` for all `s` in `[0, X]`, then `∫ h` is at least
`V * (exp X - 1)`. -/
theorem gronwall_collar {h : ℝ → ℝ} (hh : Continuous h) {V X : ℝ} (hX : 0 ≤ X)
    (hV : ∀ s ∈ Icc 0 X, V + (∫ t in (0 : ℝ)..s, h t) ≤ h s) :
    V * (Real.exp X - 1) ≤ ∫ t in (0 : ℝ)..X, h t := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => (V + ∫ t in (0 : ℝ)..s, h t) * Real.exp (-s))
      (h s * Real.exp (-s) + (V + ∫ t in (0 : ℝ)..s, h t) * (Real.exp (-s) * (-1))) s := by
    intro s
    exact ((integral_hasDerivAt_right (hh.intervalIntegrable 0 s)
      (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt).const_add V).mul
      (hasDerivAt_neg s).exp
  have hmono : MonotoneOn (fun s => (V + ∫ t in (0 : ℝ)..s, h t) * Real.exp (-s))
      (Icc 0 X) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 X)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hd s).deriv]
    have h1 := hV s ⟨hs.1.le, hs.2.le⟩
    nlinarith [Real.exp_pos (-s)]
  have h2 := hmono (left_mem_Icc.2 hX) (right_mem_Icc.2 hX) hX
  simp only [integral_same, add_zero, neg_zero, Real.exp_zero, mul_one] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos X).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h3
  linarith

/-- Reflection: the integral over `[-s, s]` is that of `f t + f (-t)` over `[0, s]`. -/
theorem integral_symm {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    ∫ t in (0 : ℝ)..s, (f t + f (-t)) = ∫ t in (-s)..s, f t := by
  have hg : Continuous (fun t => f (-t)) := hf.comp continuous_neg
  rw [integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    integral_comp_neg, neg_zero, add_comm]
  exact integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

/-- **Cheap throat cut (capping one side).** Some level `s` has
`(f s - ∫ f over [0, s]) * (exp X - 1) ≤ ∫ f over [0, X]`. -/
theorem exists_cheap_cap {f : ℝ → ℝ} (hf : Continuous f) {X : ℝ} (hX : 0 ≤ X) :
    ∃ s ∈ Icc 0 X, (f s - ∫ t in (0 : ℝ)..s, f t) * (Real.exp X - 1) ≤
      ∫ t in (0 : ℝ)..X, f t := by
  have hc : Continuous (fun s => f s - ∫ t in (0 : ℝ)..s, f t) :=
    hf.sub (continuous_primitive (fun a b => hf.intervalIntegrable a b) 0)
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hX) hc.continuousOn
  refine ⟨s, hs, gronwall_collar hf hX ?_⟩
  intro r hr
  have := isMinOn_iff.1 hmin r hr
  linarith

/-- **Cheap handle cut.** On a collar `[-X, X]`, removing some `[-s, s]` and capping both ends
costs at most `(∫ f) / (exp X - 1)`. -/
theorem exists_cheap_cut {f : ℝ → ℝ} (hf : Continuous f) {X : ℝ} (hX : 0 ≤ X) :
    ∃ s ∈ Icc 0 X, (f s + f (-s) - ∫ t in (-s)..s, f t) * (Real.exp X - 1) ≤
      ∫ t in (-X)..X, f t := by
  obtain ⟨s, hs, h⟩ := exists_cheap_cap (hf.add (hf.comp continuous_neg)) hX
  refine ⟨s, hs, ?_⟩
  simp only [Pi.add_apply, Function.comp_apply] at h
  rwa [integral_symm hf, integral_symm hf] at h

/-- The exponential profile is extremal: every one-sided cut of `V * exp` costs exactly `V`. -/
theorem exp_profile_cost (V s : ℝ) :
    V * Real.exp s - ∫ t in (0 : ℝ)..s, V * Real.exp t = V := by
  rw [integral_const_mul, integral_exp, Real.exp_zero]
  ring

/-- **Area bookkeeping.** Disjoint collars of areas `a i` with total at most `A`, cut at costs
`v i ≤ a i / (exp X - 1)`, leave a filling of area `A + ∑ v i ≥ 2 * π`. Then
`2 * π * (1 - exp (-X)) ≤ A`, with no dependence on the number of collars. -/
theorem area_ge_of_cuts {ι : Type*} (S : Finset ι) (a v : ι → ℝ) {A X : ℝ} (hX : 0 < X)
    (h_cut : ∀ i ∈ S, v i * (Real.exp X - 1) ≤ a i) (h_disj : ∑ i ∈ S, a i ≤ A)
    (h_filled : 2 * Real.pi ≤ A + ∑ i ∈ S, v i) :
    2 * Real.pi * (1 - Real.exp (-X)) ≤ A := by
  have hE : 0 < Real.exp X - 1 := by linarith [Real.add_one_lt_exp hX.ne']
  have h1 : (∑ i ∈ S, v i) * (Real.exp X - 1) ≤ A := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum h_cut).trans h_disj
  have h2 : 2 * Real.pi * (Real.exp X - 1) ≤ A * Real.exp X := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-X)).le
  have h4 : Real.exp X * Real.exp (-X) = 1 := by rw [← Real.exp_add]; simp
  rw [mul_assoc A, h4, mul_one] at h3
  have h5 : 2 * Real.pi * (1 - Real.exp (-X)) =
      2 * Real.pi * (Real.exp X - 1) * Real.exp (-X) := by
    linear_combination (-(2 * Real.pi)) * h4
  exact h5.trans_le h3

end GromovFillingArea.ThroatSurgery
