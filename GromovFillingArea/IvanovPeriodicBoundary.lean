/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovBoundaryTerm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Ivanov route, M3a for every pair: the periodic boundary term

`IvanovBoundary.boundary_term_eq` computes Ivanov's rectangle term for the pair of boundary
points `0, ε`. Here we take the `2π`-periodic circle distance `cdist s = d_{S¹}(0, s)` and show
that the term is the same for every pair `a, a + ε`, by periodicity:

`∫₀^{2π} cdist (t - a) · ∂ₜ cdist (t - a - ε) dt = 2ε(π - ε)`.

* `cdist`: distance on the circle of length `2π` from `0` to `s`, as a periodic function on `ℝ`.
* `cdist_eq_circDist`: on `[0, 2π)`, `cdist (s - ε) = circDist ε s`.
* `boundary_term_shift`: the rectangle term for the pair `a, a + ε`.
-/

@[expose] public section

namespace IvanovPeriodic

open Real Set intervalIntegral IvanovBoundary

/-- Distance from `0` to `s` on the circle `ℝ / 2πℤ`. -/
noncomputable def cdist (s : ℝ) : ℝ := circDist 0 (toIcoMod two_pi_pos 0 s)

theorem cdist_periodic : Function.Periodic cdist (2 * π) := fun s => by
  simp only [cdist, toIcoMod_add_right]

theorem cdist_of_mem {s : ℝ} (hs : s ∈ Ico 0 (2 * π)) : cdist s = circDist 0 s := by
  rw [cdist, (toIcoMod_eq_self two_pi_pos).2 (by simpa using hs)]

/-- `cdist (s - ε)` is the circle distance from `ε` to `s ∈ [0, 2π)`. -/
theorem cdist_eq_circDist {ε s : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 2 * π) (hs : s ∈ Ico 0 (2 * π)) :
    cdist (s - ε) = circDist ε s := by
  rcases le_or_gt ε s with h | h
  · rw [cdist_of_mem ⟨by linarith, by linarith [hs.2]⟩]
    simp [circDist]
  · have hm : s - ε + 2 * π ∈ Ico 0 (2 * π) := ⟨by linarith [hs.1], by linarith⟩
    rw [← cdist_periodic, cdist_of_mem hm]
    simp only [circDist, sub_zero]
    rw [abs_of_nonneg hm.1, abs_of_neg (by linarith : s - ε < 0), min_comm]
    congr 1 <;> ring

theorem deriv_cdist_periodic : Function.Periodic (deriv cdist) (2 * π) := fun s => by
  have h : (fun x => cdist (x + 2 * π)) = cdist := funext cdist_periodic
  rw [← deriv_comp_add_const, h]

/-- The base case, rewritten with `cdist`. -/
theorem integral_cdist_base {ε : ℝ} (hε : 0 < ε) (hεπ : ε ≤ π) :
    ∫ t in (0 : ℝ)..2 * π, cdist t * deriv cdist (t - ε) = 2 * ε * (π - ε) := by
  rw [← boundary_term_eq hε hεπ]
  refine integral_congr_uIoo fun t ht => ?_
  rw [uIoo_of_le two_pi_pos.le] at ht
  have hev : (fun s => cdist (s - ε)) =ᶠ[nhds t] circDist ε :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
      (fun s hs => cdist_eq_circDist hε.le (by linarith [pi_pos]) ⟨hs.1.le, hs.2⟩)
  rw [cdist_of_mem ⟨ht.1.le, ht.2⟩, ← deriv_comp_sub_const, hev.deriv_eq]

/-- **M3a for the pair `a, a + ε`.** -/
theorem boundary_term_shift (a : ℝ) {ε : ℝ} (hε : 0 < ε) (hεπ : ε ≤ π) :
    ∫ t in (0 : ℝ)..2 * π, cdist (t - a) * deriv (fun s => cdist (s - (a + ε))) t =
      2 * ε * (π - ε) := by
  set H : ℝ → ℝ := fun u => cdist u * deriv cdist (u - ε) with hH
  have hHp : Function.Periodic H (2 * π) := fun u => by
    simp only [hH, cdist_periodic u, add_sub_right_comm, deriv_cdist_periodic (u - ε)]
  have hrw : ∀ t, cdist (t - a) * deriv (fun s => cdist (s - (a + ε))) t = H (t - a) := by
    intro t
    rw [deriv_comp_sub_const]
    simp only [hH]
    congr 2; ring
  simp_rw [hrw]
  rw [integral_comp_sub_right H a, ← integral_cdist_base hε hεπ]
  have := hHp.intervalIntegral_add_eq (0 - a) 0
  simp only [zero_add] at this
  rw [show 2 * π - a = 0 - a + 2 * π by ring, this]

end IvanovPeriodic

end
