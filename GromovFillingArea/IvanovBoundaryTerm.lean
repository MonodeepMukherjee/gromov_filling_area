/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Ivanov route, milestone M3a: the boundary term of two circle-distance functions

Ivanov §4 (arXiv:0910.2257): on the boundary circle of length `2π`, take `f = d(0, ·)` and
`g = d(ε, ·)` (intrinsic circle distances), `ε = 2π/n`. The loop `t ↦ (f t, g t)` bounds a
rectangle of area `2ε(π - ε)`, i.e. `∮ f dg = ∫₀^{2π} f(t) g'(t) dt = 2ε(π - ε)`. Summed
over the `n` consecutive pairs and divided by `2π`, this gives `I(f) = 2π(1 - 2/n)`.

* `circDist`: intrinsic distance on the circle of length `2π`, for angles in `[0, 2π]`.
* `boundary_term_eq`: `∫₀^{2π} circDist 0 t * deriv (circDist ε) t = 2ε(π - ε)`, `0 < ε ≤ π`.
* `ivanov_I_eq`: `(1/2π) · n · 2(2π/n)(π - 2π/n) = 2π(1 - 2/n)`.
-/

@[expose] public section

namespace IvanovBoundary

open Real Set intervalIntegral

/-- Intrinsic distance on the circle of length `2π` between angles `a, t ∈ [0, 2π]`. -/
noncomputable def circDist (a t : ℝ) : ℝ := min |t - a| (2 * π - |t - a|)

/-- On an open interval where `F` is affine, its integral is explicit. -/
theorem integral_piece {F : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, F t = c + d * t) :
    IntervalIntegrable F MeasureTheory.volume a b ∧
      ∫ t in a..b, F t = c * (b - a) + d * ((b ^ 2 - a ^ 2) / 2) := by
  have hEq : EqOn (fun t => c + d * t) F (uIoo a b) := by
    intro t ht
    rw [uIoo_of_le hab] at ht
    exact (h t ht).symm
  have hint : IntervalIntegrable (fun t => c + d * t) MeasureTheory.volume a b :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable a b
  refine ⟨hint.congr_uIoo hEq, ?_⟩
  have hlin : Continuous fun t : ℝ => d * t := continuous_const.mul continuous_id
  rw [← integral_congr_uIoo hEq, integral_add intervalIntegrable_const
    (hlin.intervalIntegrable a b), integral_const_mul,
    integral_id, integral_const, smul_eq_mul]
  ring

/-- `deriv` of a function that agrees with `t ↦ c + d t` on an open interval. -/
theorem deriv_piece {G : ℝ → ℝ} {a b c d t : ℝ} (ht : t ∈ Ioo a b)
    (h : ∀ s ∈ Ioo a b, G s = c + d * s) : deriv G t = d := by
  have hev : (fun s => c + d * s) =ᶠ[nhds t] G :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun s hs => (h s hs).symm)
  rw [← hev.deriv_eq]
  have : HasDerivAt (fun s => c + d * s) d t := by
    simpa using ((hasDerivAt_id t).const_mul d).const_add c
  exact this.deriv

/-- **M3a.** For `0 < ε ≤ π`, `∫₀^{2π} d(0,t) · ∂ₜ d(ε,t) dt = 2ε(π - ε)`: the area of
Ivanov's rectangle with vertices `(0,ε), (ε,0), (π,π-ε), (π-ε,π)`. -/
theorem boundary_term_eq {ε : ℝ} (hε : 0 < ε) (hεπ : ε ≤ π) :
    ∫ t in (0 : ℝ)..2 * π, circDist 0 t * deriv (circDist ε) t =
      2 * ε * (π - ε) := by
  have hπ := pi_pos
  set F := fun t => circDist 0 t * deriv (circDist ε) t with hF
  -- the four affine pieces
  have p1 := integral_piece (F := F) (c := 0) (d := -1) hε.le (fun t ht => by
    have hd : deriv (circDist ε) t = -1 := deriv_piece ht (c := ε) (d := -1)
      (fun s hs => by
        have h1 : |s - ε| = ε - s := by rw [abs_of_neg (by linarith [hs.2])]; ring
        simp only [circDist, h1]; rw [min_eq_left (by linarith [hs.1])]; ring)
    have h0 : circDist 0 t = t := by
      simp only [circDist, sub_zero, abs_of_pos ht.1]
      exact min_eq_left (by linarith [ht.2])
    simp only [hF, hd, h0]; ring)
  have p2 := integral_piece (F := F) (c := 0) (d := 1) hεπ (fun t ht => by
    have hd : deriv (circDist ε) t = 1 := deriv_piece ht (c := -ε) (d := 1)
      (fun s hs => by
        have h1 : |s - ε| = s - ε := abs_of_pos (by linarith [hs.1])
        simp only [circDist, h1]; rw [min_eq_left (by linarith [hs.2])]; ring)
    have h0 : circDist 0 t = t := by
      simp only [circDist, sub_zero, abs_of_pos (hε.trans ht.1)]
      exact min_eq_left (by linarith [ht.2])
    simp only [hF, hd, h0]; ring)
  have p3 := integral_piece (F := F) (a := π) (b := π + ε) (c := 2 * π) (d := -1)
    (by linarith) (fun t ht => by
    have hd : deriv (circDist ε) t = 1 := deriv_piece ht (c := -ε) (d := 1)
      (fun s hs => by
        have h1 : |s - ε| = s - ε := abs_of_pos (by linarith [hs.1])
        simp only [circDist, h1]; rw [min_eq_left (by linarith [hs.2])]; ring)
    have h0 : circDist 0 t = 2 * π - t := by
      simp only [circDist, sub_zero, abs_of_pos (hπ.trans ht.1)]
      exact min_eq_right (by linarith [ht.1])
    simp only [hF, hd, h0]; ring)
  have p4 := integral_piece (F := F) (a := π + ε) (b := 2 * π) (c := -2 * π) (d := 1)
    (by linarith) (fun t ht => by
    have hd : deriv (circDist ε) t = -1 := deriv_piece ht (c := 2 * π + ε) (d := -1)
      (fun s hs => by
        have h1 : |s - ε| = s - ε := abs_of_pos (by linarith [hs.1])
        simp only [circDist, h1]; rw [min_eq_right (by linarith [hs.1])]; ring)
    have h0 : circDist 0 t = 2 * π - t := by
      simp only [circDist, sub_zero, abs_of_pos (by linarith [ht.1] : (0 : ℝ) < t)]
      exact min_eq_right (by linarith [ht.1])
    simp only [hF, hd, h0]; ring)
  rw [← integral_add_adjacent_intervals p1.1 (p2.1.trans (p3.1.trans p4.1)),
    ← integral_add_adjacent_intervals p2.1 (p3.1.trans p4.1),
    ← integral_add_adjacent_intervals p3.1 p4.1, p1.2, p2.2, p3.2, p4.2]
  ring

/-- Ivanov's `I(f) = (1/2π) Σᵢ ∮ fᵢ dfᵢ₊₁` for `n ≥ 2` equally spaced points:
`n` equal terms `2(2π/n)(π - 2π/n)` give `2π(1 - 2/n)`. -/
theorem ivanov_I_eq {n : ℕ} (hn : 0 < n) :
    (1 / (2 * π)) * (n * (2 * (2 * π / n) * (π - 2 * π / n))) = 2 * π * (1 - 2 / n) := by
  have hπ := pi_pos.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end IvanovBoundary

end
