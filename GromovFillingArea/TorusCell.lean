/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.TorusBoundary
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# The cell rule for the unit ramps

For a function `u` with a derivative at `s` and a non-integer value `u s`, the unit ramp
`clampc a ∘ u` has derivative `1` if `u s` lies in the active cell `(a, a + 1)` of `a`, and `0`
otherwise, times `u'(s)`. The active cell of a value is `cellOf x = ⌈x⌉ - 1` for `x > 0` and
`⌊x⌋` for `x ≤ 0`; for non-integer `x` this is `⌊x⌋`.

* `cellOf_eq_floor`: the two descriptions agree off the integers;
* `clampc_hasDerivAt`: the derivative of the ramp at a non-integer point;
* `clampc_comp_hasDerivAt`, `deriv_clampc_comp`: the chain rule.

At integer values the rule is not claimed here: the boundary functions are piecewise linear,
so those points form a finite set on each unit interval and do not contribute to the integrals.
-/

@[expose] public section

namespace TorusCell

open TorusBoundary Set Filter Topology

/-- The active cell of a value: `⌈x⌉ - 1` for `x > 0`, `⌊x⌋` otherwise. -/
noncomputable def cellOf (x : ℝ) : ℤ := if 0 < x then ⌈x⌉ - 1 else ⌊x⌋

theorem cellOf_eq_floor {x : ℝ} (hx : x ∉ Set.range (Int.cast : ℤ → ℝ)) :
    cellOf x = ⌊x⌋ := by
  unfold cellOf
  split_ifs with h
  · have := (Int.ceil_eq_floor_add_one_iff_notMem x).2 hx
    rw [this]
    ring
  · rfl

theorem clampc_hasDerivAt (a : ℤ) {x : ℝ} (hx : x ∉ Set.range (Int.cast : ℤ → ℝ)) :
    HasDerivAt (fun y => clampc a y) (if cellOf x = a then 1 else 0) x := by
  have hn1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hn2 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have hne : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne hn1 (fun h => hx ⟨⌊x⌋, h⟩)
  rw [cellOf_eq_floor hx]
  by_cases hEq : ⌊x⌋ = a
  · simp only [hEq, ↓reduceIte]
    have hcast : (a : ℝ) < x := by rw [← hEq]; exact hne
    have hcast2 : x < (a : ℝ) + 1 := by rw [← hEq]; exact hn2
    have hloc : (fun y => clampc a y) =ᶠ[𝓝 x] fun y => y - a := by
      filter_upwards [Ioo_mem_nhds hcast hcast2] with y hy
      have hy1 : (a : ℝ) < y := hy.1
      have hy2 : y < (a : ℝ) + 1 := hy.2
      unfold clampc
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    exact (((hasDerivAt_id' x).sub_const (a : ℝ)).congr_of_eventuallyEq hloc).congr_deriv
      (by simp)
  · simp only [hEq, ↓reduceIte]
    rcases lt_or_gt_of_ne hEq with hlt | hgt
    · -- `⌊x⌋ < a`, so `x < a`: the ramp is `0` near `x`
      have h' : (⌊x⌋ : ℝ) + 1 ≤ a := by exact_mod_cast (show ⌊x⌋ + 1 ≤ a by omega)
      have hcast : x < (a : ℝ) := by linarith
      have hloc : (fun y => clampc a y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hcast] with y hy
        have hy' : y < (a : ℝ) := hy
        unfold clampc
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hloc
    · -- `a < ⌊x⌋`, so `a + 1 < x`: the ramp is `1` near `x`
      have h' : (a : ℝ) + 1 ≤ ⌊x⌋ := by exact_mod_cast (show a + 1 ≤ ⌊x⌋ by omega)
      have hcast : (a : ℝ) + 1 < x := by linarith
      have hloc : (fun y => clampc a y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hcast] with y hy
        have hy' : (a : ℝ) + 1 < y := hy
        unfold clampc
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hloc

/-- The chain rule for the unit ramp at a non-integer value. -/
theorem clampc_comp_hasDerivAt (a : ℤ) {u : ℝ → ℝ} {s d : ℝ} (hu : HasDerivAt u d s)
    (hs : u s ∉ Set.range (Int.cast : ℤ → ℝ)) :
    HasDerivAt (fun t => clampc a (u t)) ((if cellOf (u s) = a then 1 else 0) * d) s :=
  HasDerivAt.comp s (h₂ := fun y : ℝ => clampc a y) (clampc_hasDerivAt a hs) hu

/-- **The cell rule.** -/
theorem deriv_clampc_comp (a : ℤ) {u : ℝ → ℝ} {s : ℝ} (hu : DifferentiableAt ℝ u s)
    (hs : u s ∉ Set.range (Int.cast : ℤ → ℝ)) :
    deriv (fun t => clampc a (u t)) s = (if cellOf (u s) = a then 1 else 0) * deriv u s :=
  (clampc_comp_hasDerivAt a hu.hasDerivAt hs).deriv

end TorusCell
