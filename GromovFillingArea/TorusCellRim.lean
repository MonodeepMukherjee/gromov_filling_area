/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.TorusRim
public import GromovFillingArea.TorusCell

/-!
# The cell rule for the realized rim functions

The realized rim functions `TorusRim.interpZ i` are affine on each unit interval with slope
`uZ i (m + 1) - uZ i m = ±1`. Off the integers, they take non-integer values, and their unit
ramps have derivative `1` on the active cell and `0` elsewhere, times this slope
(`rim_clamp_deriv`).
-/

@[expose] public section

namespace TorusCellRim

open TorusRim TorusCell TorusObjective TorusBoundary Set Filter Topology

theorem tentZ_step_pm (n : ℤ) : tentZ (n + 1) - tentZ n = 1 ∨ tentZ (n + 1) - tentZ n = -1 := by
  unfold tentZ
  omega

theorem uZ_step_pm (i m : ℤ) : uZ i (m + 1) - uZ i m = 1 ∨ uZ i (m + 1) - uZ i m = -1 := by
  unfold uZ
  rw [show m + 1 - i = m - i + 1 by ring]
  have := tentZ_step_pm (m - i)
  omega

/-- On the open unit interval `(n, n+1)` the realized function is the affine map through its
integer values at `n` and `n+1`. -/
theorem interpZ_hasDerivAt {i : ℤ} {s : ℝ} (hs : s ∉ Set.range (Int.cast : ℤ → ℝ)) :
    HasDerivAt (interpZ i) ((uZ i (⌊s⌋ + 1) : ℝ) - uZ i ⌊s⌋) s := by
  have hn1 : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
  have hn2 : s < ⌊s⌋ + 1 := Int.lt_floor_add_one s
  have hne : (⌊s⌋ : ℝ) < s := lt_of_le_of_ne hn1 (fun h => hs ⟨⌊s⌋, h⟩)
  have hloc : interpZ i =ᶠ[𝓝 s] fun t => (uZ i ⌊s⌋ : ℝ) +
      ((uZ i (⌊s⌋ + 1) : ℝ) - uZ i ⌊s⌋) * (t - ⌊s⌋) := by
    filter_upwards [Ioo_mem_nhds hne hn2] with t ht
    have hf : ⌊t⌋ = ⌊s⌋ := Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩
    unfold interpZ
    rw [hf]
  have hd : HasDerivAt (fun t => (uZ i ⌊s⌋ : ℝ) +
      ((uZ i (⌊s⌋ + 1) : ℝ) - uZ i ⌊s⌋) * (t - ⌊s⌋)) ((uZ i (⌊s⌋ + 1) : ℝ) - uZ i ⌊s⌋) s := by
    have h := (((hasDerivAt_id' s).sub_const (⌊s⌋ : ℝ)).const_mul
      ((uZ i (⌊s⌋ + 1) : ℝ) - uZ i ⌊s⌋)).const_add (uZ i ⌊s⌋ : ℝ)
    simpa using h
  exact hd.congr_of_eventuallyEq hloc

theorem no_int_between {k m : ℤ} (h1 : (m : ℝ) < k) (h2 : (k : ℝ) < m + 1) : False := by
  have a1 : m < k := by exact_mod_cast h1
  have a2 : k < m + 1 := by exact_mod_cast h2
  omega

/-- Off the integers, the realized function takes non-integer values. -/
theorem interpZ_nonint {i : ℤ} {s : ℝ} (hs : s ∉ Set.range (Int.cast : ℤ → ℝ)) :
    interpZ i s ∉ Set.range (Int.cast : ℤ → ℝ) := by
  have hn1 : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
  have hn2 : s < ⌊s⌋ + 1 := Int.lt_floor_add_one s
  have hne : (⌊s⌋ : ℝ) < s := lt_of_le_of_ne hn1 (fun h => hs ⟨⌊s⌋, h⟩)
  rintro ⟨k, hk⟩
  have hval : interpZ i s = (uZ i ⌊s⌋ : ℝ) +
      ((uZ i (⌊s⌋ + 1) : ℝ) - uZ i ⌊s⌋) * (s - ⌊s⌋) := rfl
  rcases uZ_step_pm i ⌊s⌋ with h | h
  · have hc : (uZ i (⌊s⌋ + 1) : ℝ) - uZ i ⌊s⌋ = 1 := by exact_mod_cast h
    rw [hval, hc] at hk
    exact no_int_between (k := k) (m := uZ i ⌊s⌋) (by linarith) (by linarith)
  · have hc : (uZ i (⌊s⌋ + 1) : ℝ) - uZ i ⌊s⌋ = -1 := by exact_mod_cast h
    rw [hval, hc] at hk
    exact no_int_between (k := k - uZ i ⌊s⌋) (m := -1) (by push_cast; linarith)
      (by push_cast; linarith)

/-- **The cell rule for the realized rim functions.** -/
theorem rim_clamp_deriv (i a : ℤ) {s : ℝ} (hs : s ∉ Set.range (Int.cast : ℤ → ℝ)) :
    deriv (fun t => clampc a (interpZ i t)) s =
      (if cellOf (interpZ i s) = a then 1 else 0) *
        ((uZ i (⌊s⌋ + 1) : ℝ) - uZ i ⌊s⌋) := by
  rw [deriv_clampc_comp a (interpZ_hasDerivAt hs).differentiableAt (interpZ_nonint hs),
    (interpZ_hasDerivAt hs).deriv]

end TorusCellRim
