/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.WindNumberInteger
public import Mathlib.Topology.UnitInterval

/-!
# Homotopy invariance of the analytic winding number

If `Z u` is a `C¹` family of closed curves, `c u` a continuous family of points, and
`Z u s ≠ c u` for `u ∈ [0, 1]`, then `windNumber (Z 0) _ (c 0) = windNumber (Z 1) _ (c 1)`:
the winding number is continuous in `u` and integer-valued.
-/

@[expose] public section

open MeasureTheory Set unitInterval

namespace FourierJordan

/-- A continuous integer-valued function on `[0, 1]` takes the same value at the ends. -/
theorem eq_of_continuous_isInt {W : I → ℝ} (hW : Continuous W)
    (hint : ∀ u, ∃ n : ℤ, W u = n) : W 0 = W 1 := by
  obtain ⟨a, ha⟩ := hint 0
  obtain ⟨b, hb⟩ := hint 1
  by_contra hne
  have key : ∀ {p q : I} {a b : ℤ}, W p = a → W q = b → a < b → False := by
    intro p q a b hp hq hab
    have hmem : ((a : ℝ) + 1 / 2) ∈ Icc (W p) (W q) := by
      rw [hp, hq]
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      constructor <;> linarith
    obtain ⟨u, hu⟩ := intermediate_value_univ p q hW hmem
    obtain ⟨m, hm⟩ := hint u
    rw [hm] at hu
    have h2 : (2 * m : ℝ) = 2 * a + 1 := by linarith
    have h3 : (2 * m : ℤ) = 2 * a + 1 := by exact_mod_cast h2
    omega
  rcases lt_trichotomy a b with h | h | h
  · exact key ha hb h
  · exact hne (by rw [ha, hb, h])
  · exact key hb ha h

theorem windNumber_homotopy {Z Z' : ℝ → ℝ → ℂ} {c : ℝ → ℂ}
    (hZ : ∀ u s, HasDerivAt (Z u) (Z' u s) s)
    (hZc : Continuous fun p : ℝ × ℝ => Z p.1 p.2)
    (hZc' : Continuous fun p : ℝ × ℝ => Z' p.1 p.2)
    (hper : ∀ u, Z u (2 * Real.pi) = Z u 0) (hc : Continuous c)
    (havoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, Z u s ≠ c u) :
    windNumber (Z 0) (Z' 0) (c 0) = windNumber (Z 1) (Z' 1) (c 1) := by
  set W : I → ℝ := fun u => windNumber (Z u) (Z' u) (c u) with hWdef
  have hW : Continuous W := by
    have hf : Continuous fun p : I × ℝ => Z' p.1 p.2 / (Z p.1 p.2 - c p.1) := by
      refine Continuous.div ?_ ?_ fun p => sub_ne_zero.2 (havoid p.1 p.1.2 p.2)
      · exact hZc'.comp (continuous_subtype_val.prodMap continuous_id)
      · exact (hZc.comp (continuous_subtype_val.prodMap continuous_id)).sub
          (hc.comp (continuous_subtype_val.comp continuous_fst))
    have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (u : I) (s : ℝ) => Z' u s / (Z u s - c u)) hf 0 (2 * Real.pi)
    unfold windNumber at hWdef
    rw [hWdef]
    exact (Complex.continuous_im.comp this).div_const _
  have hint : ∀ u : I, ∃ n : ℤ, W u = n := fun u =>
    windNumber_isInt (hZ u) (hZc'.comp (Continuous.prodMk_right (u : ℝ))) (hper u)
      (havoid u u.2)
  exact eq_of_continuous_isInt hW hint

end FourierJordan
