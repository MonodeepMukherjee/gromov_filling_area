/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnStar

/-!
# Coarse Borsuk–Ulam for fillings (the `ε`-net / discrete width)

The discrete counterpart of `UrysohnFilling.exists_antipodal_eq`, for the `ε`-net graphs of
`MengerMetricBridge`: a function `φ : M → ℝ` (not necessarily continuous) that changes by at
most `c` across distance-`ε` steps (for instance a hop-Lipschitz potential on an `ε`-net,
extended to `M`) has an antipodal boundary pair whose values differ by at most `c`. So every
**coarse fibre** `{x | |φ x - t| ≤ c / 2}` of such a map has a member at distance `π` from
another.

* `exists_antipodal_close`: the statement above, using `2m` equally spaced boundary points with
  `π / m ≤ ε`.
-/

open Set Metric UrysohnStar

@[expose] public section

noncomputable section

namespace UrysohnCoarse

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Consecutive equally spaced angles `π i / m` are `π / m` apart on the circle. -/
theorem dist_angle_succ {m : ℕ} (hm : 0 < m) (i : ℕ) :
    dist (((Real.pi * (i + 1 : ℕ) / m : ℝ)) : Circle2Pi) ((Real.pi * i / m : ℝ) : Circle2Pi) =
      Real.pi / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : Real.pi * (i + 1 : ℕ) / m - Real.pi * i / m = Real.pi / m := by
    push_cast; field_simp; ring
  rw [dist_coe_coe_of_abs_le, hd, abs_of_pos (div_pos Real.pi_pos hm')]
  rw [hd, abs_of_pos (div_pos Real.pi_pos hm')]
  exact div_le_self Real.pi_pos.le h1

/-- **Coarse Borsuk–Ulam.** -/
theorem exists_antipodal_close (F : IsometricFilling M) (φ : M → ℝ) {ε c : ℝ} (hc : 0 ≤ c)
    (hφ : ∀ x y, dist x y ≤ ε → |φ x - φ y| ≤ c) {m : ℕ} (hm : 0 < m)
    (hε : Real.pi / m ≤ ε) :
    ∃ θ : Circle2Pi, |φ (F.ι θ) - φ (F.ι (θ + (Real.pi : Circle2Pi)))| ≤ c := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set g : ℕ → ℝ := fun i => φ (F.ι ((Real.pi * i / m : ℝ) : Circle2Pi)) with hg
  have hstep : ∀ i < 2 * m, |g (i + 1) - g i| ≤ c := fun i _ => hφ _ _ (by
    rw [F.isometry_ι.dist_eq, dist_angle_succ hm i]; exact hε)
  have hper : g (2 * m) = g 0 := by
    simp only [hg]
    congr 2
    rw [show Real.pi * ((2 * m : ℕ) : ℝ) / m = 2 * Real.pi by push_cast; field_simp,
      AddCircle.coe_period]
    simp
  obtain ⟨i, -, hi⟩ := UrysohnFilling.exists_small_antipodal_step hc hstep hper
  refine ⟨((Real.pi * i / m : ℝ) : Circle2Pi), ?_⟩
  have he : ((Real.pi * i / m : ℝ) : Circle2Pi) + (Real.pi : Circle2Pi) =
      ((Real.pi * (i + m : ℕ) / m : ℝ) : Circle2Pi) := by
    rw [← AddCircle.coe_add]
    congr 1
    push_cast
    field_simp
  rw [he]
  exact hi

end UrysohnCoarse

end

end
