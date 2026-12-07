/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.NAnchorBound
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Conditional bridge: Züst's `ℓ∞ⁿ` calibration reduction ⇒ `μH[2]` lower bounds

`ZustReduction n A` is the **unproved, unverified hypothesis** (not an axiom) that the Züst
reduction `Fill ≥ (π/n)² · A` holds in Riemannian-area units, i.e. in Mathlib's `μH[2]` units
(`μH[2] = (4/π) · Area`) that every isometric filling has `μH[2] univ ≥ (4/π)(π/n)² A`.
The exact statement of the reduction was NOT checked against the source paper.

Combined with the finite LP values certified in `CertifiedZustN6M05` (`A₆ = 20`) and
`CertifiedZustN8M05` (`A₈ = 215/6`) this would give `μH[2] ≥ 20π/9 ≈ 6.981` and
`μH[2] ≥ 215π/96 ≈ 7.036`, both above the proved `2π²/3 ≈ 6.580`, still below `8`.
-/

open MeasureTheory Set

@[expose] public section

noncomputable section

/-- The Züst reduction as a hypothesis: every isometric filling has
`μH[2] univ ≥ (4/π) (π/n)² A`. -/
def ZustReduction (n : ℕ) (A : ℝ) : Prop :=
  ∀ (M : Type) [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M],
    Nonempty (IsometricFilling M) →
    ENNReal.ofReal (4 / Real.pi * (Real.pi / n) ^ 2 * A) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M)

theorem zust_closed_form (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : ℝ) :
    4 / Real.pi * (Real.pi / n) ^ 2 * A = 4 * Real.pi * A / (n : ℝ) ^ 2 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Under `ZustReduction 6 20`: `20π/9 ≤ μH[2] univ`. -/
theorem mu_ge_of_zust_six (h : ZustReduction 6 20) (M : Type) [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (F : IsometricFilling M) :
    ENNReal.ofReal (20 * Real.pi / 9) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  have := h M ⟨F⟩
  rwa [zust_closed_form 6 (by norm_num), show 4 * Real.pi * 20 / ((6 : ℕ) : ℝ) ^ 2 =
    20 * Real.pi / 9 by push_cast; ring] at this

/-- Under `ZustReduction 8 (215/6)`: `215π/96 ≤ μH[2] univ`. -/
theorem mu_ge_of_zust_eight (h : ZustReduction 8 (215 / 6)) (M : Type) [MetricSpace M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (F : IsometricFilling M) :
    ENNReal.ofReal (215 * Real.pi / 96) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  have := h M ⟨F⟩
  rwa [zust_closed_form 8 (by norm_num), show 4 * Real.pi * (215 / 6) / ((8 : ℕ) : ℝ) ^ 2 =
    215 * Real.pi / 96 by push_cast; ring] at this

/-- The conditional `n = 8` bound beats the proved `2π²/3`. -/
theorem two_pi_sq_div_three_lt_zust_eight : 2 * Real.pi ^ 2 / 3 < 215 * Real.pi / 96 := by
  have := Real.pi_pos
  have := Real.pi_lt_d2
  nlinarith

/-- ...but stays below `8`. -/
theorem zust_eight_lt_eight : 215 * Real.pi / 96 < 8 := by
  have := Real.pi_lt_d2
  linarith

end

end
