/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.OddCalibrationCeiling

/-!
# The optimal diagonal Fourier calibration

`scripts/conjecture_discovery.py` solves, for `n = 16 … 2048` boundary points, the exact
circulant LP over all weights `wᵢⱼ` of `∑ wᵢⱼ dxᵢ ∧ dxⱼ`; its optima (`5.3246` on the certified
meshes, i.e. `0.994` of `14 ζ(3)/π`) converge to `14 ζ(3) / π ≈ 5.3569`. The LP solution is
the *constant-modulus* weight pattern: every odd Fourier plane `k` carries weight `±1`, the largest
the comass bound `diagonalForm_le` allows.

This file records that structure, with proofs:

* `diagFlux w N = ∑_{k<N} wₖ · oddFourierBoundaryFlux k`, the flux of the diagonal form;
* **optimality in the family** (`diagFlux_le_of_abs_le_one`): for `|wₖ| ≤ 1` the flux is at most
  the flux of the all-ones form `optWeight`;
* **its value** `4 · diagFlux optWeight N → 14 ζ(3) / π` (`optimal_total`), strictly `< 2π`
  (`optimal_lt_two_pi`).

So the numerically optimal calibration is formalized *and* shown to stop short of Gromov's `2π`;
beating `14 ζ(3)/π` requires forms that are not diagonal in the Fourier planes (non-constant or
non-planar calibrations), which is outside this family.
-/

open MeasureTheory Metric Set

@[expose] public section

noncomputable section

/-- The optimal weight pattern: every odd Fourier plane has weight `1` (modulus saturated). -/
def optWeight (_k : ℕ) : ℝ := 1

/-- Flux of the diagonal form with weights `w` over the first `N` odd Fourier planes. -/
def diagFlux (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, w k * oddFourierBoundaryFlux k

theorem oddFourierBoundaryFlux_nonneg (k : ℕ) : 0 ≤ oddFourierBoundaryFlux k := by
  unfold oddFourierBoundaryFlux
  positivity

/-- **Optimality within the diagonal family.** Weights of modulus `≤ 1` (unit comass) never beat
the all-ones weights. -/
theorem diagFlux_le_of_abs_le_one {w : ℕ → ℝ} (hw : ∀ k, |w k| ≤ 1) (N : ℕ) :
    diagFlux w N ≤ diagFlux optWeight N := by
  unfold diagFlux
  refine Finset.sum_le_sum fun k _ => ?_
  have := oddFourierBoundaryFlux_nonneg k
  simp only [optWeight, one_mul]
  exact (mul_le_of_le_one_left this (le_trans (le_abs_self _) (hw k)))

/-- The optimal partial flux is the plain partial sum of the odd boundary fluxes. -/
theorem diagFlux_optWeight (N : ℕ) :
    diagFlux optWeight N = ∑ k ∈ Finset.range N, oddFourierBoundaryFlux k := by
  simp [diagFlux, optWeight]

/-- **Strictly below Gromov's `2π`:** every partial optimal bound `4 · diagFlux` is `< 2π`. -/
theorem optimal_lt_two_pi (N : ℕ) : 4 * diagFlux optWeight N < 2 * Real.pi := by
  rw [diagFlux_optWeight]
  exact partial_flux_lt_ceiling N

/-- Partial optimal fluxes are monotone in the number of modes. -/
theorem diagFlux_optWeight_mono : Monotone (diagFlux optWeight) := by
  refine monotone_nat_of_le_succ fun N => ?_
  rw [diagFlux_optWeight, diagFlux_optWeight, Finset.sum_range_succ]
  linarith [oddFourierBoundaryFlux_nonneg N]

/-- **Total optimal bound.** `4 ∑ₖ oddFourierBoundaryFlux k = 14 ζ(3) / π`, the supremum of
the partial optimal bounds, which stay below `2π`. -/
theorem optimal_total :
    4 * (∑' k : ℕ, oddFourierBoundaryFlux k) = 14 * (riemannZeta 3).re / Real.pi := by
  have hπ := Real.pi_ne_zero
  rw [tsum_oddFourierBoundaryFlux]
  field_simp
  ring

/-- The limit `14 ζ(3) / π` is strictly less than `2π`, so no diagonal calibration reaches it. -/
theorem optimal_total_lt_two_pi :
    4 * (∑' k : ℕ, oddFourierBoundaryFlux k) < 2 * Real.pi := by
  rw [optimal_total]
  exact fourier_ceiling_lt_two_pi

end

end
