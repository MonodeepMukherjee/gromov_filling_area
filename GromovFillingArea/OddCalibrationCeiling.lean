/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.StokesCalibration
public import GromovFillingArea.ZetaBound
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Multi-mode odd-Fourier calibrations: comass bound and a strict ceiling below `2π`

Two facts about the Fourier-plane calibration route to Gromov's conjecture.

1. **Comass.** The diagonal `2`-form `ω = ∑ₖ wₖ dxₖ ∧ dyₖ` on `ℂ^K` (the sum of the Fourier-plane
   area forms with weights `wₖ`) has comass at most `max |wₖ|`
   (`diagonalForm_le`): `|∑ wₖ Im (conj uₖ vₖ)| ≤ W` whenever `∑|uₖ|² ≤ 1`, `∑|vₖ|² ≤ 1`.
   So `ω / max |wₖ|` is a legitimate unit-comass form.
2. **Ceiling.** With the sharp boundary radii `2 / ((2k+1)² π)` the total flux is
   `7 ζ(3) / (2π)` (`tsum_oddFourierBoundaryFlux`), i.e. the area bound `14 ζ(3) / π`.
   We prove this is *strictly below* `2π` (`fourier_ceiling_lt_two_pi`, from `ζ(3) < π²/7`),
   and every finite partial sum is strictly below it. Hence no choice of weights in *odd Fourier
   planes alone* reaches Gromov's `2π`: more modes only approach `14 ζ(3)/π ≈ 5.357 < 2π ≈ 6.283`.
-/

open MeasureTheory Metric Set

@[expose] public section

noncomputable section

/-- **Comass of the diagonal Fourier-plane form.** For `u, v : Fin K → ℂ` with
`∑ ‖uₖ‖² ≤ 1`, `∑ ‖vₖ‖² ≤ 1` and weights `|wₖ| ≤ W`, the pairing
`∑ wₖ Im (conj uₖ * vₖ)` is at most `W` in absolute value. -/
theorem diagonalForm_le {K : ℕ} (w : Fin K → ℝ) {W : ℝ} (hW : 0 ≤ W) (hw : ∀ k, |w k| ≤ W)
    (u v : Fin K → ℂ) (hu : ∑ k, ‖u k‖ ^ 2 ≤ 1) (hv : ∑ k, ‖v k‖ ^ 2 ≤ 1) :
    |∑ k, w k * ((starRingEnd ℂ (u k)) * v k).im| ≤ W := by
  have hterm : ∀ k, |w k * ((starRingEnd ℂ (u k)) * v k).im| ≤
      W * ((‖u k‖ ^ 2 + ‖v k‖ ^ 2) / 2) := by
    intro k
    rw [abs_mul]
    have h1 : |((starRingEnd ℂ (u k)) * v k).im| ≤ ‖u k‖ * ‖v k‖ := by
      have := Complex.abs_im_le_norm ((starRingEnd ℂ (u k)) * v k)
      rwa [norm_mul, RCLike.norm_conj] at this
    have h2 : ‖u k‖ * ‖v k‖ ≤ (‖u k‖ ^ 2 + ‖v k‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖u k‖ - ‖v k‖)]
    calc |w k| * |((starRingEnd ℂ (u k)) * v k).im|
        ≤ W * (‖u k‖ * ‖v k‖) :=
          mul_le_mul (hw k) h1 (abs_nonneg _) hW
      _ ≤ W * ((‖u k‖ ^ 2 + ‖v k‖ ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 hW
  calc |∑ k, w k * ((starRingEnd ℂ (u k)) * v k).im|
      ≤ ∑ k, |w k * ((starRingEnd ℂ (u k)) * v k).im| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, W * ((‖u k‖ ^ 2 + ‖v k‖ ^ 2) / 2) := Finset.sum_le_sum fun k _ => hterm k
    _ = W * ((∑ k, ‖u k‖ ^ 2 + ∑ k, ‖v k‖ ^ 2) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ W * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hW
        linarith
    _ = W := mul_one W

/-- `ζ(3) < π² / 7`: from `1 / n³ ≤ (1 / 2) / n² + [n = 1] / 2` and Basel. -/
theorem riemannZeta_three_re_lt : (riemannZeta 3).re < Real.pi ^ 2 / 7 := by
  rw [riemannZeta_three_re]
  have h2 : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 := hasSum_zeta_two.summable
  have h3 : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  set g : ℕ → ℝ := fun n => (1 / 2) * ((1 : ℝ) / (n : ℝ) ^ 2) + if n = 1 then 1 / 2 else 0
    with hg
  have hind : HasSum (fun n : ℕ => if n = 1 then (1 / 2 : ℝ) else 0) (1 / 2) := by
    simpa using hasSum_ite_eq (1 : ℕ) (1 / 2 : ℝ)
  have hgs : HasSum g (Real.pi ^ 2 / 12 + 1 / 2) := by
    have := (hasSum_zeta_two.mul_left (1 / 2)).add hind
    convert this using 1
    ring
  have hle : ∀ n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 ≤ g n := by
    intro n
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> norm_num [hg]
    · have hn1 : n ≠ 1 := by omega
      have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hpos : (0 : ℝ) < n := by linarith
      simp only [hg, hn1, ite_false, add_zero]
      rw [div_le_iff₀ (by positivity)]
      have : (1 / 2 : ℝ) * (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 3 = (n : ℝ) / 2 := by
        field_simp
      rw [this]
      linarith
  have hlt : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 ≤ Real.pi ^ 2 / 12 + 1 / 2 :=
    hgs.tsum_eq ▸ Summable.tsum_le_tsum hle h3 hgs.summable
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith [Real.pi_pos]

/-- **The Fourier-plane ceiling is strictly below Gromov's `2π`:** `14 ζ(3) / π < 2π`. -/
theorem fourier_ceiling_lt_two_pi : 14 * (riemannZeta 3).re / Real.pi < 2 * Real.pi := by
  have hπ := Real.pi_pos
  rw [div_lt_iff₀ hπ]
  have := riemannZeta_three_re_lt
  nlinarith

/-- Every partial sum of the odd boundary fluxes is strictly below the limit
`7 ζ(3) / (2π)`, hence strictly below `π / 2 · ...`: in `μH` units the partial bounds
`4 ∑ₖ<N flux` never reach `2π`. -/
theorem partial_flux_lt_ceiling (N : ℕ) :
    4 * ∑ k ∈ Finset.range N, oddFourierBoundaryFlux k < 2 * Real.pi := by
  have hπ := Real.pi_pos
  have hsum : Summable oddFourierBoundaryFlux := by
    have h : ∀ k : ℕ, oddFourierBoundaryFlux k =
        (4 / Real.pi) * (1 / (2 * (k : ℝ) + 1) ^ 3) := by
      intro k
      have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      unfold oddFourierBoundaryFlux
      field_simp
      ring
    rw [show oddFourierBoundaryFlux = fun k : ℕ =>
      (4 / Real.pi) * (1 / (2 * (k : ℝ) + 1) ^ 3) from funext h]
    refine Summable.mul_left _ ?_
    have : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3 :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h' := this.comp_injective (i := fun k : ℕ => 2 * k + 1)
      ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
    refine h'.congr fun k => ?_
    simp
  have hnn : ∀ k, 0 ≤ oddFourierBoundaryFlux k := fun k => by
    unfold oddFourierBoundaryFlux; positivity
  have hle : ∑ k ∈ Finset.range N, oddFourierBoundaryFlux k ≤ ∑' k, oddFourierBoundaryFlux k :=
    hsum.sum_le_tsum _ fun k _ => hnn k
  rw [tsum_oddFourierBoundaryFlux] at hle
  have h := fourier_ceiling_lt_two_pi
  have : 4 * ((7 * (riemannZeta 3).re) / (2 * Real.pi)) = 14 * (riemannZeta 3).re / Real.pi := by
    field_simp
    ring
  linarith

end

end
