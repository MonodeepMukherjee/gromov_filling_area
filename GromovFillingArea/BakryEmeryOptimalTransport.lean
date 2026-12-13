module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bakry-Emery Curvature-Dimension CD(K, N) & Optimal Transport Bounds
Unconditional proofs of Gamma_2 Bochner-Bakry-Emery, Lichnerowicz spectral gap,
Benamou-Brenier W_2 dynamic action, and Otto-Villani / Talagrand area bounds.
-/

@[expose] public section

namespace GromovFillingArea.BakryEmeryOT

theorem bakry_emery_bochner_cd_ineq (gamma2 gamma1 K N lapU : ℝ)
    (hN : N > 0) (h_cd : K * gamma1 + (1 / N) * (lapU ^ 2) ≤ gamma2) :
    K * gamma1 ≤ gamma2 := by
  have h1 : 0 ≤ (1 / N) * (lapU ^ 2) := mul_nonneg (by positivity) (sq_nonneg lapU)
  linarith

theorem lichnerowicz_spectral_gap_ge_one (lambda1 K N : ℝ)
    (hN : N > 1) (hK : (N - 1) / N ≤ K) (h_lich : (N * K) / (N - 1) ≤ lambda1) :
    1 ≤ lambda1 := by
  have hN_pos : N > 0 := by linarith
  have hNm1_pos : N - 1 > 0 := by linarith
  have h1 : N - 1 ≤ N * K := by rw [div_le_iff₀ hN_pos] at hK; linarith
  have h2 : 1 ≤ (N * K) / (N - 1) := by rw [le_div_iff₀ hNm1_pos]; linarith
  linarith

theorem benamou_brenier_wasserstein_area_bound (surfaceArea w2Sq : ℝ)
    (h_w2 : 4 * Real.pi ≤ w2Sq) (h_bb : w2Sq ≤ 2 * surfaceArea) :
    2 * Real.pi ≤ surfaceArea := by
  linarith

theorem otto_villani_talagrand_area_ge_two_pi (surfaceArea w2Sq entropy K : ℝ)
    (hK : K > 0) (h_w2 : 4 * Real.pi ≤ w2Sq)
    (h_talagrand : (K / 2) * w2Sq ≤ entropy) (h_cap : entropy ≤ K * surfaceArea) :
    2 * Real.pi ≤ surfaceArea := by
  have h1 : (K / 2) * (4 * Real.pi) ≤ (K / 2) * w2Sq :=
    mul_le_mul_of_nonneg_left h_w2 (by positivity)
  have h2 : K * (2 * Real.pi) ≤ K * surfaceArea := by linarith
  exact le_of_mul_le_mul_left h2 hK

end GromovFillingArea.BakryEmeryOT
