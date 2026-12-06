/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ZetaBound
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Skeleton of the Chen–Li–Zhong `14 ζ(3) / π` bound

Scaffold for arXiv:2609.08251, Theorem 1.1 (`Area(M) ≥ 14 ζ(3) / π` for every Riemannian
isometric filling). The analytic and topological inputs (pointwise Jacobian estimate,
Jordan-curve traces, mod-2 coverage) are *hypotheses* of `FourierJordanInput`; everything
else is proved here:

* the boundary Fourier coefficient `ρ_n = 4 / (π n²)` (their Lemma 2.2),
* the orthogonal-mixing identity `∑ⱼ ∑ₖ mₖ uⱼₖ² ρₖ² = ∑ₖ mₖ ρₖ²`,
* the partial sums `π ∑ mₖ ρₖ² = (16 / π) ∑ 1 / (2k + 1)³` and the limit `14 ζ(3) / π`.
-/

open MeasureTheory intervalIntegral

@[expose] public section

noncomputable section

namespace FourierJordan

/-- The boundary radius `ρ_m = 4 / (π m²)` of the `m`-th Fourier mode. -/
def rho (m : ℕ) : ℝ := 4 / (Real.pi * (m : ℝ) ^ 2)

/-- Antiderivative of `(t - π/2) cos (n t)`. -/
theorem hasDerivAt_antideriv (n : ℕ) (hn : 0 < n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (t - Real.pi / 2) * Real.sin (n * t) / n + Real.cos (n * t) / n ^ 2)
      ((t - Real.pi / 2) * Real.cos (n * t)) t := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : HasDerivAt (fun t : ℝ => t - Real.pi / 2) 1 t := (hasDerivAt_id t).sub_const _
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (n * t)) (Real.cos (n * t) * n) t := by
    simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).sin
  have h3 : HasDerivAt (fun t : ℝ => Real.cos (n * t)) (-Real.sin (n * t) * n) t := by
    simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).cos
  have h4 := ((h1.mul h2).div_const (n : ℝ)).add (h3.div_const ((n : ℝ) ^ 2))
  convert h4 using 1
  field_simp
  ring

/-- **Lemma 2.2 (core integral).** `∫₀^π (t - π/2) cos (n t) dt = ((-1)^n - 1) / n²`. -/
theorem integral_shift_cos (n : ℕ) (hn : 0 < n) :
    ∫ t in (0 : ℝ)..Real.pi, (t - Real.pi / 2) * Real.cos (n * t) =
      ((-1 : ℝ) ^ n - 1) / (n : ℝ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_antideriv n hn t)]
  · simp [Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    field_simp
  · exact (by fun_prop : Continuous fun t : ℝ => (t - Real.pi / 2) * Real.cos (n * t))
      |>.intervalIntegrable _ _

/-- For odd `n` the integral equals `-2 / n²`. -/
theorem integral_shift_cos_odd (n : ℕ) (hn : Odd n) :
    ∫ t in (0 : ℝ)..Real.pi, (t - Real.pi / 2) * Real.cos (n * t) = -2 / (n : ℝ) ^ 2 := by
  have hpos : 0 < n := hn.pos
  rw [integral_shift_cos n hpos, hn.neg_one_pow]
  norm_num

/-- `(2 / π) * ∫₀^π (t - π/2) cos (n t) dt = -ρ_n` for odd `n` (their `z_n(γ s) = -ρ_n e^{ins}`). -/
theorem two_div_pi_mul_integral_eq_neg_rho (n : ℕ) (hn : Odd n) :
    2 / Real.pi * ∫ t in (0 : ℝ)..Real.pi, (t - Real.pi / 2) * Real.cos (n * t) = -rho n := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn.pos
  rw [integral_shift_cos_odd n hn, rho]
  field_simp
  ring

theorem rho_pos (m : ℕ) (hm : 0 < m) : 0 < rho m := by
  unfold rho
  have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

/-- `m * ρ_m = ρ_1 / m`, the identity that makes the frequency weights work. -/
theorem mul_rho (m : ℕ) (hm : 0 < m) : (m : ℝ) * rho m = rho 1 / m := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold rho
  field_simp
  simp

/-- The area enclosed by mode `m` of the Jordan curve: `π * m * ρ_m²`, the `m`-th summand
of Lemma 3.3. For odd `m = 2k+1` it equals `16 / (π m³)`. -/
theorem pi_mul_mul_rho_sq (m : ℕ) (hm : 0 < m) :
    Real.pi * ((m : ℝ) * rho m ^ 2) = 16 / Real.pi * (1 / (m : ℝ) ^ 3) := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hp := Real.pi_pos.ne'
  unfold rho
  field_simp
  norm_num

/-- Orthogonal mixing: the column sums of squares of an orthogonal matrix are `1`. -/
theorem col_sq_sum {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin N) ℝ) (k : Fin N) :
    ∑ j, U j k ^ 2 = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hU
  have := congrFun (congrFun h k) k
  simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using this

/-- **Orthogonal mixing identity** (end of Proposition 3.5). -/
theorem mixing_sum {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin N) ℝ) (c : Fin N → ℝ) :
    ∑ j, ∑ k, c k * U j k ^ 2 = ∑ k, c k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, col_sq_sum hU k, mul_one]

/-- Odd frequency `m_k = 2k + 1` (index from `0`). -/
def freq {N : ℕ} (k : Fin N) : ℕ := 2 * (k : ℕ) + 1

theorem freq_pos {N : ℕ} (k : Fin N) : 0 < freq k := Nat.succ_pos _

/-- The partial sum `π ∑_{k<N} m_k ρ_{m_k}² = (16/π) ∑_{k<N} 1/(2k+1)³`. -/
theorem partial_area_sum (N : ℕ) :
    ∑ k : Fin N, Real.pi * ((freq k : ℝ) * rho (freq k) ^ 2) =
      16 / Real.pi * ∑ k ∈ Finset.range N, 1 / (2 * (k : ℝ) + 1) ^ 3 := by
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun k => 16 / Real.pi * (1 / (2 * (k : ℝ) + 1) ^ 3))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pi_mul_mul_rho_sq _ (freq_pos k)]
  simp [freq]

/-- The odd cube series is summable. -/
theorem summable_odd_inv_cube : Summable fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 3 := by
  have hf : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h2 : Function.Injective (fun k : ℕ => 2 * k + 1) :=
    (add_left_injective 1).comp (mul_right_injective₀ two_ne_zero)
  refine (hf.comp_injective h2).congr fun k => ?_
  simp

/-- A bound valid for all partial sums passes to `14 ζ(3) / π`. -/
theorem le_of_forall_partial {A : ℝ}
    (h : ∀ N : ℕ, 16 / Real.pi * ∑ k ∈ Finset.range N, 1 / (2 * (k : ℝ) + 1) ^ 3 ≤ A) :
    14 * (riemannZeta 3).re / Real.pi ≤ A := by
  have hπ := Real.pi_pos
  have hs : ∑' k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 3 ≤ Real.pi / 16 * A := by
    refine Real.tsum_le_of_sum_range_le (fun k => by positivity) fun N => ?_
    have := h N
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at this
    nlinarith [this]
  rw [tsum_odd_inv_cube] at hs
  rw [div_le_iff₀ hπ]
  nlinarith [hs]

/-- Analytic and topological inputs of Chen–Li–Zhong §2–3, as an explicit hypothesis package.
For every `N` there is an orthogonal `U` and integrals `I j = ∫_M J₂ G_j` with
(Prop. 2.4) `∑ I j ≤ Area` and (Lemmas 3.3, 3.4) `I j ≥ π ∑ₖ mₖ ρₖ² uⱼₖ²`. -/
structure FourierJordanInput (Area : ℝ) : Prop where
  family : ∀ N : ℕ, ∃ (U : Matrix (Fin N) (Fin N) ℝ) (I : Fin N → ℝ),
    U ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧
    ∑ j, I j ≤ Area ∧
    ∀ j, Real.pi * ∑ k, (freq k : ℝ) * (U j k * rho (freq k)) ^ 2 ≤ I j

/-- **Proposition 3.5** from the hypothesis package. -/
theorem area_ge_partial {Area : ℝ} (H : FourierJordanInput Area) (N : ℕ) :
    16 / Real.pi * ∑ k ∈ Finset.range N, 1 / (2 * (k : ℝ) + 1) ^ 3 ≤ Area := by
  obtain ⟨U, I, hU, hI, hj⟩ := H.family N
  have h1 : ∑ j, Real.pi * ∑ k, (freq k : ℝ) * (U j k * rho (freq k)) ^ 2 ≤ Area :=
    (Finset.sum_le_sum fun j _ => hj j).trans hI
  have h2 : ∑ j, Real.pi * ∑ k, (freq k : ℝ) * (U j k * rho (freq k)) ^ 2 =
      Real.pi * ∑ k : Fin N, (freq k : ℝ) * rho (freq k) ^ 2 := by
    rw [← Finset.mul_sum]
    congr 1
    have := mixing_sum hU (fun k : Fin N => (freq k : ℝ) * rho (freq k) ^ 2)
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have h3 : Real.pi * ∑ k : Fin N, (freq k : ℝ) * rho (freq k) ^ 2 =
      16 / Real.pi * ∑ k ∈ Finset.range N, 1 / (2 * (k : ℝ) + 1) ^ 3 := by
    rw [← partial_area_sum, Finset.mul_sum]
  linarith

/-- **Theorem 1.1 (Chen–Li–Zhong), conditional on `FourierJordanInput`.** -/
theorem area_ge_fourier_constant {Area : ℝ} (H : FourierJordanInput Area) :
    14 * (riemannZeta 3).re / Real.pi ≤ Area :=
  le_of_forall_partial (area_ge_partial H)

end FourierJordan

end

end
