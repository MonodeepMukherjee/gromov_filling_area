/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierJordanCurve

/-!
# Bridge: mixing-matrix rows give dominated Fourier curves

Row `j` of the mixing matrix `U` of `exists_mixing_matrix` defines the boundary trace
`G_j(γ s) = -∑ₖ u_{jk} ρ_{2k+1} e^{i(2k+1)s}` (Chen–Li–Zhong, Prop. 3.5). We show that

* its domination gap is positive (`gap_mixCoeff_pos`), so Lemma 3.3 applies, and
* its shoelace area is `π ∑ₖ mₖ (u_{jk} ρ_{mₖ})²` (`signedArea_mixCoeff`), exactly the quantity
  `FourierJordanInput` asks the Jacobian integral to dominate.
-/

@[expose] public section

noncomputable section

namespace FourierJordan

/-- Odd frequencies `2k + 1`. -/
def oddFreq (k : ℕ) : ℕ := 2 * k + 1

theorem oddFreq_injective : Function.Injective oddFreq := fun a b h => by
  unfold oddFreq at h
  omega

theorem oddFreq_pos (k : ℕ) : 0 < oddFreq k := by
  unfold oddFreq
  omega

/-- Coefficients `aₖ = -u_k ρ_{2k+1}` of the boundary trace of one mixed map. -/
def mixCoeff {n : ℕ} (u : Fin (n + 1) → ℝ) (k : ℕ) : ℂ :=
  if hk : k < n + 1 then ((-(u ⟨k, hk⟩ * rho (oddFreq k)) : ℝ) : ℂ) else 0

theorem norm_mixCoeff {n k : ℕ} (u : Fin (n + 1) → ℝ) (hk : k < n + 1) :
    ‖mixCoeff u k‖ = |u ⟨k, hk⟩| * rho (oddFreq k) := by
  unfold mixCoeff
  rw [dite_eq_left hk, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
    abs_of_pos (rho_pos _ (oddFreq_pos k))]

/-- The domination gap of row `u` equals `ρ₁ (|u₀| - ∑ₖ |u_{k+1}| / (2k + 3))`. -/
theorem gap_mixCoeff {n : ℕ} (u : Fin (n + 1) → ℝ) :
    gap (mixCoeff u) oddFreq (n + 1) =
      rho 1 * (|u 0| - ∑ k : Fin n, |u k.succ| / (2 * ((k : ℝ) + 1) + 1)) := by
  unfold gap
  have h0 : ‖mixCoeff u 0‖ = |u 0| * rho 1 := by
    have := norm_mixCoeff u (k := 0) (Nat.succ_pos n)
    simpa [oddFreq] using this
  rw [h0, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Finset.sum_range]
  have hterm : ∀ k : Fin n, (oddFreq (1 + (k : ℕ)) : ℝ) * ‖mixCoeff u (1 + (k : ℕ))‖ =
      rho 1 * (|u k.succ| / (2 * ((k : ℝ) + 1) + 1)) := by
    intro k
    have hk : 1 + (k : ℕ) < n + 1 := by have := k.isLt; omega
    rw [norm_mixCoeff u hk]
    have hs : (⟨1 + (k : ℕ), hk⟩ : Fin (n + 1)) = k.succ :=
      Fin.ext (by simp [Fin.val_succ, add_comm])
    rw [hs]
    have hm := mul_rho (oddFreq (1 + (k : ℕ))) (oddFreq_pos _)
    have hc : ((oddFreq (1 + (k : ℕ)) : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) + 1 := by
      unfold oddFreq
      push_cast
      ring
    rw [hc] at hm ⊢
    calc (2 * ((k : ℝ) + 1) + 1) * (|u k.succ| * rho (oddFreq (1 + (k : ℕ))))
        = |u k.succ| * ((2 * ((k : ℝ) + 1) + 1) * rho (oddFreq (1 + (k : ℕ)))) := by ring
      _ = |u k.succ| * (rho 1 / (2 * ((k : ℝ) + 1) + 1)) := by rw [hm]
      _ = _ := by ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum]
  ring

/-- **Domination of a mixed row**: the gap of the boundary trace is positive. -/
theorem gap_mixCoeff_pos {n : ℕ} (u : Fin (n + 1) → ℝ)
    (h : ∑ k : Fin n, |u k.succ| / (2 * ((k : ℝ) + 1) + 1) < |u 0|) :
    0 < gap (mixCoeff u) oddFreq (n + 1) := by
  rw [gap_mixCoeff]
  exact mul_pos (rho_pos 1 one_pos) (by linarith)

/-- The shoelace area of a mixed row is `π ∑ₖ mₖ (u_k ρ_{mₖ})²`. -/
theorem signedArea_mixCoeff {n : ℕ} (u : Fin (n + 1) → ℝ) :
    signedArea (mixCoeff u) oddFreq (n + 1) =
      Real.pi * ∑ k : Fin (n + 1), (freq k : ℝ) * (u k * rho (freq k)) ^ 2 := by
  rw [signedArea_eq _ oddFreq_injective, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_mixCoeff u k.isLt, mul_pow, sq_abs, ← mul_pow]
  rfl

/-- **Bridge theorem.** For every `n` there is an orthogonal matrix all of whose rows give
dominated trigonometric curves, with shoelace area `π ∑ₖ mₖ (u_{jk} ρ_{mₖ})²`. -/
theorem exists_dominated_rows (n : ℕ) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ, ∀ j : Fin (n + 1),
      0 < gap (mixCoeff (U j)) oddFreq (n + 1) ∧
      signedArea (mixCoeff (U j)) oddFreq (n + 1) =
        Real.pi * ∑ k : Fin (n + 1), (freq k : ℝ) * (U j k * rho (freq k)) ^ 2 := by
  obtain ⟨U, hU, hdom⟩ := exists_mixing_matrix n
  exact ⟨U, hU, fun j => ⟨gap_mixCoeff_pos (U j) (hdom j), signedArea_mixCoeff (U j)⟩⟩

end FourierJordan

end

end
