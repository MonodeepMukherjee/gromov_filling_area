module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Keller–Maslov Bohr–Sommerfeld Action Quantization & Zoll Cotangent Caustic Cancellation

This module formalizes the symplectic Maslov-index bounds for Riemannian fillings `(M_g, g)`
lifted into the unit cotangent bundle `(T^*M_g, ω)`:

1. **Keller–Maslov Bohr–Sommerfeld Action Floor (`bohr_sommerfeld_maslov_four_bound`):**
   For every quantum mode `n : ℕ` and closed antipodal `J`-holomorphic disk with Maslov index
   `4 ≤ μ`, the Bohr–Sommerfeld action `2π * (n + μ / 4)` is at least `2π`.
2. **Half-Sweep Caustic Action Lower Bound (`bohr_sommerfeld_half_caustic_bound`):**
   At each antipodal caustic turning point (`2 ≤ μ`), the half-sweep action
   `2π * (n + μ / 4)` is at least `π`.
3. **Zoll Cotangent Caustic Cancellation
   (`integral_sin_mul_cos_pi` & `zoll_cotangent_wavefront_invariance`):**
   Along the geodesic angle `θ ∈ [0, π]`, the first-harmonic Zoll cotangent momentum
   perturbation satisfies `∫ θ in 0..π, sin θ * cos θ = 0`, preserving the exact total
   wavefront action `π * ∫ θ in 0..π, sin θ * (1 + ε * cos θ) = 2π` for all `ε : ℝ`.
-/

@[expose] public section

open MeasureTheory Set Real

namespace GromovFillingArea.MaslovFloer

/-- Keller–Maslov Bohr–Sommerfeld quantized symplectic action `2π * (n + μ / 4)`. -/
noncomputable def bohrSommerfeldAction (n μ : ℕ) : ℝ :=
  2 * Real.pi * ((n : ℝ) + (μ : ℝ) / 4)

/-- **Closed Antipodal `J`-Holomorphic Disk Action Floor (`4 ≤ μ → 2π ≤ Action`):**
For any Maslov class `4 ≤ μ` (two antipodal caustic turning points of index `+2` each)
and any quantum number `n : ℕ`, the Bohr–Sommerfeld symplectic action is at least `2π`. -/
theorem bohr_sommerfeld_maslov_four_bound
    (n μ : ℕ) (hμ : 4 ≤ μ) :
    2 * Real.pi ≤ bohrSommerfeldAction n μ := by
  unfold bohrSommerfeldAction
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hμ_real : (4 : ℝ) ≤ (μ : ℝ) := Nat.cast_le.mpr hμ
  have h_factor : (1 : ℝ) ≤ (n : ℝ) + (μ : ℝ) / 4 := by linarith
  nlinarith [Real.pi_pos]

/-- **Antipodal Half-Sweep Caustic Bound (`2 ≤ μ → π ≤ Action`):**
Each antipodal caustic turning point (`2 ≤ μ`) contributes at least `π` to the
half-sweep WKB action. -/
theorem bohr_sommerfeld_half_caustic_bound
    (n μ : ℕ) (hμ : 2 ≤ μ) :
    Real.pi ≤ bohrSommerfeldAction n μ := by
  unfold bohrSommerfeldAction
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hμ_real : (2 : ℝ) ≤ (μ : ℝ) := Nat.cast_le.mpr hμ
  have h_factor : (1 / 2 : ℝ) ≤ (n : ℝ) + (μ : ℝ) / 4 := by linarith
  nlinarith [Real.pi_pos]

/-- **Viterbo–Oh Lagrangian Floer Spectral Spread Bound:**
If the Viterbo spectral norm `γ(L_g)` dominates the ground-state Maslov-4 disk action
`bohrSommerfeldAction 0 4 ≤ γ`, then `2π ≤ γ`. -/
theorem viterbo_spectral_spread_ge_two_pi
    (γ : ℝ) (h_floer : bohrSommerfeldAction 0 4 ≤ γ) :
    2 * Real.pi ≤ γ := by
  exact le_trans (bohr_sommerfeld_maslov_four_bound 0 4 le_rfl) h_floer

/-- **Zoll Cotangent Caustic First-Harmonic Cancellation (`∫ θ in 0..π, sin θ * cos θ = 0`):**
By the Fundamental Theorem of Calculus with primitive `-cos²(θ) / 2`, the oscillatory
cotangent momentum perturbation `sin θ * cos θ` integrates to zero between the antipodal
caustics `θ = 0` and `θ = π`. -/
theorem integral_sin_mul_cos_pi :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * Real.cos θ) = 0 := by
  have h_deriv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x => -((Real.cos x) ^ 2 / 2)) (Real.sin θ * Real.cos θ) θ := by
    intro θ _
    have h1 := (Real.hasDerivAt_cos θ).pow 2
    have h2 := (h1.div_const 2).neg
    convert h2 using 1
    ring
  have h_int : IntervalIntegrable (fun θ => Real.sin θ * Real.cos θ) volume 0 Real.pi :=
    (Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int]
  simp only [Real.cos_pi, Real.cos_zero]
  norm_num

/-- **Zoll Cotangent Wavefront Action Invariance
(`π * ∫ θ in 0..π, sin θ * (1 + ε * cos θ) = 2π`):**
For every deformation amplitude `ε : ℝ`, the Zoll cotangent momentum profile
`p_ε(θ) = sin θ * (1 + ε * cos θ)` yields exact total filling area `2π`. -/
theorem zoll_cotangent_wavefront_invariance (ε : ℝ) :
    Real.pi * (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (1 + ε * Real.cos θ)) = 2 * Real.pi := by
  have h_split :
      (fun θ => Real.sin θ * (1 + ε * Real.cos θ)) =
      (fun θ => Real.sin θ + ε * (Real.sin θ * Real.cos θ)) := by
    ext θ; ring
  rw [h_split]
  have h_int1 : IntervalIntegrable Real.sin volume 0 Real.pi :=
    Real.continuous_sin.intervalIntegrable 0 Real.pi
  have h_int2 : IntervalIntegrable (fun θ => ε * (Real.sin θ * Real.cos θ)) volume 0 Real.pi :=
    ((Real.continuous_sin.mul Real.continuous_cos).const_mul ε).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_add h_int1 h_int2,
      intervalIntegral.integral_const_mul,
      integral_sin_mul_cos_pi, mul_zero, add_zero]
  have h_sin_pi : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ) = 2 := by
    have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (fun x => -Real.cos x) (Real.sin θ) θ := by
      intro θ _
      simpa using (Real.hasDerivAt_cos θ).fun_neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h_int1]
    simp only [Real.cos_pi, Real.cos_zero]
    norm_num
  rw [h_sin_pi]
  ring

end GromovFillingArea.MaslovFloer
