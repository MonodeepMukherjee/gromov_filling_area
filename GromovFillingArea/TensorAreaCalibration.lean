/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Tensor Area Calibration

Pointwise algebra of a 2x2 metric tensor and the bookkeeping parts of the
Gauss-Bonnet and tensor-network routes to Gromov's filling area conjecture.

Proved unconditionally here:
* `harmonic_le_sqrt_mul`: `2ab/(a+b) ≤ √(ab)` for eigenvalues `a, b > 0` (HM ≤ GM).
* `metric_harmonic_le_sqrt_det`: the same in terms of `det g`, `tr g`.
* `hopf_norm_sq_eq`: `|T|² = (tr g / 2)² - det g` for the trace-free Hopf part
  `T = (g₁₁ - g₂₂)/2 - i g₁₂`; hence `√det g ≤ tr g / 2` (`sqrt_det_le_half_trace`).
* `boundary_curvature_lower_bound`: from the Gauss-Bonnet identity (a hypothesis,
  not proved from Mathlib) and `∫K ≤ 0`, one gets `∫k_g ≥ 2π(1 - 2g)`.
* `cut_family_weight_bound`: `k` pairwise disjoint edge cuts of weight `≥ π` give
  total weight `≥ kπ`.

Not proved, and false as stated: `∫K ≤ 0` does NOT force `∫k_g ≥ 2π + 4πg`;
`gauss_bonnet_stronger_claim_fails` gives an algebraic counterexample. None of the
lemmas here yields `Area ≥ 2π` for a filling without an extra geometric hypothesis.
-/

@[expose] public section

namespace GromovFillingArea.TensorArea

open Finset

/-! ### (a) Metric tensor algebra -/

/-- AM-GM: `2√(ab) ≤ a + b` for `a, b ≥ 0`. -/
theorem two_sqrt_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  have hs := Real.sq_sqrt (mul_nonneg ha hb)
  have hn := Real.sqrt_nonneg (a * b)
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb,
    Real.sqrt_mul ha b, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Harmonic mean ≤ geometric mean for the eigenvalues of `g`. -/
theorem harmonic_le_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
  have hab : 0 < a + b := by linarith
  rw [div_le_iff₀ hab]
  have h := two_sqrt_mul_le_add ha.le hb.le
  have hs := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have hn := Real.sqrt_nonneg (a * b)
  nlinarith

/-- Determinant of a symmetric 2x2 metric tensor. -/
def metricDet (g₁₁ g₁₂ g₂₂ : ℝ) : ℝ := g₁₁ * g₂₂ - g₁₂ ^ 2

/-- Trace of a symmetric 2x2 metric tensor. -/
def metricTrace (g₁₁ g₂₂ : ℝ) : ℝ := g₁₁ + g₂₂

/-- Squared norm of the trace-free Hopf part `T = (g₁₁ - g₂₂)/2 - i g₁₂`. -/
noncomputable def hopfNormSq (g₁₁ g₁₂ g₂₂ : ℝ) : ℝ := ((g₁₁ - g₂₂) / 2) ^ 2 + g₁₂ ^ 2

theorem hopf_norm_sq_eq (g₁₁ g₁₂ g₂₂ : ℝ) :
    hopfNormSq g₁₁ g₁₂ g₂₂ = (metricTrace g₁₁ g₂₂ / 2) ^ 2 - metricDet g₁₁ g₁₂ g₂₂ := by
  unfold hopfNormSq metricTrace metricDet; ring

/-- Eigenvalues `λ₁, λ₂` with `λ₁ + λ₂ = tr g`, `λ₁ λ₂ = det g` give `2 det/tr ≤ √det`. -/
theorem metric_harmonic_le_sqrt_det {g₁₁ g₁₂ g₂₂ l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂)
    (htr : l₁ + l₂ = metricTrace g₁₁ g₂₂) (hdet : l₁ * l₂ = metricDet g₁₁ g₁₂ g₂₂) :
    2 * metricDet g₁₁ g₁₂ g₂₂ / metricTrace g₁₁ g₂₂ ≤
      Real.sqrt (metricDet g₁₁ g₁₂ g₂₂) := by
  rw [← htr, ← hdet, ← mul_assoc]; exact harmonic_le_sqrt_mul h₁ h₂

/-- The area density is bounded by the conformal factor: `√det g ≤ tr g / 2`,
with defect controlled by the Hopf norm. -/
theorem sqrt_det_le_half_trace {g₁₁ g₁₂ g₂₂ : ℝ} (h₁ : 0 ≤ g₁₁) (h₂ : 0 ≤ g₂₂) :
    Real.sqrt (metricDet g₁₁ g₁₂ g₂₂) ≤ metricTrace g₁₁ g₂₂ / 2 := by
  have htr : 0 ≤ metricTrace g₁₁ g₂₂ / 2 := by unfold metricTrace; linarith
  rw [Real.sqrt_le_left htr]
  have := hopf_norm_sq_eq g₁₁ g₁₂ g₂₂
  have : 0 ≤ hopfNormSq g₁₁ g₁₂ g₂₂ := by unfold hopfNormSq; positivity
  linarith

/-! ### (b) Gauss-Bonnet bookkeeping -/

/-- With the Gauss-Bonnet identity for a genus-`g` surface with one boundary circle as a
hypothesis, `∫K ≤ 0` gives `∫k_g ≥ 2π(1 - 2g)`. -/
theorem boundary_curvature_lower_bound {intK intKg : ℝ} (g : ℕ)
    (hGB : intK + intKg = 2 * Real.pi * (1 - 2 * g)) (hK : intK ≤ 0) :
    2 * Real.pi * (1 - 2 * g) ≤ intKg := by linarith

/-- The stronger claim `∫K ≤ 0 → ∫k_g ≥ 2π + 4πg` fails already for `g = 1`
with `∫K = 0`. -/
theorem gauss_bonnet_stronger_claim_fails :
    ∃ intK intKg : ℝ, intK + intKg = 2 * Real.pi * (1 - 2 * (1 : ℕ)) ∧ intK ≤ 0 ∧
      intKg < 2 * Real.pi + 4 * Real.pi * (1 : ℕ) := by
  refine ⟨0, -2 * Real.pi, by push_cast; ring, le_rfl, ?_⟩
  push_cast; nlinarith [Real.pi_pos]

/-! ### (c) Tensor-network cut bookkeeping -/

/-- If `k` pairwise disjoint edge cuts each have weight `≥ π`, the total weight is `≥ kπ`.
Disjointness and the per-cut bound are hypotheses. -/
theorem cut_family_weight_bound {E ι : Type*} [DecidableEq E] (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (cuts : Finset ι) (C : ι → Finset E)
    (hdisj : (cuts : Set ι).PairwiseDisjoint C) (hcut : ∀ i ∈ cuts, Real.pi ≤ ∑ e ∈ C i, w e)
    (total : Finset E) (hsub : cuts.biUnion C ⊆ total) :
    cuts.card * Real.pi ≤ ∑ e ∈ total, w e := by
  calc (cuts.card : ℝ) * Real.pi = ∑ _i ∈ cuts, Real.pi := by simp
    _ ≤ ∑ i ∈ cuts, ∑ e ∈ C i, w e := sum_le_sum hcut
    _ = ∑ e ∈ cuts.biUnion C, w e := (sum_biUnion hdisj).symm
    _ ≤ ∑ e ∈ total, w e := sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hw e)

/-- Two disjoint antipodal cuts of weight `≥ π` give total plaquette weight `≥ 2π`. -/
theorem two_cuts_two_pi {E : Type*} [DecidableEq E] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (A B total : Finset E) (hAB : Disjoint A B) (hA : Real.pi ≤ ∑ e ∈ A, w e)
    (hB : Real.pi ≤ ∑ e ∈ B, w e) (hsub : A ∪ B ⊆ total) :
    2 * Real.pi ≤ ∑ e ∈ total, w e := by
  have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hw e)
  rw [sum_union hAB] at h1
  linarith

end GromovFillingArea.TensorArea
