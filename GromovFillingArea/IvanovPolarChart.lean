/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovPolarDisk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# M5, first part: the Lipschitz polar chart of the unit disk

For a filling modelled on the closed unit disk `D ⊂ ℂ` (with any metric for which the
boundary circle carries the standard circle distance), the polar chart
`chart (θ, r) = (1 - r) e^{iθ}` (with `r` clamped to `[0,1]`) sends the box
`[0,2π] × [0,1]` of `IvanovPolarAssembly` onto `D`: `r = 0` is the boundary circle and
`r = 1` the centre.

* `lipschitz_chart`: `chart` is `2`-Lipschitz on all of `ℝ × ℝ`.
* `CyclicFamily.ofChart`: if `fᵢ : ℂ → ℝ` are `K`-Lipschitz and restrict on the circle to the
  circle distance from `e^{2πi·i/n}`, then `fᵢ ∘ chart` satisfies the four structural fields
  of `IvanovPolarDisk.CyclicFamily`. Only the a.e. `cyclic` field is left as input; it is the
  pointwise content (unit gradients, M4a, and direction order, `PlanarMobius.dir_order_at`).
-/

open Set Complex Real IvanovPolarDisk IvanovPeriodic

@[expose] public section

noncomputable section

namespace IvanovPolarChart

/-- Clamp to `[0, 1]`. -/
def clamp01 (r : ℝ) : ℝ := max 0 (min 1 r)

theorem clamp01_lipschitz (a b : ℝ) : |clamp01 a - clamp01 b| ≤ |a - b| := by
  unfold clamp01
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by
      exact sub_nonneg.2 (max_le_max le_rfl (min_le_min le_rfl h))), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h)]
    rcases le_total 1 a with h1 | h1 <;> rcases le_total 1 b with h2 | h2 <;>
      rcases le_total 0 a with h3 | h3 <;> rcases le_total 0 b with h4 | h4 <;>
      simp [*] <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.2 (max_le_max le_rfl (min_le_min le_rfl h))),
      abs_of_nonneg (sub_nonneg.2 h)]
    rcases le_total 1 a with h1 | h1 <;> rcases le_total 1 b with h2 | h2 <;>
      rcases le_total 0 a with h3 | h3 <;> rcases le_total 0 b with h4 | h4 <;>
      simp [*] <;> linarith

theorem clamp01_mem (r : ℝ) : 0 ≤ clamp01 r ∧ clamp01 r ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp01_of_mem {r : ℝ} (h : r ∈ Icc (0 : ℝ) 1) : clamp01 r = r := by
  unfold clamp01; rw [min_eq_right h.2, max_eq_right h.1]

/-- The polar chart of the unit disk. -/
def chart (x : ℝ × ℝ) : ℂ := ((1 - clamp01 x.2 : ℝ) : ℂ) * exp (x.1 * I)

theorem norm_exp_sub_exp (a b : ℝ) : ‖exp (a * I) - exp (b * I)‖ ≤ |a - b| := by
  have h : exp (a * I) - exp (b * I) = exp (b * I) * (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; push_cast; ring_nf
  rw [h, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  simpa using norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

theorem norm_chart_le (x : ℝ × ℝ) : ‖chart x‖ ≤ 1 := by
  have := clamp01_mem x.2
  rw [chart, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]
  linarith

theorem lipschitz_chart : LipschitzWith 2 chart := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hu := clamp01_mem y.2
  have hx1 : |x.1 - y.1| ≤ dist x y := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hx2 : |x.2 - y.2| ≤ dist x y := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  rw [dist_eq_norm]
  have hsplit : chart x - chart y =
      ((clamp01 y.2 - clamp01 x.2 : ℝ) : ℂ) * exp (x.1 * I) +
        ((1 - clamp01 y.2 : ℝ) : ℂ) * (exp (x.1 * I) - exp (y.1 * I)) := by
    simp only [chart]; push_cast; ring
  rw [hsplit]
  calc ‖_ + _‖ ≤ |clamp01 y.2 - clamp01 x.2| + (1 - clamp01 y.2) * |x.1 - y.1| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
        · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left (norm_exp_sub_exp _ _) (by linarith)
    _ ≤ (2 : NNReal) * dist x y := by
        have h1 := clamp01_lipschitz y.2 x.2
        rw [abs_sub_comm y.2] at h1
        have h2 : (1 - clamp01 y.2) * |x.1 - y.1| ≤ |x.1 - y.1| := by
          nlinarith [abs_nonneg (x.1 - y.1)]
        push_cast; linarith

theorem chart_boundary (θ : ℝ) : chart (θ, 0) = exp (θ * I) := by
  simp [chart, clamp01]

theorem chart_centre (θ : ℝ) : chart (θ, 1) = 0 := by
  simp [chart, clamp01]

theorem chart_periodic (r : ℝ) : chart (2 * π, r) = chart (0, r) := by
  simp only [chart]
  congr 1
  push_cast
  rw [show (2 * π : ℂ) * I = 2 * π * I by ring, exp_two_pi_mul_I]; simp

/-- **The structural fields of a cyclic family from functions on the disk.** -/
def CyclicFamily.ofChart {n : ℕ} {ρ : ℝ × ℝ → ℝ} {K : NNReal} (f : ℕ → ℂ → ℝ)
    (hL : ∀ i ≤ n, LipschitzWith K (f i))
    (hb : ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * π), f i (exp (θ * I)) = cdist (θ - i * (2 * π / n)))
    (hcyc : ∀ᵐ x ∂(MeasureTheory.volume.restrict IvanovPolar.box),
      ∃ a b c d θ₀ : ℝ, ∃ α : ℕ → ℝ,
        ρ x = a * d - b * c ∧ 0 ≤ a * d - b * c ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≤ 2 * π) ∧
        α 0 = 0 ∧ α n = 0 ∧ (∀ j k, j < k → k < n → α j ≠ 0 → α k ≠ 0 → α j ≤ α k) ∧
        ∀ i ≤ n, IsFrameCovector (fderiv ℝ (f i ∘ chart) x)
          (IvanovPolygon.polar 1 (θ₀ + α i)) a b c d) :
    CyclicFamily n ρ where
  K := K * 2
  f := fun i => f i ∘ chart
  lipschitz := fun i hi => (hL i hi).comp lipschitz_chart
  boundary := fun i hi θ hθ => by
    simp only [Function.comp, chart_boundary]; exact hb i hi θ hθ
  periodic := fun i _ r _ => by simp only [Function.comp, chart_periodic]
  centre := fun i _ θ _ => by simp only [Function.comp, chart_centre]
  cyclic := hcyc

end IvanovPolarChart
