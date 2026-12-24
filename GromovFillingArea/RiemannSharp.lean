/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Sharp comparison of a continuous family of quadratic forms with the Euclidean one

A Riemannian metric in a chart is a family of symmetric `2 × 2` matrices `g(x)`, depending
continuously on the point. Where `g(x)` is close to the identity matrix, the quadratic form
`v ↦ ∑ g_ij v_i v_j` is within a factor `1 ± ε` of `|v|²`. This is the algebraic input to the
local comparison of Riemannian and Euclidean lengths.

* `quadForm_close`: a uniform bound `|g_ij - δ_ij| ≤ η` gives `|Q(g) v - |v|²| ≤ 2 η |v|²`;
* `quadForm_sandwich`: for `η` small, `(1 - ε) |v|² ≤ Q(g) v ≤ (1 + ε) |v|²`;
* `eventually_quadForm_sandwich`: the same for `g(x)` near `x₀`, where `g` is continuous at `x₀`
  with `g(x₀) = I`.
-/

@[expose] public section

namespace RiemannSharp

open Filter Topology

/-- The quadratic form of a symmetric-coefficient matrix on `Fin 2`. -/
def quadForm (g : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ) : ℝ :=
  ∑ i, ∑ j, g i j * v i * v j

/-- The squared Euclidean norm. -/
def sq (v : Fin 2 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2

/-- The identity matrix. -/
def one2 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

theorem quadForm_one2 (v : Fin 2 → ℝ) : quadForm one2 v = sq v := by
  simp [quadForm, one2, sq, Fin.sum_univ_two]
  ring

theorem quadForm_close {g : Fin 2 → Fin 2 → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hg : ∀ i j, |g i j - one2 i j| ≤ η) (v : Fin 2 → ℝ) :
    |quadForm g v - sq v| ≤ 2 * η * sq v := by
  have hdiff : quadForm g v - sq v = ∑ i, ∑ j, (g i j - one2 i j) * v i * v j := by
    rw [← quadForm_one2]
    simp only [quadForm, sub_mul, Finset.sum_sub_distrib]
  rw [hdiff]
  have hsum : |∑ i, ∑ j, (g i j - one2 i j) * v i * v j| ≤
      ∑ i, ∑ j, η * |v i| * |v j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg i j) (abs_nonneg _))
      (abs_nonneg _) |>.trans_eq' (by ring)
  have hcs : ∑ i, ∑ j, η * |v i| * |v j| ≤ 2 * η * sq v := by
    simp only [Fin.sum_univ_two, sq]
    have h0 := sq_abs (v 0)
    have h1 := sq_abs (v 1)
    nlinarith [sq_nonneg (|v 0| - |v 1|), abs_nonneg (v 0), abs_nonneg (v 1), mul_nonneg hη
      (sq_nonneg (|v 0| - |v 1|))]
  exact hsum.trans hcs

theorem quadForm_sandwich {g : Fin 2 → Fin 2 → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ i j, |g i j - one2 i j| ≤ ε / 4) (v : Fin 2 → ℝ) :
    (1 - ε) * sq v ≤ quadForm g v ∧ quadForm g v ≤ (1 + ε) * sq v := by
  have h := quadForm_close (by linarith) hg v
  have hs : 0 ≤ sq v := by unfold sq; positivity
  have hb := (abs_le.1 h)
  constructor <;> nlinarith [hb.1, hb.2]

/-- Near a point where `g = I`, the metric is within `ε` of the Euclidean one, uniformly in `v`. -/
theorem eventually_quadForm_sandwich {X : Type*} [TopologicalSpace X] {x₀ : X}
    {g : X → Fin 2 → Fin 2 → ℝ} (hgc : ContinuousAt g x₀) (hg₀ : g x₀ = one2) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ v : Fin 2 → ℝ,
      (1 - ε) * sq v ≤ quadForm (g x) v ∧ quadForm (g x) v ≤ (1 + ε) * sq v := by
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ i j, |g x i j - one2 i j| ≤ ε / 4 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hc : ContinuousAt (fun x => g x i j) x₀ :=
      (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hgc)
    have hlim : Tendsto (fun x => g x i j) (𝓝 x₀) (𝓝 (one2 i j)) := by
      have := hc.tendsto
      rw [hg₀] at this
      exact this
    have hball := Metric.tendsto_nhds.1 hlim (ε / 4) (by linarith)
    filter_upwards [hball] with x hx
    rw [Real.dist_eq] at hx
    exact hx.le
  filter_upwards [hev] with x hx
  intro v
  exact quadForm_sandwich hε.le hx v

end RiemannSharp
