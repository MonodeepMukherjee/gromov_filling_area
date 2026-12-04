/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.LinearImageProjection
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Projection bound on nearly linear pieces

Let `g : ℝ² → ℓ^∞_3` approximate a linear map `A` on a set `B`, in Mathlib's sense
`ApproximatesLinearOn g A B δ`: `‖g x - g y - A (x - y)‖ ≤ δ ‖x - y‖` on `B`. This module
transfers the linear bound `LinearImageProjection.sum_abs_minor_mul_volume_le` to `g`.

The scale `δ` is assumed *good* for `A` (`GoodScale η A δ`):

* each coordinate-pair projection `π_k ∘ g` expands area by at most
  `|m_k(A)| + slack η A`, as `addHaar_image_le_mul_of_det_lt` provides for small `δ`;
* if `S(A) = Σ_k |m_k(A)| > η`, then `δ ‖u‖ ≤ η ‖A u‖`, so `g` is injective on `B` and the
  diameter of `A B` is controlled by that of `g B`.

Main results:

* `sum_volume_le_deg`: if `S(A) ≤ η`, then `Σ_k λ(π_k (g B)) ≤ 5η · λ(B)`;
* `sum_volume_le_nondeg`: if `S(A) > η` and `g B` has sup-diameter `≤ d`, then
  `Σ_k λ(π_k (g B)) ≤ (9/4 + 60η) d²` (for `η ≤ 1/4`);
* `injOn_of_goodScale`: in the second case `g` is injective on `B`.
-/

open MeasureTheory Set LinearImageProjection
open scoped NNReal Matrix

@[expose] public section

noncomputable section

namespace NearlyLinear

/-! ### Coordinate-pair projections as continuous linear maps -/

/-- `π_ij` as a continuous linear map. -/
def pairCLM (i j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (pairProj i j)

theorem pairCLM_apply (i j : Fin 3) (w : Fin 3 → ℝ) : pairCLM i j w = pairProj i j w := rfl

theorem pairProj_apply (i j : Fin 3) (w : Fin 3 → ℝ) : pairProj i j w = ![w i, w j] := by
  ext k
  fin_cases k <;> rfl

theorem norm_pairCLM_apply_le (i j : Fin 3) (w : Fin 3 → ℝ) : ‖pairCLM i j w‖ ≤ ‖w‖ := by
  rw [pairCLM_apply, pairProj_apply]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun k => ?_
  fin_cases k
  · simpa using norm_le_pi_norm w i
  · simpa using norm_le_pi_norm w j

theorem lipschitzWith_pairCLM (i j : Fin 3) : LipschitzWith 1 (pairCLM i j) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_pairCLM_apply_le i j _

/-! ### Matrices and minors of `A : ℝ² →L ℝ³` -/

/-- The matrix of a linear map `ℝ² → ℝ³`. -/
def mat (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 2) ℝ :=
  LinearMap.toMatrix' (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))

theorem mat_mulVec (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (u : Fin 2 → ℝ) :
    mat A *ᵥ u = A u := by
  rw [← Matrix.toLin'_apply, mat, Matrix.toLin'_toMatrix']
  rfl

theorem det_pairCLM_comp (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (i j : Fin 3) :
    ((pairCLM i j).comp A).det = minor (mat A) i j := by
  have h : (((pairCLM i j).comp A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
      (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = Matrix.toLin' ((mat A).submatrix ![i, j] id) := by
    apply LinearMap.ext
    intro u
    rw [← pairProj_toLin', Matrix.toLin'_apply, mat_mulVec]
    rfl
  rw [ContinuousLinearMap.det, h, LinearMap.det_toLin', minor]

/-- `S(A) = Σ_k |m_{k+1,k+2}(A)|`, the sum of the absolute `2 × 2` minors. -/
def minorSum (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : ℝ :=
  ∑ k : Fin 3, |minor (mat A) (k + 1) (k + 2)|

theorem minorSum_eq (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :
    minorSum A = |minor (mat A) 0 1| + |minor (mat A) 0 2| + |minor (mat A) 1 2| := by
  have h : minor (mat A) 2 0 = -minor (mat A) 0 2 := by
    rw [minor_eq, minor_eq]
    ring
  have e : minorSum A = |minor (mat A) 1 2| + |minor (mat A) 2 0| + |minor (mat A) 0 1| := by
    rw [minorSum, Fin.sum_univ_three]
    rfl
  rw [e, h, abs_neg]
  ring

theorem minorSum_nonneg (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : 0 ≤ minorSum A :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The additive slack in the area expansion of each projection. -/
def slack (η : ℝ) (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : ℝ :=
  η * minorSum A / 3 + η ^ 2

theorem slack_pos {η : ℝ} (hη : 0 < η) (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :
    0 < slack η A := by
  have := minorSum_nonneg A
  unfold slack
  positivity

/-! ### Good scales -/

/-- `f` expands the area of every set on which it approximates `L` at scale `δ` by at most
`m`. -/
def Expands (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (m : ℝ) (δ : ℝ≥0) : Prop :=
  ∀ (s : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Fin 2 → ℝ), ApproximatesLinearOn f L s δ →
    volume (f '' s) ≤ ENNReal.ofReal m * volume s

/-- A scale `δ` is good for `A` at tolerance `η`. -/
def GoodScale (η : ℝ) (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (δ : ℝ≥0) : Prop :=
  (∀ k : Fin 3, Expands ((pairCLM (k + 1) (k + 2)).comp A)
      (|minor (mat A) (k + 1) (k + 2)| + slack η A) δ) ∧
    (η < minorSum A → ∀ u, (δ : ℝ) * ‖u‖ ≤ η * ‖A u‖)

/-! ### Bounds on a piece -/

variable {g : (Fin 2 → ℝ) → Fin 3 → ℝ} {A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
  {B : Set (Fin 2 → ℝ)} {δ : ℝ≥0} {η : ℝ}

theorem approximatesLinearOn_pair (h : ApproximatesLinearOn g A B δ) (i j : Fin 3) :
    ApproximatesLinearOn (pairCLM i j ∘ g) ((pairCLM i j).comp A) B δ := by
  intro x hx y hy
  have e : (pairCLM i j ∘ g) x - (pairCLM i j ∘ g) y - ((pairCLM i j).comp A) (x - y) =
      pairCLM i j (g x - g y - A (x - y)) := by
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_sub]
  rw [e]
  exact (norm_pairCLM_apply_le i j _).trans (h x hx y hy)

/-- On a piece, `Σ_k λ(π_k (g B)) ≤ (S(A) + 3 · slack) λ(B)`. -/
theorem sum_volume_le_of_good (hgood : GoodScale η A δ) (h : ApproximatesLinearOn g A B δ)
    (hη : 0 ≤ η) :
    ∑ k : Fin 3, volume (pairCLM (k + 1) (k + 2) '' (g '' B)) ≤
      ENNReal.ofReal (minorSum A + 3 * slack η A) * volume B := by
  have hs : 0 ≤ slack η A := by
    have := minorSum_nonneg A
    unfold slack
    positivity
  calc ∑ k : Fin 3, volume (pairCLM (k + 1) (k + 2) '' (g '' B))
      ≤ ∑ k : Fin 3, ENNReal.ofReal (|minor (mat A) (k + 1) (k + 2)| + slack η A) *
          volume B := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [image_image]
        exact hgood.1 k B _ (approximatesLinearOn_pair h _ _)
    _ = ENNReal.ofReal (minorSum A + 3 * slack η A) * volume B := by
        rw [← Finset.sum_mul]
        congr 1
        rw [Fin.sum_univ_three, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), minorSum, Fin.sum_univ_three]
        congr 1
        ring

/-- **Degenerate pieces.** If `S(A) ≤ η ≤ 1`, the projections have total area
`≤ 5η · λ(B)`. -/
theorem sum_volume_le_deg (hgood : GoodScale η A δ) (h : ApproximatesLinearOn g A B δ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hS : minorSum A ≤ η) :
    ∑ k : Fin 3, volume (pairCLM (k + 1) (k + 2) '' (g '' B)) ≤
      ENNReal.ofReal (5 * η) * volume B := by
  refine (sum_volume_le_of_good hgood h hη0).trans ?_
  gcongr
  have := minorSum_nonneg A
  unfold slack
  nlinarith

/-- On a nondegenerate piece, `‖A (x - y)‖` is controlled by `‖g x - g y‖`. -/
theorem one_sub_mul_norm_le (hc : ∀ u, (δ : ℝ) * ‖u‖ ≤ η * ‖A u‖)
    (h : ApproximatesLinearOn g A B δ) {x y : Fin 2 → ℝ} (hx : x ∈ B) (hy : y ∈ B) :
    (1 - η) * ‖A (x - y)‖ ≤ ‖g x - g y‖ := by
  have h1 := h x hx y hy
  have h2 := hc (x - y)
  have h3 : ‖A (x - y)‖ ≤ ‖g x - g y‖ + ‖g x - g y - A (x - y)‖ := by
    calc ‖A (x - y)‖ = ‖(g x - g y) - (g x - g y - A (x - y))‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  nlinarith

theorem injOn_of_goodScale (hδ : 0 < δ) (hη : η < 1)
    (hc : ∀ u, (δ : ℝ) * ‖u‖ ≤ η * ‖A u‖) (h : ApproximatesLinearOn g A B δ) : InjOn g B := by
  intro x hx y hy hxy
  have h1 := one_sub_mul_norm_le hc h hx hy
  rw [hxy, sub_self, norm_zero] at h1
  have hA : ‖A (x - y)‖ = 0 := by nlinarith [norm_nonneg (A (x - y))]
  have h2 := hc (x - y)
  rw [hA, mul_zero] at h2
  have hδ' : (0 : ℝ) < δ := hδ
  have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

theorem minorSum_mul_volume_le (hc : ∀ u, (δ : ℝ) * ‖u‖ ≤ η * ‖A u‖) (hη : η < 1)
    (h : ApproximatesLinearOn g A B δ) {d : ℝ} (hd : 0 ≤ d)
    (hB : ∀ x ∈ B, ∀ y ∈ B, dist (g x) (g y) ≤ d) :
    ENNReal.ofReal (minorSum A) * volume B ≤ ENNReal.ofReal (9 / 4 * (d / (1 - η)) ^ 2) := by
  rw [minorSum_eq]
  have hη' : 0 < 1 - η := by linarith
  refine sum_abs_minor_mul_volume_le (mat A) B (div_nonneg hd hη'.le) fun u hu v hv k => ?_
  rw [mat_mulVec, mat_mulVec, ← Pi.sub_apply, ← map_sub]
  calc (A (u - v)) k ≤ ‖A (u - v)‖ := (Real.le_norm_self _).trans (norm_le_pi_norm _ k)
    _ ≤ d / (1 - η) := by
      rw [le_div_iff₀ hη']
      have h1 := one_sub_mul_norm_le hc h hu hv
      have h2 := hB u hu v hv
      rw [dist_eq_norm] at h2
      nlinarith

theorem const_le {η d : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 4) :
    (1 + 4 * η) * (9 / 4 * (d / (1 - η)) ^ 2) ≤ (9 / 4 + 60 * η) * d ^ 2 := by
  have hne : 1 - η ≠ 0 := by intro h; linarith
  have key : (1 + 4 * η) * (9 / 4) ≤ (9 / 4 + 60 * η) * (1 - η) ^ 2 := by
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 46 - 118 * η), pow_nonneg h0 3]
  have e : (d / (1 - η)) ^ 2 * (1 - η) ^ 2 = d ^ 2 := by
    rw [← mul_pow, div_mul_cancel₀ _ hne]
  rw [← e]
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg (d / (1 - η)))]

/-- **Nondegenerate pieces.** If `η < S(A)`, `0 < η ≤ 1/4` and `g B` has sup-diameter
`≤ d`, then `Σ_k λ(π_k (g B)) ≤ (9/4 + 60η) d²`. -/
theorem sum_volume_le_nondeg (hgood : GoodScale η A δ) (h : ApproximatesLinearOn g A B δ)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hS : η < minorSum A) {d : ℝ} (hd : 0 ≤ d)
    (hB : ∀ x ∈ B, ∀ y ∈ B, dist (g x) (g y) ≤ d) :
    ∑ k : Fin 3, volume (pairCLM (k + 1) (k + 2) '' (g '' B)) ≤
      ENNReal.ofReal ((9 / 4 + 60 * η) * d ^ 2) := by
  have hc := hgood.2 hS
  have hS0 := minorSum_nonneg A
  calc ∑ k : Fin 3, volume (pairCLM (k + 1) (k + 2) '' (g '' B))
      ≤ ENNReal.ofReal (minorSum A + 3 * slack η A) * volume B :=
        sum_volume_le_of_good hgood h hη0.le
    _ ≤ ENNReal.ofReal (1 + 4 * η) * (ENNReal.ofReal (minorSum A) * volume B) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
        gcongr
        unfold slack
        nlinarith
    _ ≤ ENNReal.ofReal (1 + 4 * η) * ENNReal.ofReal (9 / 4 * (d / (1 - η)) ^ 2) := by
        gcongr
        exact minorSum_mul_volume_le hc (by linarith) h hd hB
    _ ≤ ENNReal.ofReal ((9 / 4 + 60 * η) * d ^ 2) := by
        rw [← ENNReal.ofReal_mul (by linarith)]
        exact ENNReal.ofReal_le_ofReal (const_le hη0.le hη1)

end NearlyLinear
