/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.WeightedProjectionBound
public import GromovFillingArea.StripSectionArea

/-!
# The two-orbit tilted projection family in `ℓ^∞_3`

For a direction `c ∈ ℝ³` with `c₂ ≠ 0`, `tiltP c : ℝ³ → ℝ²` is a linear projection whose
`2 × 2` minors are `(p₁₂, -p₀₂, p₀₁) = c`. By Cauchy–Binet, for `A : ℝ² → ℝ³`,
`det (tiltP c ∘ A) = c · N(A)` with `N = (m₁₂, -m₀₂, m₀₁)` the Cramer normal (`det_tiltP_comp`).

With the two `S₃`-orbits of `(-5, 3, 3)` (weight `1/82`) and `(-4, -3, -1)` (weight `2/75`),
the weighted determinant sum is exactly `hN N` (`wS_eq_hN`). So `StripSectionArea` gives the
per-plane bound with `κ = 1` (`planeBound`), and `WeightedProjection.projW_image_le` gives

* `projW_image_le_hausdorff`: for `g : ℝ² → ℓ^∞_3` Lipschitz and `K` compact,
  `Σ_c w_c λ(P_c (g K)) ≤ μH[2](g K)`.
-/

open MeasureTheory Set WeightedProjection
open scoped NNReal ENNReal Matrix

@[expose] public section

noncomputable section

namespace TiltedProjection

/-- The matrix of `tiltP c`: rows `(c₂, 0, -c₀)` and `(0, 1, -c₁/c₂)`. -/
def tiltM (c : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![c 2, 0, -c 0; 0, 1, -c 1 / c 2]

/-- The tilted projection with minor vector `c`. -/
def tiltP (c : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (tiltM c))

/-- Shorthand for the minors of the matrix of `A`. -/
abbrev mn (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (i j : Fin 3) : ℝ :=
  LinearImageProjection.minor (NearlyLinearN.mat A) i j

/-- **Cauchy–Binet.** `det (tiltP c ∘ A) = c₀ m₁₂ - c₁ m₀₂ + c₂ m₀₁`. -/
theorem det_tiltP_comp (c : Fin 3 → ℝ) (hc : c 2 ≠ 0) (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :
    ((tiltP c).comp A).det = c 0 * mn A 1 2 - c 1 * mn A 0 2 + c 2 * mn A 0 1 := by
  have h : (((tiltP c).comp A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
      (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = Matrix.toLin' (tiltM c * NearlyLinearN.mat A) := by
    apply LinearMap.ext
    intro u
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, NearlyLinearN.mat_mulVec]
    change Matrix.toLin' (tiltM c) (A u) = _
    rw [Matrix.toLin'_apply]
  rw [ContinuousLinearMap.det, h, LinearMap.det_toLin', Matrix.det_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_three, tiltM, LinearImageProjection.minor_eq]
  field_simp
  ring

/-- The nine directions: the `S₃`-orbits of `(-5, 3, 3)` and `(-4, -3, -1)`. -/
def dirs : Fin 9 → Fin 3 → ℝ :=
  ![![-5, 3, 3], ![3, -5, 3], ![3, 3, -5], ![-4, -3, -1], ![-4, -1, -3], ![-3, -4, -1],
    ![-3, -1, -4], ![-1, -4, -3], ![-1, -3, -4]]

/-- The weights `1/82` (first orbit) and `2/75` (second orbit). -/
def wts (k : Fin 9) : ℝ≥0 :=
  Real.toNNReal (if k.val < 3 then 1 / 82 else 2 / 75)

/-- The projection family. -/
def projs (k : Fin 9) : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) := tiltP (dirs k)

theorem coe_wts (k : Fin 9) : (wts k : ℝ) = if k.val < 3 then 1 / 82 else 2 / 75 := by
  rw [wts, Real.coe_toNNReal _ (by split_ifs <;> norm_num)]

theorem dirs_two_ne_zero (k : Fin 9) : dirs k 2 ≠ 0 := by
  fin_cases k <;> norm_num [dirs]

/-- The weighted determinant sum is `hN` of the Cramer normal. -/
theorem wS_eq_hN (A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :
    wS projs wts A = StripArea.hN (mn A 1 2) (-mn A 0 2) (mn A 0 1) := by
  have e : ∀ k, wdet projs A k =
      dirs k 0 * mn A 1 2 - dirs k 1 * mn A 0 2 + dirs k 2 * mn A 0 1 :=
    fun k => det_tiltP_comp _ (dirs_two_ne_zero k) A
  simp only [wS, e, coe_wts, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [dirs, StripArea.hN]
  ring_nf

/-- **Per-plane bound** for the tilted family, with `κ = 1`. -/
theorem planeBound : PlaneBound projs wts 1 := by
  intro A B d hd hB
  have hB' : ∀ u ∈ B, ∀ v ∈ B, ∀ k,
      (NearlyLinearN.mat A *ᵥ u) k - (NearlyLinearN.mat A *ᵥ v) k ≤ d := by
    intro u hu v hv k
    rw [NearlyLinearN.mat_mulVec, NearlyLinearN.mat_mulVec]
    calc A u k - A v k ≤ |(A u - A v) k| := by rw [Pi.sub_apply]; exact le_abs_self _
      _ ≤ ‖A u - A v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ k
      _ ≤ d := hB u hu v hv
  rw [wS_eq_hN, one_mul]
  by_cases hne : mn A 0 1 ≠ 0 ∨ mn A 0 2 ≠ 0 ∨ mn A 1 2 ≠ 0
  · have hV := StripSectionArea.volume_le_stripArea (NearlyLinearN.mat A) B hd hB' hne
    have halg := StripArea.hN_mul_stripArea_le (mn A 1 2) (-mn A 0 2) (mn A 0 1)
    change _ * StripSectionArea.sArea (mn A 1 2) (-mn A 0 2) (mn A 0 1) ≤ 1 at halg
    rw [StripSectionArea.sArea_neg2] at halg
    have hH : 0 ≤ StripArea.hN (mn A 1 2) (-mn A 0 2) (mn A 0 1) := by
      unfold StripArea.hN; positivity
    calc ENNReal.ofReal (StripArea.hN (mn A 1 2) (-mn A 0 2) (mn A 0 1)) * volume B
        ≤ ENNReal.ofReal (StripArea.hN (mn A 1 2) (-mn A 0 2) (mn A 0 1)) *
            ENNReal.ofReal (d ^ 2 *
              StripSectionArea.sArea (mn A 1 2) (mn A 0 2) (mn A 0 1)) := by gcongr
      _ = ENNReal.ofReal (StripArea.hN (mn A 1 2) (-mn A 0 2) (mn A 0 1) * (d ^ 2 *
              StripSectionArea.sArea (mn A 1 2) (mn A 0 2) (mn A 0 1))) :=
          (ENNReal.ofReal_mul hH).symm
      _ ≤ ENNReal.ofReal (d ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 halg)]
  · simp only [not_or, not_not] at hne
    obtain ⟨h1, h2, h3⟩ := hne
    rw [h1, h2, h3]
    simp [StripArea.hN]

/-- **Tilted projection inequality.** For `g : ℝ² → ℓ^∞_3` Lipschitz and `K` compact,
`Σ_c w_c λ(P_c (g K)) ≤ μH[2](g K)` over the two-orbit family. -/
theorem projW_image_le_hausdorff {g : (Fin 2 → ℝ) → Fin 3 → ℝ} {C : ℝ≥0}
    (hg : LipschitzWith C g) {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) :
    projW projs wts (g '' K) ≤ Measure.hausdorffMeasure 2 (g '' K) := by
  simpa using projW_image_le one_pos planeBound hg hK

end TiltedProjection
