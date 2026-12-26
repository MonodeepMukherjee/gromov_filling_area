/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.AreaInequality
public import GromovFillingArea.SU2Filling
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The area bound `2π min (l i * l j)` in `SU(2)`

`SU2Filling` shows that a filling of a great circle in `SU(2)` has area at least `2π m²`, where `m`
is the smallest factor by which the left-invariant metric stretches lengths. Here `m²` is replaced
by the smallest factor by which the metric stretches areas. For the squashed metric
`l₀² ω₀² + l₁² ω₁² + l₂² ω₂²` this is the smallest product `l i * l j` with `i ≠ j`, instead of the
smallest `l i ^ 2`.

## Results

* `ofReal_le_muH_range`, **the area bound**. Suppose that the metric stretches the area of every
  parallelogram at least by the factor `m`. Let `f : S → SU(2)` be a continuous map with a great
  circle as boundary values, such that the boundary circle is not a retract of `S`. Then
  `Area (f S) ≥ 2π m`, that is `8 m ≤ μH[2] (f S)` in Mathlib's normalization. There is no
  condition on distances in `SU(2)`.
* `forall_mul_norm_cross_le_squash_iff`: for a squashed metric the best factor `m` is the smallest
  product `l i * l j` with `i ≠ j`. `ofReal_min_le_muH_range_squash` is the bound for squashed
  metrics.
* `ofReal_min_le_muH_range_euler`: the bound for compact surfaces of every genus, orientable or
  not, and loops in Euler angles.
* `ofReal_min_le_muH_of_orientable_surface`: the bound for the area of a compact orientable
  Riemannian surface of any genus that maps to `SU(2)` without increasing distances.
* `eight_le_muH_of_orientable_surface`: if `l i * l j ≥ 1` for all `i ≠ j`, then such a surface has
  area at least `2π`. The loop may have shortcuts in `SU(2)`: see
  `exists_unit_speed_loop_with_shortcuts`.

## Proof

1. Let `p` be the orthogonal projection of `ℍ` to the plane of the great circle. Then `p (f S)`
   covers the unit disk, because otherwise `S` would retract to its boundary circle
   (`ball_subset_image_planeProj`).
2. In the round metric `p` multiplies areas at `q` by at most `√(1 - ‖y‖²)`, where `y = p q`
   (`norm_sq_cross_imVec`). In the given metric it multiplies them by at most `√(1 - ‖y‖²) / m`
   (`mul_norm_cross_le_of_inner_eq`).
3. The integral of `(1 - ‖y‖²)^(-1/2)` over the disk is `2π`, the area of a hemisphere. So
   `2π ≤ Area (f S) / m`.

The set `f S` need not have tangent planes, so the area formula does not apply in step 3. Instead,
near every point some linear map `T` of the plane makes `T ∘ p` almost `1`-Lipschitz, and `|det T|`
is the factor from step 2 (`exists_planeMap`, `exists_nhds_lipschitzOnWith`). This is enough for
`AreaInequality.lintegral_image_le`.
-/

open MeasureTheory Metric Set Filter Topology Manifold LeftInvariantSU2 LeftInvariantSU2.SU2
open scoped ENNReal NNReal Quaternion ContDiff Bundle

@[expose] public section

noncomputable section

namespace SU2AreaBound

open AreaInequality
open Hemisphere (inner_E3 norm_sq_E3)
open RiemannArea (Pl det_Cm)
open RiemannLength (Cm Cm_apply)

/-! ### Areas of parallelograms -/

/-- The cross product on `ℝ³`. Its norm is the area of the parallelogram spanned by `v` and `w`
(`norm_sq_cross`). -/
def cross (v w : V3) : V3 :=
  !₂[v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

@[simp] theorem cross_zero_apply (v w : V3) : cross v w 0 = v 1 * w 2 - v 2 * w 1 := rfl
@[simp] theorem cross_one_apply (v w : V3) : cross v w 1 = v 2 * w 0 - v 0 * w 2 := rfl
@[simp] theorem cross_two_apply (v w : V3) : cross v w 2 = v 0 * w 1 - v 1 * w 0 := rfl

/-- The Binet-Cauchy identity. -/
theorem inner_cross_cross (a b c d : V3) :
    inner ℝ (cross a b) (cross c d) = inner ℝ a c * inner ℝ b d - inner ℝ a d * inner ℝ b c := by
  simp only [inner_E3, cross_zero_apply, cross_one_apply, cross_two_apply]
  ring

/-- The norm of `v × w` is the area of the parallelogram:
`‖v × w‖² = ‖v‖² ‖w‖² - ⟪v, w⟫²`. -/
theorem norm_sq_cross (v w : V3) : ‖cross v w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ v w ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cross_cross, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm v w]
  ring

theorem norm_cross_le (v w : V3) : ‖cross v w‖ ≤ ‖v‖ * ‖w‖ :=
  le_of_sq_le_sq (by rw [norm_sq_cross, mul_pow]; linarith [sq_nonneg (inner ℝ v w)])
    (by positivity)

theorem cross_sub_smul (v w : V3) (t : ℝ) : cross v (w - t • v) = cross v w := by
  ext i; fin_cases i <;> simp <;> ring

/-- A linear map `T` of the plane with determinant `1 / ‖s₁ × s₂‖` that takes
`(⟪s₁, w⟫, ⟪s₂, w⟫)` to the coordinates of the projection of `w` to the plane of `s₁, s₂` in an
orthonormal basis. So `T` makes `w ↦ (⟪s₁, w⟫, ⟪s₂, w⟫)` a contraction. -/
theorem exists_normalization {s₁ s₂ : V3} (h : cross s₁ s₂ ≠ 0) :
    ∃ T : Pl →L[ℝ] Pl, T.det = ‖cross s₁ s₂‖⁻¹ ∧
      ∀ w : V3, ‖T !₂[inner ℝ s₁ w, inner ℝ s₂ w]‖ ≤ ‖w‖ := by
  set g := ‖cross s₁ s₂‖ with hg
  have hg0 : 0 < g := norm_pos_iff.2 h
  have ha0 : 0 < ‖s₁‖ := by
    refine norm_pos_iff.2 ?_
    rintro rfl
    exact h (by ext i; fin_cases i <;> simp)
  set a := ‖s₁‖ with ha
  set b : ℝ := inner ℝ s₁ s₂ with hb
  refine ⟨Cm ![![1 / a, 0], ![-(b / (a * g)), a / g]], ?_, fun w => ?_⟩
  · refine (det_Cm _).trans ?_
    simp
    field_simp
  · set y : ℝ := inner ℝ s₁ w with hy
    set z : ℝ := inner ℝ s₂ w with hz
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h1 : ‖Cm ![![1 / a, 0], ![-(b / (a * g)), a / g]] !₂[y, z]‖ ^ 2 =
        (y / a) ^ 2 + ((a ^ 2 * z - b * y) / (a * g)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Cm_apply, Cm_apply]
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      simp
      field_simp
      ring
    have h2 : g ^ 2 = a ^ 2 * ‖s₂‖ ^ 2 - b ^ 2 := norm_sq_cross s₁ s₂
    have h3 : ‖s₂‖ ^ 2 * y ^ 2 - 2 * b * y * z + a ^ 2 * z ^ 2 + inner ℝ (cross s₁ s₂) w ^ 2 =
        g ^ 2 * ‖w‖ ^ 2 := by
      rw [hg, ha, hb, hy, hz]
      simp only [norm_sq_E3, inner_E3, cross_zero_apply, cross_one_apply, cross_two_apply]
      ring
    have h4 : g ^ 2 * ((y / a) ^ 2 + ((a ^ 2 * z - b * y) / (a * g)) ^ 2) =
        ‖s₂‖ ^ 2 * y ^ 2 - 2 * b * y * z + a ^ 2 * z ^ 2 := by
      have h5 : g ^ 2 * ((y / a) ^ 2 + ((a ^ 2 * z - b * y) / (a * g)) ^ 2) =
          (g ^ 2 * y ^ 2 + (a ^ 2 * z - b * y) ^ 2) / a ^ 2 := by
        field_simp
      rw [h5, h2]
      field_simp
      ring
    rw [h1, ← mul_le_mul_iff_of_pos_left (pow_pos hg0 2), ← h3, h4]
    linarith [sq_nonneg (inner ℝ (cross s₁ s₂) w)]

section Transpose

variable {A : V3 ≃L[ℝ] V3} {r₁ r₂ s₁ s₂ : V3} {m : ℝ}

theorem inner_cross_eq (h₁ : ∀ v, inner ℝ r₁ v = inner ℝ s₁ (A v))
    (h₂ : ∀ v, inner ℝ r₂ v = inner ℝ s₂ (A v)) (v w : V3) :
    inner ℝ (cross r₁ r₂) (cross v w) = inner ℝ (cross s₁ s₂) (cross (A v) (A w)) := by
  rw [inner_cross_cross, inner_cross_cross, h₁, h₁, h₂, h₂]

/-- If `A` stretches areas at least by the factor `m`, then so does its transpose. Here `r₁` and
`r₂` are the images of `s₁` and `s₂` under the transpose. -/
theorem mul_norm_cross_le_of_inner_eq (hm : 0 ≤ m)
    (hA : ∀ v w, m * ‖cross v w‖ ≤ ‖cross (A v) (A w)‖)
    (h₁ : ∀ v, inner ℝ r₁ v = inner ℝ s₁ (A v)) (h₂ : ∀ v, inner ℝ r₂ v = inner ℝ s₂ (A v)) :
    m * ‖cross s₁ s₂‖ ≤ ‖cross r₁ r₂‖ := by
  rcases (norm_nonneg (cross s₁ s₂)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  have h3 := inner_cross_eq h₁ h₂ (A.symm s₁) (A.symm s₂)
  have h4 := hA (A.symm s₁) (A.symm s₂)
  rw [A.apply_symm_apply, A.apply_symm_apply] at h3 h4
  have h5 := (real_inner_le_norm _ _).trans' h3.ge
  rw [real_inner_self_eq_norm_sq] at h5
  refine le_of_mul_le_mul_right ?_ h0
  calc m * ‖cross s₁ s₂‖ * ‖cross s₁ s₂‖ = m * ‖cross s₁ s₂‖ ^ 2 := by ring
    _ ≤ m * (‖cross r₁ r₂‖ * ‖cross (A.symm s₁) (A.symm s₂)‖) := by gcongr
    _ = ‖cross r₁ r₂‖ * (m * ‖cross (A.symm s₁) (A.symm s₂)‖) := by ring
    _ ≤ ‖cross r₁ r₂‖ * ‖cross s₁ s₂‖ := by gcongr

theorem cross_ne_zero_of_inner_eq (h₁ : ∀ v, inner ℝ r₁ v = inner ℝ s₁ (A v))
    (h₂ : ∀ v, inner ℝ r₂ v = inner ℝ s₂ (A v)) (h : cross r₁ r₂ ≠ 0) : cross s₁ s₂ ≠ 0 := by
  intro h0
  have h3 := inner_cross_eq h₁ h₂ r₁ r₂
  rw [h0, inner_zero_left] at h3
  exact h (inner_self_eq_zero.1 h3)

/-- If `A` stretches lengths at least by the factor `m`, then it stretches areas at least by the
factor `m²`. So `ofReal_le_muH_range` contains `SU2Filling.ofReal_le_muH_range_of_mul_norm_le`. -/
theorem sq_mul_norm_cross_le (hm : 0 ≤ m) (hA : ∀ v, m * ‖v‖ ≤ ‖A v‖) (v w : V3) :
    m ^ 2 * ‖cross v w‖ ≤ ‖cross (A v) (A w)‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · have h0 : cross 0 w = 0 := by ext i; fin_cases i <;> simp
    rw [h0, norm_zero, mul_zero]
    exact norm_nonneg _
  have hAv : ‖A v‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero_iff A A.injective).2 hv)
  -- replace `w` by `w - t v`, so that `A v` and `A w` are orthogonal
  set t : ℝ := inner ℝ (A v) (A w) / ‖A v‖ ^ 2 with ht
  have h1 : inner ℝ (A v) (A (w - t • v)) = 0 := by
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ht,
      div_mul_cancel₀ _ (pow_ne_zero 2 hAv), sub_self]
  have h2 : ‖cross (A v) (A w)‖ = ‖A v‖ * ‖A (w - t • v)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [← cross_sub_smul (A v) (A w) t, ← map_smul, ← map_sub, norm_sq_cross, h1]
    ring
  calc m ^ 2 * ‖cross v w‖ = m ^ 2 * ‖cross v (w - t • v)‖ := by rw [cross_sub_smul]
    _ ≤ m ^ 2 * (‖v‖ * ‖w - t • v‖) := by gcongr; exact norm_cross_le _ _
    _ = (m * ‖v‖) * (m * ‖w - t • v‖) := by ring
    _ ≤ ‖A v‖ * ‖A (w - t • v)‖ := by
        gcongr
        · exact hA v
        · exact hA _
    _ = _ := h2.symm

end Transpose

/-! ### Linear functions on `SU(2)` near a point -/

section Local

variable {A : V3 ≃L[ℝ] V3} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the differential of a linear map `Φ` is bounded by `C` in the ball of radius `L` about `y`,
then `Φ` moves points of this ball at distance less than `L` from `y` by at most `C L`. -/
theorem norm_sub_le_of_dist_lt (Φ : ℍ →L[ℝ] F) {C L : ℝ} (hC : 0 ≤ C) {y z : SU2 A}
    (hL : dist y z < L)
    (h : ∀ q : SU2 A, dist y q ≤ L → ∀ v, ‖Φ (q * ofVec v)‖ ≤ C * ‖A v‖) :
    ‖Φ z - Φ y‖ ≤ C * L := by
  have hL0 : 0 < L := dist_nonneg.trans_lt hL
  have hr : riemannianEDist (𝓡 3) y z < ENNReal.ofReal L := by
    rw [← edist_eq, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hL0).2 hL
  -- a path of length less than `L` stays in the ball
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  have hdist : ∀ t ∈ Icc (0 : ℝ) 1, dist y (γ t) ≤ L := by
    intro t ht
    have h2 : edist y (γ t) ≤ ENNReal.ofReal L :=
      (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl ht.1).trans
        ((pathELength_mono le_rfl ht.2).trans hlen.le)
    rw [edist_dist] at h2
    exact (ENNReal.ofReal_le_ofReal_iff hL0.le).1 h2
  have hc := contDiffOn_val hγ
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin (fun r => Φ (γ r)) (Icc 0 1) t‖ₑ ≤ ENNReal.ofReal C *
        ‖A (imVec (star (γ t : ℍ) * derivWithin (fun r => (γ r : ℍ)) (Icc 0 1) t))‖ₑ := by
    intro t ht
    have hu1 := uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht
    have hmd := hγ.mdifferentiableOn one_ne_zero t ht
    have h2 : derivWithin (fun r => Φ (γ r)) (Icc 0 1) t =
        Φ (derivWithin (fun r => (γ r : ℍ)) (Icc 0 1) t) :=
      (Φ.hasFDerivAt.comp_hasDerivWithinAt t
        (hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt).derivWithin hu1
    have h3 := h (γ t) (hdist t ht)
      (imVec (star (γ t : ℍ) * derivWithin (fun r => (γ r : ℍ)) (Icc 0 1) t))
    rw [SU2Filling.ofVec_imVec (re_star_mul_derivWithin hmd hu1), ← mul_assoc, val_mul_star_val,
      one_mul] at h3
    rw [h2, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal h3
  have hfin : ENNReal.ofReal ‖Φ z - Φ y‖ ≤ ENNReal.ofReal (C * L) := by
    calc ENNReal.ofReal ‖Φ z - Φ y‖ = ‖Φ (γ 1) - Φ (γ 0)‖ₑ := by rw [h0, h1, ofReal_norm]
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (fun r => Φ (γ r)) (Icc 0 1) t‖ₑ :=
        eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
          (Φ.contDiff.comp_contDiffOn hc) zero_le_one
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal C *
          ‖A (imVec (star (γ t : ℍ) * derivWithin (fun r => (γ r : ℍ)) (Icc 0 1) t))‖ₑ :=
        setLIntegral_mono' measurableSet_Icc hder
      _ = ENNReal.ofReal C * pathELength (𝓡 3) γ 0 1 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, pathELength_eq zero_lt_one hγ]
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal L := by gcongr
      _ = _ := (ENNReal.ofReal_mul hC).symm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin

/-- A bound for the differential of `Φ` at `x` persists near `x`, with a constant `C > 1`. -/
theorem exists_ball_norm_le (Φ : ℍ →L[ℝ] F) {x : SU2 A} (h : ∀ v, ‖Φ (x * ofVec v)‖ ≤ ‖A v‖)
    {C : ℝ} (hC : 1 < C) :
    ∃ δ > 0, ∀ q ∈ ball x δ, ∀ v, ‖Φ (q * ofVec v)‖ ≤ C * ‖A v‖ := by
  set K := ‖Φ‖ * ‖(A.symm : V3 →L[ℝ] V3)‖ with hK
  have hev : ∀ᶠ q : SU2 A in 𝓝 x, K * ‖(q : ℍ) - x‖ < C - 1 := by
    have hc : Continuous fun q : SU2 A => K * ‖(q : ℍ) - x‖ :=
      continuous_const.mul (continuous_val.sub continuous_const).norm
    exact hc.continuousAt.eventually_lt_const (by simpa using hC)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨δ, hδ, fun q hq v => ?_⟩
  have h1 : (q : ℍ) * ofVec v = x * ofVec v + (q - x) * ofVec v := by noncomm_ring
  have h2 : ‖ofVec v‖ ≤ ‖(A.symm : V3 →L[ℝ] V3)‖ * ‖A v‖ := by
    have h3 := (A.symm : V3 →L[ℝ] V3).le_opNorm (A v)
    rw [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] at h3
    rwa [← norm_imVec (ofVec_re v), imVec_ofVec]
  calc ‖Φ (q * ofVec v)‖ ≤ ‖Φ (x * ofVec v)‖ + ‖Φ ((q - x) * ofVec v)‖ := by
        rw [h1, map_add]
        exact norm_add_le _ _
    _ ≤ ‖A v‖ + ‖Φ‖ * (‖(q : ℍ) - x‖ * (‖(A.symm : V3 →L[ℝ] V3)‖ * ‖A v‖)) := by
        gcongr
        · exact h v
        · refine (Φ.le_opNorm _).trans ?_
          rw [norm_mul]
          gcongr
    _ = ‖A v‖ + K * ‖(q : ℍ) - x‖ * ‖A v‖ := by ring
    _ ≤ ‖A v‖ + (C - 1) * ‖A v‖ := by gcongr; exact (hb q hq).le
    _ = C * ‖A v‖ := by ring

/-- **The metric at a point controls distances nearby.** If the differential of the linear map `Φ`
at `x` has norm at most `1`, then `Φ` is `C`-Lipschitz near `x` for every `C > 1`. -/
theorem exists_nhds_lipschitzOnWith (Φ : ℍ →L[ℝ] F) {x : SU2 A}
    (h : ∀ v, ‖Φ (x * ofVec v)‖ ≤ ‖A v‖) {C : ℝ≥0} (hC : 1 < C) :
    ∃ U ∈ 𝓝 x, LipschitzOnWith C (fun q : SU2 A => Φ q) U := by
  obtain ⟨δ, hδ, hb⟩ := exists_ball_norm_le Φ h (C := C) (by exact_mod_cast hC)
  refine ⟨ball x (δ / 4), ball_mem_nhds _ (by positivity),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  rw [mem_ball] at hy hz
  have hC0 : (0 : ℝ) < C := by exact_mod_cast zero_lt_one.trans hC
  have hyz : dist y z < δ / 2 := by linarith [dist_triangle_right y z x]
  rw [dist_eq_norm, norm_sub_rev]
  by_contra! hlt
  obtain ⟨L, hL1, hL2⟩ := exists_between (lt_min hyz ((lt_div_iff₀' hC0).2 hlt))
  have h1 := norm_sub_le_of_dist_lt Φ hC0.le hL1 fun q hq => hb q (by
    rw [mem_ball]
    linarith [dist_triangle q y x, dist_comm q y, hL2.trans_le (min_le_left _ _)])
  have h2 := (lt_div_iff₀' hC0).1 (hL2.trans_le (min_le_right _ _))
  linarith

end Local

/-! ### The projection to the plane of a great circle -/

section Projection

variable {A : V3 ≃L[ℝ] V3} {e₁ e₂ : ℍ}

/-- The orthogonal projection of `ℍ` to the plane of `e₁, e₂`, in coordinates. -/
def planeProj (e₁ e₂ : ℍ) : ℍ →L[ℝ] Pl :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => !₂[inner ℝ e₁ a, inner ℝ e₂ a]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [real_inner_smul_right] }

theorem planeProj_apply (e₁ e₂ a : ℍ) :
    planeProj e₁ e₂ a = !₂[inner ℝ e₁ a, inner ℝ e₂ a] := rfl

theorem norm_sq_planeProj (e₁ e₂ a : ℍ) :
    ‖planeProj e₁ e₂ a‖ ^ 2 = inner ℝ e₁ a ^ 2 + inner ℝ e₂ a ^ 2 := by
  rw [planeProj_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

theorem inner_imVec (a b : ℍ) : inner ℝ (imVec a) (imVec b) = inner ℝ a b - a.re * b.re := by
  rw [inner_E3, Quaternion.inner_def]
  simp
  ring

theorem inner_star_mul (x : SU2 A) (a b : ℍ) :
    inner ℝ (star (x : ℍ) * a) (star (x : ℍ) * b) = inner ℝ a b := by
  rw [← re_star_mul, ← re_star_mul, star_mul, star_star, mul_assoc, ← mul_assoc (x : ℍ),
    val_mul_star_val, one_mul]

/-- The differential of `⟪e, ·⟫` at `x`, in the left-invariant frame. -/
theorem inner_mul_ofVec_eq (x : SU2 A) (e : ℍ) (v : V3) :
    inner ℝ e ((x : ℍ) * ofVec v) = inner ℝ (imVec (star (x : ℍ) * e)) v := by
  have h1 : inner ℝ e ((x : ℍ) * ofVec v) = inner ℝ (star (x : ℍ) * e) (ofVec v) := by
    rw [← re_star_mul, ← re_star_mul, star_mul, star_star, mul_assoc]
  have h2 := inner_imVec (star (x : ℍ) * e) (ofVec v)
  rw [imVec_ofVec, ofVec_re, mul_zero, sub_zero] at h2
  rw [h1, h2]

/-- In the round metric the projection multiplies areas at `x` by at most `√(1 - ‖y‖²)`, where `y`
is the image of `x`. -/
theorem norm_sq_cross_imVec (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0) (x : SU2 A) :
    ‖cross (imVec (star (x : ℍ) * e₁)) (imVec (star (x : ℍ) * e₂))‖ ^ 2 =
      1 - ‖planeProj e₁ e₂ x‖ ^ 2 := by
  have hre : ∀ e : ℍ, (star (x : ℍ) * e).re = inner ℝ e (x : ℍ) := fun e => by
    rw [re_star_mul, real_inner_comm]
  have hn : ∀ e : ℍ, ‖e‖ = 1 → ‖imVec (star (x : ℍ) * e)‖ ^ 2 = 1 - inner ℝ e (x : ℍ) ^ 2 :=
    fun e he => by rw [norm_imVec_sq, norm_mul, norm_star, norm_val, he, hre]; ring
  rw [norm_sq_cross, hn e₁ h₁, hn e₂ h₂, inner_imVec, inner_star_mul, h, hre, hre,
    norm_sq_planeProj]
  ring

/-- **The area estimate at a point.** Suppose that `A` stretches areas at least by the factor `m`.
Then some linear map `T` of the plane makes the differential of the projection at `x` a
contraction, and `(1 - ‖y‖²)^(-1/2) ≤ |det T| / m`, where `y` is the image of `x`. -/
theorem exists_planeMap {m : ℝ} (hm : 0 < m)
    (hA : ∀ v w, m * ‖cross v w‖ ≤ ‖cross (A v) (A w)‖) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h : inner ℝ e₁ e₂ = 0) {x : SU2 A} (hx : ‖planeProj e₁ e₂ x‖ < 1) :
    ∃ T : Pl →L[ℝ] Pl, (∀ v, ‖T (planeProj e₁ e₂ (x * ofVec v))‖ ≤ ‖A v‖) ∧
      hemiDensity (planeProj e₁ e₂ x) ≤ m⁻¹ * |T.det| := by
  set r₁ := imVec (star (x : ℍ) * e₁) with hr₁
  set r₂ := imVec (star (x : ℍ) * e₂) with hr₂
  set B := ContinuousLinearMap.adjoint (A.symm : V3 →L[ℝ] V3) with hB
  have hs : ∀ r v, inner ℝ r v = inner ℝ (B r) (A v) := fun r v => by
    rw [hB, ContinuousLinearMap.adjoint_inner_left]
    simp
  have hcr : ‖cross r₁ r₂‖ ^ 2 = 1 - ‖planeProj e₁ e₂ x‖ ^ 2 := norm_sq_cross_imVec h₁ h₂ h x
  have hr0 : cross r₁ r₂ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hcr
    nlinarith [norm_nonneg (planeProj e₁ e₂ x)]
  have hs0 := cross_ne_zero_of_inner_eq (hs r₁) (hs r₂) hr0
  have hs1 : 0 < ‖cross (B r₁) (B r₂)‖ := norm_pos_iff.2 hs0
  obtain ⟨T, hT, hTn⟩ := exists_normalization hs0
  refine ⟨T, fun v => ?_, ?_⟩
  · have h3 := hTn (A v)
    rwa [← hs, ← hs, ← inner_mul_ofVec_eq, ← inner_mul_ofVec_eq] at h3
  · rw [hT, abs_of_pos (inv_pos.2 hs1), ← mul_inv, hemiDensity, ← hcr,
      Real.sqrt_sq (norm_nonneg _)]
    exact inv_anti₀ (mul_pos hm hs1) (mul_norm_cross_le_of_inner_eq hm.le hA (hs r₁) (hs r₂))

end Projection

/-! ### Covering the disk -/

/-- Let `ι` be a circle in a space `S` that is not a retract of `S`. A continuous map `S → ℂ` equal
to `e^{iθ}` on the circle covers the unit disk. -/
theorem ball_subset_range {S : Type*} [TopologicalSpace S] {ι : Circle2Pi → S} {g : S → ℂ}
    (hg : Continuous g) (hb : ∀ θ, g (ι θ) = SphericalFilling.circleHomeo θ)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    ball (0 : ℂ) 1 ⊆ range g := by
  intro w hw
  by_contra hw'
  have hlt : ‖w‖ < 1 := by simpa using hw
  have hmiss : ∀ s, g s ≠ w := fun s hs => hw' ⟨s, hs⟩
  have hc : Continuous fun s => radialProj w 1 (g s) :=
    (radialProj_continuousOn w 1).comp_continuous hg hmiss
  refine hr ⟨fun s => SphericalFilling.circleHomeo.symm
    ⟨radialProj w 1 (g s), radialProj_mem_sphere one_pos hlt (hmiss s)⟩,
    SphericalFilling.circleHomeo.symm.continuous.comp (hc.subtype_mk _), fun θ => ?_⟩
  rw [Homeomorph.symm_apply_eq]
  refine Subtype.ext ?_
  change radialProj w 1 (g (ι θ)) = _
  rw [hb, radialProj_eq_self_of_mem_sphere one_pos hlt (SphericalFilling.circleHomeo θ).2]

/-! ### The main theorem -/

section Main

variable {A : V3 ≃L[ℝ] V3} {S : Type*} [TopologicalSpace S] {e₁ e₂ : ℍ} {m : ℝ}

/-- The projection of a filling of the great circle covers the open unit disk. -/
theorem ball_subset_image_planeProj (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0)
    {f : S → SU2 A} (hf : Continuous f) (ι : Circle2Pi → S)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    ball (0 : Pl) 1 ⊆ (fun q : SU2 A => planeProj e₁ e₂ q) ''
      (range f ∩ {q | ‖planeProj e₁ e₂ q‖ < 1}) := by
  set g : S → ℂ := fun s => ⟨inner ℝ e₁ (f s : ℍ), inner ℝ e₂ (f s : ℍ)⟩ with hg
  have hv : Continuous fun s => (f s : ℍ) := continuous_val.comp hf
  have hgc : Continuous g := Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.inner hv).prodMk (continuous_const.inner hv))
  have hgb : ∀ θ, g (ι θ) = SphericalFilling.circleHomeo θ := fun θ => by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    refine Eq.trans ?_ (SphericalFilling.circleHomeo_coe t).symm
    have h11 : inner ℝ e₁ e₁ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
    have h22 : inner ℝ e₂ e₂ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
    have h21 : inner ℝ e₂ e₁ = (0 : ℝ) := by rw [real_inner_comm, h]
    have hb : (f (ι (QuotientAddGroup.mk t)) : ℍ) = _ := hbd t
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, hg]
      simp only [hb, inner_add_right, real_inner_smul_right, h11, h]
      ring
    · rw [Complex.exp_ofReal_mul_I_im, hg]
      simp only [hb, inner_add_right, real_inner_smul_right, h22, h21]
      ring
  intro y hy
  have hy1 : ‖y‖ < 1 := by simpa using hy
  have hyc : (⟨y 0, y 1⟩ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (le_of_sq_le_sq ?_ (norm_nonneg y)) hy1
    rw [SphericalFilling.norm_sq_re_im, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  obtain ⟨s, hs⟩ := ball_subset_range hgc hgb hr hyc
  have hys : planeProj e₁ e₂ (f s) = y := by
    rw [planeProj_apply]
    ext i
    fin_cases i
    · exact congrArg Complex.re hs
    · exact congrArg Complex.im hs
  exact ⟨f s, ⟨mem_range_self s, by simpa only [mem_ofPred_eq, hys] using hy1⟩, hys⟩

/-- **The filling area bound for a left-invariant metric on `SU(2)`.** Suppose that the metric
stretches the area of every parallelogram at least by the factor `m`. Let `S` be a space and `ι` a
circle in `S` that is not a retract of `S`. Let `f : S → SU(2)` be continuous, and let its boundary
values be the great circle `cos t • e₁ + sin t • e₂` through two orthonormal quaternions. Then
`8 m ≤ μH[2] (f S)`: the area of `f S` is at least `2π m`. -/
theorem ofReal_le_muH_range (hA : ∀ v w, m * ‖cross v w‖ ≤ ‖cross (A v) (A w)‖)
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0) {f : S → SU2 A} (hf : Continuous f)
    (ι : Circle2Pi → S)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    ENNReal.ofReal (8 * m) ≤ μH[2] (range f) := by
  rcases le_or_gt m 0 with hm | hm
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]
    exact zero_le
  set p : SU2 A → Pl := fun q => planeProj e₁ e₂ q with hp
  have hpc : Continuous p := (planeProj e₁ e₂).continuous.comp continuous_val
  set K : Set (SU2 A) := range f ∩ {q | ‖p q‖ < 1} with hK
  have hcov : ball (0 : Pl) 1 ⊆ p '' K := ball_subset_image_planeProj h₁ h₂ h hf ι hbd hr
  have harea : ∫⁻ y in p '' K, ENNReal.ofReal (hemiDensity y) ≤
      ENNReal.ofReal m⁻¹ * ENNReal.ofReal (Real.pi / 4) * μH[2] K := by
    refine lintegral_image_le fun x hx C hC => ?_
    have hx1 : ‖p x‖ < 1 := hx.2
    obtain ⟨T, hT, hd⟩ := exists_planeMap hm hA h₁ h₂ h hx1
    obtain ⟨U, hU, hL⟩ := exists_nhds_lipschitzOnWith (T ∘L planeProj e₁ e₂) hT hC
    have hpos : 0 < √(1 - ‖p x‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg (p x)])
    have hden : ∀ᶠ z in 𝓝 x, hemiDensity (p z) < C * hemiDensity (p x) := by
      have hc : ContinuousAt (fun z => hemiDensity (p z)) x := by
        refine ContinuousAt.inv₀ ?_ hpos.ne'
        exact (Real.continuous_sqrt.comp (continuous_const.sub (hpc.norm.pow 2))).continuousAt
      refine hc.eventually_lt_const ?_
      exact lt_mul_of_one_lt_left (inv_pos.2 hpos) (by exact_mod_cast hC)
    refine ⟨U ∩ {z | hemiDensity (p z) < C * hemiDensity (p x)}, inter_mem hU hden, T,
      hL.mono inter_subset_left, fun z hz => ?_⟩
    calc ENNReal.ofReal (hemiDensity (p z)) ≤ ENNReal.ofReal (C * (m⁻¹ * |T.det|)) :=
          ENNReal.ofReal_le_ofReal (hz.2.le.trans (by gcongr))
      _ = _ := by
          rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_mul (inv_nonneg.2 hm.le),
            ENNReal.ofReal_coe_nnreal]
          ring
  have hfin : ENNReal.ofReal (2 * Real.pi) ≤
      ENNReal.ofReal m⁻¹ * ENNReal.ofReal (Real.pi / 4) * μH[2] (range f) := by
    rw [← lintegral_hemiDensity]
    refine (lintegral_mono_set hcov).trans (harea.trans ?_)
    gcongr
    exact inter_subset_left
  calc ENNReal.ofReal (8 * m)
      = ENNReal.ofReal (m * (4 / Real.pi)) * ENNReal.ofReal (2 * Real.pi) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        norm_num
    _ ≤ ENNReal.ofReal (m * (4 / Real.pi)) *
          (ENNReal.ofReal m⁻¹ * ENNReal.ofReal (Real.pi / 4) * μH[2] (range f)) := by gcongr
    _ = μH[2] (range f) := by
        have h3 : m * (4 / Real.pi) * (m⁻¹ * (Real.pi / 4)) = 1 := by field_simp
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), h3, ENNReal.ofReal_one, one_mul]

/-- The hypotheses of `ofReal_le_muH_range` are satisfiable for every left-invariant metric: great
hemispheres fill the great circle. -/
theorem ofReal_le_muH_range_hemisphere (hA : ∀ v w, m * ‖cross v w‖ ≤ ‖cross (A v) (A w)‖)
    (x : SU2 A) {u w : V3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℝ u w = 0) :
    ENNReal.ofReal (8 * m) ≤ μH[2] (range (SU2Filling.hemisphere x hu hw huw)) :=
  ofReal_le_muH_range hA (norm_val x) (SU2Filling.norm_mul_ofVec x hu)
    (SU2Filling.inner_mul_ofVec x u) (SU2Filling.continuous_hemisphere x hu hw huw) Hemisphere.ι
    (fun t => by rw [SU2Filling.hemisphere_ι, SU2Filling.val_greatCircle_coe])
    Hemisphere.hemiIsometricFilling.no_boundary_retraction

/-- **Fillings with their own metric.** The bound holds for the area of a filling `M` itself if `M`
maps to `SU(2)` without increasing distances, for example a surface in `SU(2)` with its path
metric. -/
theorem ofReal_le_muH_of_lipschitz {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (hA : ∀ v w, m * ‖cross v w‖ ≤ ‖cross (A v) (A w)‖) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h : inner ℝ e₁ e₂ = 0) {f : M → SU2 A} (hf : LipschitzWith 1 f) (ι : Circle2Pi → M)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    ENNReal.ofReal (8 * m) ≤ μH[2] (univ : Set M) := by
  refine (ofReal_le_muH_range hA h₁ h₂ h hf.continuous ι hbd hr).trans ?_
  rw [← image_univ]
  simpa using hf.hausdorffMeasure_image_le (d := 2) zero_le_two univ

end Main

/-! ### Squashed metrics -/

section Squashed

open SU2Filling (squash squash_apply norm_single_one euler eulerLoop eulerLoop_coe loopDir
  norm_loopDir val_greatCircle_coe norm_mul_ofVec inner_mul_ofVec)

variable {l : Fin 3 → ℝ} {hl : ∀ i, 0 < l i}

/-- **The squashed metric `l₀² ω₀² + l₁² ω₁² + l₂² ω₂²` stretches areas at least by the factor `m`
exactly when `l i * l j ≥ m` for all `i ≠ j`.** -/
theorem forall_mul_norm_cross_le_squash_iff {m : ℝ} (hm : 0 ≤ m) :
    (∀ v w, m * ‖cross v w‖ ≤ ‖cross (squash l hl v) (squash l hl w)‖) ↔
      ∀ i j, i ≠ j → m ≤ l i * l j := by
  constructor
  · intro h i j hij
    have h1 := h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have h2 : ∀ k, squash l hl (EuclideanSpace.single k 1) = l k • EuclideanSpace.single k 1 := by
      intro k
      ext n
      rcases eq_or_ne n k with rfl | hn <;> simp [*]
    have h3 : inner ℝ (EuclideanSpace.single i 1 : V3) (EuclideanSpace.single j 1) = (0 : ℝ) := by
      simp [EuclideanSpace.inner_single_left, hij]
    have h4 : ∀ a b : ℝ, ‖cross (a • EuclideanSpace.single i 1)
        (b • EuclideanSpace.single j 1)‖ = |a * b| := by
      intro a b
      rw [← abs_of_nonneg (norm_nonneg _), ← sq_eq_sq_iff_abs_eq_abs, norm_sq_cross,
        real_inner_smul_left, real_inner_smul_right, h3, norm_smul, norm_smul, norm_single_one,
        norm_single_one, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have h5 := h4 1 1
    rw [one_smul, one_smul, one_mul, abs_one] at h5
    rwa [h2, h2, h4, h5, mul_one, abs_of_pos (mul_pos (hl i) (hl j))] at h1
  · intro h v w
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, norm_sq_E3, norm_sq_E3]
    simp only [cross_zero_apply, cross_one_apply, cross_two_apply, squash_apply]
    have h1 : ∀ i j, i ≠ j → m ^ 2 ≤ (l i * l j) ^ 2 := fun i j hij =>
      pow_le_pow_left₀ hm (h i j hij) 2
    have e0 := mul_le_mul_of_nonneg_right (h1 1 2 (by decide))
      (sq_nonneg (v 1 * w 2 - v 2 * w 1))
    have e1 := mul_le_mul_of_nonneg_right (h1 2 0 (by decide))
      (sq_nonneg (v 2 * w 0 - v 0 * w 2))
    have e2 := mul_le_mul_of_nonneg_right (h1 0 1 (by decide))
      (sq_nonneg (v 0 * w 1 - v 1 * w 0))
    linarith

theorem min_mul_le (l : Fin 3 → ℝ) (i j : Fin 3) (hij : i ≠ j) :
    min (l 0 * l 1) (min (l 0 * l 2) (l 1 * l 2)) ≤ l i * l j := by
  have h1 := min_le_left (l 0 * l 1) (min (l 0 * l 2) (l 1 * l 2))
  have h2 := (min_le_right (l 0 * l 1) _).trans (min_le_left (l 0 * l 2) (l 1 * l 2))
  have h3 := (min_le_right (l 0 * l 1) _).trans (min_le_right (l 0 * l 2) (l 1 * l 2))
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]; linarith)

/-- A squashed metric stretches areas at least by the factor `min (l₀ l₁, l₀ l₂, l₁ l₂)`. -/
theorem min_mul_norm_cross_le (v w : V3) :
    min (l 0 * l 1) (min (l 0 * l 2) (l 1 * l 2)) * ‖cross v w‖ ≤
      ‖cross (squash l hl v) (squash l hl w)‖ := by
  have h := fun i j => (mul_pos (hl i) (hl j)).le
  exact (forall_mul_norm_cross_le_squash_iff (le_min (h 0 1) (le_min (h 0 2) (h 1 2)))).2
    (min_mul_le l) v w

variable {S : Type*} [TopologicalSpace S] {e₁ e₂ : ℍ}

/-- **The area bound `2π min (l i * l j)` for squashed metrics.** Let `SU(2)` carry the squashed
metric `l₀² ω₀² + l₁² ω₁² + l₂² ω₂²`, with any `l₀, l₁, l₂ > 0`. Let `S` be a space and `ι` a
circle in `S` that is not a retract of `S`. Let `f : S → SU(2)` be continuous, with a great circle
as boundary values. Then the area of `f S` is at least `2π min (l₀ l₁, l₀ l₂, l₁ l₂)`. -/
theorem ofReal_min_le_muH_range_squash (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0)
    {f : S → SU2 (squash l hl)} (hf : Continuous f) (ι : Circle2Pi → S)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    ENNReal.ofReal (8 * min (l 0 * l 1) (min (l 0 * l 2) (l 1 * l 2))) ≤ μH[2] (range f) :=
  ofReal_le_muH_range min_mul_norm_cross_le h₁ h₂ h hf ι hbd hr

/-- **The area bound in Euler angles, in every genus.** Let `SU(2)` carry the squashed metric
`l₀² ω₀² + l₁² ω₁² + l₂² ω₂²`, with any `l₀, l₁, l₂ > 0`. Let `S` be a compact surface with
boundary circle `ι`, of any genus, orientable or not. Its boundary is a product of commutators or
of squares in the fundamental group (see `TopologicalSurfaceFilling`), which is all that the proof
uses. Let `f : S → SU(2)` be continuous, with the loop `α ↦ (α, β₀, 0)` as boundary values. Then
the area of `f S` is at least `2π min (l₀ l₁, l₀ l₂, l₁ l₂)`. -/
theorem ofReal_min_le_muH_range_euler {β₀ : ℝ} {f : S → SU2 (squash l hl)} (hf : Continuous f)
    (ι : Circle2Pi → S) (hι : Continuous ι)
    (hbd : ∀ t : ℝ, f (ι (t : Circle2Pi)) = euler (2 * t) β₀ 0)
    (hrel : TopologicalSurfaceFilling.boundaryClass ι hι ∈
      TopologicalSurfaceFilling.squares (FundamentalGroup S (ι 0))) :
    ENNReal.ofReal (8 * min (l 0 * l 1) (min (l 0 * l 2) (l 1 * l 2))) ≤ μH[2] (range f) :=
  ofReal_min_le_muH_range_squash (norm_val (euler 0 β₀ 0 : SU2 (squash l hl)))
    (norm_mul_ofVec _ (norm_loopDir β₀)) (inner_mul_ofVec _ _) hf ι
    (fun t => by rw [hbd, ← eulerLoop_coe, eulerLoop, val_greatCircle_coe])
    (TopologicalSurfaceFilling.no_retraction_of_mem_squares ι hι hrel)

/-- **A loop with shortcuts for which the bound is still `2π`.** For `l = (4/5, 5/4, 5/4)` the loop
`α ↦ (α, arctan (5/4), 0)` has unit speed, and `l i * l j ≥ 1` for all `i ≠ j`. So every filling of
it has area at least `2π`. But the distance of `SU(2)` shortens this loop, so
`SU2Filling.eight_le_muH_range` does not apply. -/
theorem exists_unit_speed_loop_with_shortcuts :
    ∃ (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i) (β₀ : ℝ), ‖squash l hl (loopDir β₀)‖ = 1 ∧
      (∀ i j, i ≠ j → 1 ≤ l i * l j) ∧ ¬ ∀ θ φ : Circle2Pi,
        dist θ φ ≤ dist (eulerLoop β₀ θ : SU2 (squash l hl)) (eulerLoop β₀ φ) := by
  refine ⟨![4 / 5, 5 / 4, 5 / 4], fun i => by fin_cases i <;> norm_num, Real.arctan (5 / 4), ?_,
    fun i j hij => ?_, fun h => ?_⟩
  · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [SU2Filling.norm_sq_squash_loopDir, mul_pow, mul_pow, Real.sin_sq, Real.cos_sq_arctan]
    norm_num
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
  · have h1 := (SU2Filling.forall_dist_le_eulerLoop_iff _).1 h 0
    norm_num at h1

end Squashed

/-! ### Riemannian surfaces of every genus -/

section Surfaces

open SU2Filling (squash)
open SurfaceOrientation

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] {ι : Circle2Pi → M} {e₁ e₂ : ℍ}

/-- **The area bound for Riemannian surfaces of every genus.** Let `M` be a compact orientable `C¹`
surface with a continuous Riemannian metric, whose boundary is an isometric copy of the circle of
length `2π`. Suppose that `M` maps to `SU(2)` without increasing distances, and that its boundary
goes to a great circle. If the metric of `SU(2)` stretches areas at least by the factor `m`, then
the area of `M` is at least `2π m`. -/
theorem ofReal_le_muH_of_orientable_surface (hor : IsOrientable M) (hι : Isometry ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) {A : V3 ≃L[ℝ] V3} {m : ℝ}
    (hA : ∀ v w, m * ‖cross v w‖ ≤ ‖cross (A v) (A w)‖) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h : inner ℝ e₁ e₂ = 0) {f : M → SU2 A} (hf : LipschitzWith 1 f)
    (hc : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂) :
    ENNReal.ofReal (8 * m) ≤ μH[2] (univ : Set M) :=
  ofReal_le_muH_of_lipschitz hA h₁ h₂ h hf ι hc (OrientableSurface.no_retraction hor hι hbd)

variable {l : Fin 3 → ℝ} {hl : ∀ i, 0 < l i}

/-- **The area bound `2π min (l i * l j)` for Riemannian surfaces of every genus** that map to
`SU(2)` with a squashed metric without increasing distances. -/
theorem ofReal_min_le_muH_of_orientable_surface (hor : IsOrientable M) (hι : Isometry ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0)
    {f : M → SU2 (squash l hl)} (hf : LipschitzWith 1 f)
    (hc : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂) :
    ENNReal.ofReal (8 * min (l 0 * l 1) (min (l 0 * l 2) (l 1 * l 2))) ≤
      μH[2] (univ : Set M) :=
  ofReal_le_muH_of_orientable_surface hor hι hbd min_mul_norm_cross_le h₁ h₂ h hf hc

/-- **Gromov's bound for surfaces that map to a squashed `SU(2)` with `l i * l j ≥ 1`.** Let `M` be
a compact orientable `C¹` surface of any genus with a continuous Riemannian metric, whose boundary
is an isometric copy of the circle of length `2π`. Suppose that `M` maps to `SU(2)` without
increasing distances, and that its boundary goes to a great circle. If `l i * l j ≥ 1` for all
`i ≠ j`, then the area of `M` is at least `2π`, even if the great circle has shortcuts in
`SU(2)`. -/
theorem eight_le_muH_of_orientable_surface (hor : IsOrientable M) (hι : Isometry ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) (hl1 : ∀ i j, i ≠ j → 1 ≤ l i * l j) (h₁ : ‖e₁‖ = 1)
    (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0) {f : M → SU2 (squash l hl)} (hf : LipschitzWith 1 f)
    (hc : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  simpa using ofReal_le_muH_of_orientable_surface hor hι hbd
    ((forall_mul_norm_cross_le_squash_iff zero_le_one).2 hl1) h₁ h₂ h hf hc

end Surfaces

end SU2AreaBound

end

end
