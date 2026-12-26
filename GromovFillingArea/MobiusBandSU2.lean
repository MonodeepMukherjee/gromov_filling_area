/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RiemannianArea

/-!
# Folding the Möbius band onto a hemisphere of `SU(2)`

The map `(s, x) ↦ cos s cos x + (cos s sin x) i + (sin s) j` from the strip to the unit quaternions
does not change under the glide reflection `(s, x) ↦ (π - s, x + π)`. So it descends to a map
`fold` from the flat Möbius band to `SU(2)` with the round metric. Its values have a nonnegative
`j` coordinate (`fold_imJ_nonneg`), and the core circle `s = π / 2` collapses to the pole `j`.

* `lipschitz_fold`: `fold` does not increase distances. The pulled back metric is
  `ds² + cos² s dx²`.
* `fold_rim`: the boundary goes to the great circle `cos t + (sin t) i`.
* `dist_fold_rim`: this great circle keeps its distances in `SU(2)`.

So the non-orientable Möbius band satisfies every hypothesis of Gromov's bound inside `SU(2)`
(`two_pi_le_riemannianArea`, `eight_le_muH_range_fold`).
-/

@[expose] public section

noncomputable section

namespace MobiusBand

open Set MeasureTheory Manifold RiemannArea BoxStokes InnerProductGeometry
open LeftInvariantSU2 LeftInvariantSU2.SU2 SU2Filling
open scoped ENNReal Quaternion

/-- The folding map on the strip, with values in the quaternions. -/
def wrap (v : Pl) : ℍ :=
  ⟨Real.cos (v 0) * Real.cos (v 1), Real.cos (v 0) * Real.sin (v 1), Real.sin (v 0), 0⟩

theorem norm_wrap (v : Pl) : ‖wrap v‖ = 1 := by
  have h : ‖wrap v‖ ^ 2 = 1 := by
    rw [norm_sq_quaternion]
    simp only [wrap]
    linear_combination Real.cos (v 0) ^ 2 * Real.sin_sq_add_cos_sq (v 1) +
      Real.sin_sq_add_cos_sq (v 0)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The folding map is invariant under the glide reflection. -/
theorem wrap_glide (k : ℤ) (v : Pl) : wrap (glide k v) = wrap v := by
  have h0 : glide k v 0 = flip k (v 0) := rfl
  have h1 : glide k v 1 = v 1 + k * Real.pi := rfl
  have hc : Real.cos (flip k (v 0)) = (-1) ^ k * Real.cos (v 0) := by
    unfold flip
    rcases sign_or k with h | h <;> rw [h]
    · ring_nf
    · rw [show Real.pi / 2 + -1 * (v 0 - Real.pi / 2) = Real.pi - v 0 by ring, Real.cos_pi_sub]
      ring
  have hs : Real.sin (flip k (v 0)) = Real.sin (v 0) := by
    rcases flip_or k (v 0) with h | h <;> rw [h]
    exact Real.sin_pi_sub _
  have hkk : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
    rcases sign_or k with h | h <;> rw [h] <;> norm_num
  ext
  · simp only [wrap, h0, h1, hc, Real.cos_add_int_mul_pi]
    linear_combination Real.cos (v 0) * Real.cos (v 1) * hkk
  · simp only [wrap, h0, h1, hc, Real.sin_add_int_mul_pi]
    linear_combination Real.cos (v 0) * Real.sin (v 1) * hkk
  · simp only [wrap, h0, hs]
  · rfl

/-! ### The folding map does not increase distances -/

/-- The derivative of `wrap` at `v` in the direction `w`. -/
def dwrap (v w : Pl) : ℍ :=
  ⟨-Real.sin (v 0) * w 0 * Real.cos (v 1) + Real.cos (v 0) * (-Real.sin (v 1) * w 1),
    -Real.sin (v 0) * w 0 * Real.sin (v 1) + Real.cos (v 0) * (Real.cos (v 1) * w 1),
    Real.cos (v 0) * w 0, 0⟩

/-- The pulled back metric `ds² + cos² s dx²` is at most the flat one. -/
theorem norm_dwrap_le (v w : Pl) : ‖dwrap v w‖ ≤ ‖w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h : ‖dwrap v w‖ ^ 2 = w 0 ^ 2 + Real.cos (v 0) ^ 2 * w 1 ^ 2 := by
    rw [norm_sq_quaternion]
    simp only [dwrap]
    linear_combination (Real.sin (v 0) ^ 2 * w 0 ^ 2 + Real.cos (v 0) ^ 2 * w 1 ^ 2) *
      Real.sin_sq_add_cos_sq (v 1) + w 0 ^ 2 * Real.sin_sq_add_cos_sq (v 0)
  rw [h, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  nlinarith [Real.cos_sq_le_one (v 0), sq_nonneg (w 1)]

theorem eq_smul (a b c : ℝ) : (⟨a, b, c, 0⟩ : ℍ) =
    a • (1 : ℍ) + b • (⟨0, 1, 0, 0⟩ : ℍ) + c • (⟨0, 0, 1, 0⟩ : ℍ) := by
  ext <;> simp

theorem wrap_eq (v : Pl) : wrap v = (Real.cos (v 0) * Real.cos (v 1)) • (1 : ℍ) +
    (Real.cos (v 0) * Real.sin (v 1)) • (⟨0, 1, 0, 0⟩ : ℍ) +
      Real.sin (v 0) • (⟨0, 0, 1, 0⟩ : ℍ) := eq_smul _ _ _

theorem dwrap_eq (v w : Pl) : dwrap v w =
    (-Real.sin (v 0) * w 0 * Real.cos (v 1) + Real.cos (v 0) * (-Real.sin (v 1) * w 1)) • (1 : ℍ) +
    (-Real.sin (v 0) * w 0 * Real.sin (v 1) + Real.cos (v 0) * (Real.cos (v 1) * w 1)) •
      (⟨0, 1, 0, 0⟩ : ℍ) + (Real.cos (v 0) * w 0) • (⟨0, 0, 1, 0⟩ : ℍ) := eq_smul _ _ _

theorem hasDerivAt_wrap (v w : Pl) (t : ℝ) :
    HasDerivAt (fun r : ℝ => wrap (v + r • w)) (dwrap (v + t • w) w) t := by
  have hl : ∀ i, HasDerivAt (fun r : ℝ => (v + r • w) i) (w i) t := fun i => by
    have h := ((hasDerivAt_id t).mul_const (w i)).const_add (v i)
    rw [one_mul] at h
    exact h
  simp only [wrap_eq]
  rw [dwrap_eq]
  exact (((((hl 0).cos.mul (hl 1).cos).smul_const (1 : ℍ))).add
    (((hl 0).cos.mul (hl 1).sin).smul_const _)).add ((hl 0).sin.smul_const _)

theorem contDiff_wrap_line (v w : Pl) : ContDiff ℝ 1 fun r : ℝ => wrap (v + r • w) := by
  have hl : ∀ i, ContDiff ℝ 1 fun r : ℝ => (v + r • w) i := fun i =>
    contDiff_const.add (contDiff_id.mul contDiff_const)
  simp only [wrap_eq]
  exact ((((hl 0).cos.mul (hl 1).cos).smul contDiff_const).add
    (((hl 0).cos.mul (hl 1).sin).smul contDiff_const)).add ((hl 0).sin.smul contDiff_const)

/-- Angles between values of the folding map are at most distances in the strip. -/
theorem angle_wrap_le (v w : Pl) : angle (wrap v) (wrap w) ≤ dist v w := by
  have h := SphereArcLength.ofReal_angle_le_lintegral zero_le_one
    (contDiff_wrap_line v (w - v)).contDiffOn (fun t _ => norm_wrap _)
  have hle : ∫⁻ t in Icc (0 : ℝ) 1,
      ‖derivWithin (fun r : ℝ => wrap (v + r • (w - v))) (Icc 0 1) t‖ₑ ≤
        ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (dist v w) := by
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    rw [(hasDerivAt_wrap v (w - v) t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht), ← ofReal_norm, dist_comm, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (norm_dwrap_le _ _)
  have h2 := h.trans hle
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one, zero_smul,
    one_smul, add_zero, add_sub_cancel] at h2
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 h2

/-! ### The map on the band -/

/-- **The folding map** from the flat Möbius band to `SU(2)` with the round metric. -/
def fold (y : Band) : Round := SU2.mk (wrap (exists_rep y).choose) (norm_wrap _)

theorem val_fold_proj {v : Pl} (hv : v ∈ strip) : (fold (proj v) : ℍ) = wrap v := by
  have h := (exists_rep (proj v)).choose_spec
  obtain ⟨k, hk⟩ := exists_glide hv h.1 h.2.2
  change wrap (exists_rep (proj v)).choose = _
  rw [hk, wrap_glide]

theorem dist_fold_proj_le {v w : Pl} (hv : v ∈ strip) (hw : w ∈ strip) :
    dist (fold (proj v)) (fold (proj w)) ≤ dist v w := by
  rw [dist_eq_angle, val_fold_proj hv, val_fold_proj hw]
  exact angle_wrap_le v w

/-- **The folding map does not increase distances.** -/
theorem lipschitz_fold : LipschitzWith 1 fold := by
  intro x y
  have h := edist_le_riemannianEDist (f := fun z => dist (fold x) (fold z))
    (fun v hv w hw => by
      rw [edist_dist, edist_dist]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (dist_fold_proj_le hv hw))
      rw [dist_comm (fold x), dist_comm (fold x)]
      exact dist_dist_dist_le_left _ _ _) x y
  rw [← edist_eq, edist_dist, dist_self, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg dist_nonneg, ← edist_dist] at h
  simpa using h

/-- The quaternion `i`. -/
def qi : ℍ := ⟨0, 1, 0, 0⟩

theorem norm_qi : ‖qi‖ = 1 := by
  have h : ‖qi‖ ^ 2 = 1 := by
    rw [norm_sq_quaternion]
    simp [qi]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem inner_one_qi : inner ℝ (1 : ℍ) qi = 0 := by
  rw [← re_star_mul]
  simp [qi]

/-- The boundary goes to the great circle `cos t + (sin t) i`. -/
theorem fold_rim (t : ℝ) :
    (fold (rim (t : Circle2Pi)) : ℍ) = Real.cos t • (1 : ℍ) + Real.sin t • qi := by
  rw [rim_coe, val_fold_proj (line_mem t)]
  have h0 : toPl (0, t) 0 = 0 := rfl
  have h1 : toPl (0, t) 1 = t := rfl
  ext <;> simp [wrap, h0, h1, qi]

/-- The great circle keeps its distances in `SU(2)`. -/
theorem dist_fold_rim (θ φ : Circle2Pi) : dist (fold (rim θ)) (fold (rim φ)) = dist θ φ := by
  rw [dist_eq_angle]
  exact SphericalFilling.angle_great_circle norm_one norm_qi inner_one_qi
    (c := fun θ => (fold (rim θ) : ℍ)) fold_rim θ φ

/-- The image lies in the closed hemisphere of nonnegative `j` coordinate. -/
theorem fold_imJ_nonneg (y : Band) : 0 ≤ (fold y : ℍ).imJ := by
  obtain ⟨v, hv, -, rfl⟩ := exists_rep y
  rw [val_fold_proj hv]
  exact Real.sin_nonneg_of_mem_Icc hv

/-- **A non-orientable filling inside `SU(2)`.** Gromov's sharp bound applies to the flat Möbius
band through the folding map. -/
theorem two_pi_le_riemannianArea :
    ENNReal.ofReal (2 * Real.pi) ≤ RiemannianArea.riemannianArea Band :=
  RiemannianArea.two_pi_le_of_great_circle isometry_rim boundary_eq lipschitz_fold norm_one
    norm_qi inner_one_qi fold_rim fun θ φ => (dist_fold_rim θ φ).ge

/-- The image of the band in `SU(2)` already has the measure of a hemisphere. -/
theorem eight_le_muH_range_fold : (8 : ℝ≥0∞) ≤ μH[2] (range fold) :=
  eight_le_muH_range_of_great_circle norm_one norm_qi inner_one_qi fold_rim
    (fun θ φ => (dist_fold_rim θ φ).ge) lipschitz_fold.continuous rim (fun _ => rfl) no_retraction

end MobiusBand

end

end
