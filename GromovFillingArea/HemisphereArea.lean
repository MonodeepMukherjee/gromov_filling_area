/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.HemisphereWitness
public import GromovFillingArea.MobiusBandSU2

/-!
# The hemisphere has measure `8`, so Gromov's constant is attained

The image of the folded Möbius band is the closed hemisphere `hemi` of the round `SU(2)`
(`range_fold`), and its measure is `μH[2] = 8` (`muH_hemi`). In Riemannian terms the area is `2π`.
The same holds for the hemisphere `Hemi` of the unit sphere of `ℝ³` (`muH_univ_hemi`), which is an
isometric filling of the circle of length `2π`. So the constant `8` in Gromov's conjecture cannot
be improved (`exists_filling_muH_eq_eight`).

## The upper bound

Cut the parameter domain `[0, π/2] × [0, 2π]` into `n` slabs of width `h = π / (2n)`. On the slab
that starts at `s = a` the metric is at most `ds² + cos² a dx²` (`angle_wrap_le_squeeze`), so the
image has measure at most `(4 / π) · h · 2π cos a`. The sum is at most `8 (1 + h)`
(`sum_cos_le`).
-/

@[expose] public section

noncomputable section

namespace HemisphereArea

open Set MeasureTheory Manifold RiemannArea BoxStokes InnerProductGeometry MobiusBand
open LeftInvariantSU2 LeftInvariantSU2.SU2 SU2Filling Filter Topology
open scoped ENNReal NNReal Quaternion

/-! ### A slab -/

/-- The linear map `(s, x) ↦ (s, c x)`. -/
def squeeze (c : ℝ) (v : Pl) : Pl := toPl (v 0, c * v 1)

theorem norm_dwrap_sq (v w : Pl) :
    ‖dwrap v w‖ ^ 2 = w 0 ^ 2 + Real.cos (v 0) ^ 2 * w 1 ^ 2 := by
  rw [norm_sq_quaternion]
  simp only [dwrap]
  linear_combination (Real.sin (v 0) ^ 2 * w 0 ^ 2 + Real.cos (v 0) ^ 2 * w 1 ^ 2) *
    Real.sin_sq_add_cos_sq (v 1) + w 0 ^ 2 * Real.sin_sq_add_cos_sq (v 0)

/-- On `a ≤ s ≤ π / 2` the folding map is at most as long as the metric `ds² + cos² a dx²`. -/
theorem angle_wrap_le_squeeze {a : ℝ} (ha : 0 ≤ a) {v w : Pl} (hv : v 0 ∈ Icc a (Real.pi / 2))
    (hw : w 0 ∈ Icc a (Real.pi / 2)) :
    angle (wrap v) (wrap w) ≤ dist (squeeze (Real.cos a) v) (squeeze (Real.cos a) w) := by
  have h := SphereArcLength.ofReal_angle_le_lintegral zero_le_one
    (contDiff_wrap_line v (w - v)).contDiffOn (fun t _ => norm_wrap _)
  have hle : ∫⁻ t in Icc (0 : ℝ) 1,
      ‖derivWithin (fun r : ℝ => wrap (v + r • (w - v))) (Icc 0 1) t‖ₑ ≤
        ∫⁻ _ in Icc (0 : ℝ) 1,
          ENNReal.ofReal (dist (squeeze (Real.cos a) v) (squeeze (Real.cos a) w)) := by
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    rw [(hasDerivAt_wrap v (w - v) t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht), ← ofReal_norm, dist_comm]
    refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ dist_nonneg)
    have hm : (v + t • (w - v)) 0 ∈ Icc a (Real.pi / 2) :=
      (convex_Icc a (Real.pi / 2)).add_smul_sub_mem hv hw ht
    have hc0 : 0 ≤ Real.cos ((v + t • (w - v)) 0) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hm.1, Real.pi_pos], hm.2⟩
    have hc : Real.cos ((v + t • (w - v)) 0) ≤ Real.cos a :=
      Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [hm.2, Real.pi_pos]) hm.1
    have hd : dist (squeeze (Real.cos a) w) (squeeze (Real.cos a) v) ^ 2 =
        (w 0 - v 0) ^ 2 + Real.cos a ^ 2 * (w 1 - v 1) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
        Real.dist_eq, sq_abs, sq_abs]
      change (w 0 - v 0) ^ 2 + (Real.cos a * w 1 - Real.cos a * v 1) ^ 2 = _
      ring
    rw [norm_dwrap_sq, hd]
    have h2 : Real.cos ((v + t • (w - v)) 0) ^ 2 ≤ Real.cos a ^ 2 := by gcongr
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (w 1 - v 1))
    change (w 0 - v 0) ^ 2 + _ * (w 1 - v 1) ^ 2 ≤ _
    linarith
  have h2 := h.trans hle
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one, zero_smul,
    one_smul, add_zero, add_sub_cancel] at h2
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 h2

/-- The slab `a ≤ s ≤ b`, `0 ≤ x ≤ 2π`. -/
def slab (a b : ℝ) : Set Pl := {v | v 0 ∈ Icc a b ∧ v 1 ∈ Icc 0 (2 * Real.pi)}

/-- The folding map as a map from the whole coordinate plane to `SU(2)`. -/
def wrapSU (v : Pl) : Round := SU2.mk (wrap v) (norm_wrap v)

theorem muH_slab_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    μH[2] (wrapSU '' slab a b) ≤ ENNReal.ofReal (8 * ((b - a) * Real.cos a)) := by
  have hc0 : 0 ≤ Real.cos a :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hab.trans hb⟩
  have h1 := RiemannAreaIntegral.muH_image_le_of_edist_le (f := wrapSU)
    (g := squeeze (Real.cos a)) (K := 1) (s := slab a b) fun v hv w hw => by
      rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_angle]
      exact ENNReal.ofReal_le_ofReal (angle_wrap_le_squeeze ha ⟨hv.1.1, hv.1.2.trans hb⟩
        ⟨hw.1.1, hw.1.2.trans hb⟩)
  rw [ENNReal.coe_one, one_pow, one_mul, hausdorff_plane] at h1
  have h2 : squeeze (Real.cos a) '' slab a b ⊆
      {v : Pl | v 0 ∈ Icc a b ∧ v 1 ∈ Icc 0 (Real.cos a * (2 * Real.pi))} := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hv.1, mul_nonneg hc0 hv.2.1, mul_le_mul_of_nonneg_left hv.2.2 hc0⟩
  refine h1.trans ((mul_le_mul_right (measure_mono h2) _).trans_eq ?_)
  rw [volume_box, Real.volume_Icc, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-! ### Adding up the slabs -/

theorem mul_cos_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi) :
    (y - x) * Real.cos y ≤ Real.sin y - Real.sin x := by
  have h := (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv (f := Real.sin)
    Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
    (C := Real.cos y) (fun t ht => by
      rw [interior_Icc] at ht
      rw [Real.deriv_sin]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (hx.trans ht.1.le) hy ht.2.le)
    x (left_mem_Icc.2 hxy) y (right_mem_Icc.2 hxy) hxy
  linarith

/-- The Riemann sum of `cos` is at most `h + sin`. -/
theorem sum_cos_le {h : ℝ} (hh : 0 ≤ h) (m : ℕ) (hm : m * h ≤ Real.pi / 2) :
    ∑ i ∈ Finset.range (m + 1), h * Real.cos (i * h) ≤ h + Real.sin (m * h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (m : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h := by
      push_cast
      linarith
    have h2 := mul_cos_le (by positivity) h1 (by linarith [Real.pi_pos])
    rw [Finset.sum_range_succ]
    have h3 : ((m + 1 : ℕ) : ℝ) * h - m * h = h := by push_cast; ring
    rw [h3] at h2
    linarith [ih (h1.trans hm)]

/-- The parameter domain of the hemisphere has image of measure at most `8`. -/
theorem muH_wrapSU_le : μH[2] (wrapSU '' slab 0 (Real.pi / 2)) ≤ 8 := by
  have key : ∀ n : ℕ, μH[2] (wrapSU '' slab 0 (Real.pi / 2)) ≤
      ENNReal.ofReal (8 * (Real.pi / 2 / ((n : ℝ) + 1) + 1)) := fun n => by
    set h : ℝ := Real.pi / 2 / ((n : ℝ) + 1) with hh
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h0 : 0 < h := by positivity
    have hnh : ((n : ℝ) + 1) * h = Real.pi / 2 := by rw [hh]; field_simp
    have hcov : slab 0 (Real.pi / 2) ⊆
        ⋃ i ∈ Finset.range (n + 1), slab (i * h) (i * h + h) := fun v hv => by
      obtain ⟨i, hi, hi'⟩ : ∃ i : ℕ, i ≤ n ∧ v 0 ∈ Icc (i * h) (i * h + h) := by
        by_cases hlt : ⌊v 0 / h⌋₊ ≤ n
        · refine ⟨_, hlt, ?_, ?_⟩
          · exact (le_div_iff₀ h0).1 (Nat.floor_le (div_nonneg hv.1.1 h0.le))
          · have := (div_lt_iff₀ h0).1 (Nat.lt_floor_add_one (v 0 / h))
            linarith
        · refine ⟨n, le_rfl, ?_, by linarith [hv.1.2]⟩
          have h1 : ((n : ℝ) + 1) ≤ v 0 / h := by
            have := (Nat.le_floor_iff (div_nonneg hv.1.1 h0.le)).1 (not_le.1 hlt)
            exact_mod_cast this
          have h2 := (le_div_iff₀ h0).1 h1
          linarith
      exact mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by omega), hi', hv.2⟩
    have hle : ∀ i ∈ Finset.range (n + 1), (i : ℝ) * h + h ≤ Real.pi / 2 := fun i hi => by
      have h1 : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Finset.mem_range.1 hi
      have := mul_le_mul_of_nonneg_right h1 h0.le
      linarith
    calc μH[2] (wrapSU '' slab 0 (Real.pi / 2))
        ≤ μH[2] (⋃ i ∈ Finset.range (n + 1), wrapSU '' slab (i * h) (i * h + h)) := by
          rw [← image_iUnion₂]
          exact measure_mono (image_mono hcov)
      _ ≤ ∑ i ∈ Finset.range (n + 1), μH[2] (wrapSU '' slab (i * h) (i * h + h)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal (8 * (h * Real.cos (i * h))) :=
          Finset.sum_le_sum fun i hi => by
            have := muH_slab_le (a := i * h) (b := i * h + h) (by positivity) (by linarith)
              (hle i hi)
            rwa [add_sub_cancel_left] at this
      _ = ENNReal.ofReal (8 * ∑ i ∈ Finset.range (n + 1), h * Real.cos (i * h)) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i hi => ?_]
          have h1 := hle i hi
          have h2 : 0 ≤ (i : ℝ) * h := by positivity
          have := Real.cos_nonneg_of_mem_Icc (x := i * h)
            ⟨by linarith [Real.pi_pos], by linarith⟩
          positivity
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := sum_cos_le h0.le n (by linarith)
          linarith [Real.sin_le_one (n * h)]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (8 * (Real.pi / 2 / ((n : ℝ) + 1) + 1)))
      atTop (𝓝 8) := by
    have h1 : Tendsto (fun n : ℕ => Real.pi / 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.pi / 2)
      simpa [div_eq_mul_inv] using this
    have h2 := ENNReal.tendsto_ofReal ((h1.add_const 1).const_mul 8)
    simpa using h2
  exact ge_of_tendsto' hlim key

/-! ### The hemisphere -/

/-- The closed hemisphere of the round 2-sphere of quaternions without `k` component. -/
def hemi : Set Round := {q | 0 ≤ (q : ℍ).imJ ∧ (q : ℍ).imK = 0}

theorem range_fold_subset : range fold ⊆ hemi := by
  rintro _ ⟨y, rfl⟩
  refine ⟨fold_imJ_nonneg y, ?_⟩
  obtain ⟨v, hv, -, rfl⟩ := exists_rep y
  rw [val_fold_proj hv]
  rfl

/-- Spherical coordinates on the hemisphere. -/
theorem hemi_subset : hemi ⊆ wrapSU '' slab 0 (Real.pi / 2) := by
  rintro q ⟨hJ, hK⟩
  have hn : (q : ℍ).re ^ 2 + (q : ℍ).imI ^ 2 + (q : ℍ).imJ ^ 2 = 1 := by
    have h := norm_sq_quaternion (q : ℍ)
    rw [norm_val, hK] at h
    linarith
  have hJ1 : (q : ℍ).imJ ≤ 1 := by
    nlinarith [sq_nonneg (q : ℍ).re, sq_nonneg (q : ℍ).imI]
  set z : ℂ := ⟨(q : ℍ).re, (q : ℍ).imI⟩ with hz
  have hzn : ‖z‖ = Real.cos (Real.arcsin (q : ℍ).imJ) := by
    rw [Real.cos_arcsin, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [hz]
    linarith
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos z.arg 0
  rw [zero_add, zsmul_eq_mul] at hk
  refine ⟨toPl (Real.arcsin (q : ℍ).imJ, z.arg + k * (2 * Real.pi)),
    ⟨⟨Real.arcsin_nonneg.2 hJ, Real.arcsin_le_pi_div_two _⟩, Ico_subset_Icc_self hk⟩,
    val_injective ?_⟩
  change (⟨Real.cos (Real.arcsin (q : ℍ).imJ) * Real.cos (z.arg + k * (2 * Real.pi)),
    Real.cos (Real.arcsin (q : ℍ).imJ) * Real.sin (z.arg + k * (2 * Real.pi)),
    Real.sin (Real.arcsin (q : ℍ).imJ), 0⟩ : ℍ) = q
  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, ← hzn, Complex.norm_mul_cos_arg,
    Complex.norm_mul_sin_arg, Real.sin_arcsin (by linarith) hJ1]
  ext
  · rfl
  · rfl
  · rfl
  · exact hK.symm

theorem wrapSU_mem_range {v : Pl} (hv : v ∈ slab 0 (Real.pi / 2)) : wrapSU v ∈ range fold :=
  ⟨proj v, val_injective (val_fold_proj ⟨hv.1.1, by linarith [hv.1.2, Real.pi_pos]⟩)⟩

/-- **The folded Möbius band is the whole closed hemisphere.** -/
theorem range_fold : range fold = hemi :=
  range_fold_subset.antisymm (hemi_subset.trans (image_subset_iff.2 fun _ => wrapSU_mem_range))

/-- **The hemisphere has `μH[2] = 8`.** -/
theorem muH_hemi : μH[2] hemi = 8 :=
  le_antisymm ((measure_mono hemi_subset).trans muH_wrapSU_le)
    (range_fold ▸ eight_le_muH_range_fold)

/-! ### The hemisphere in `ℝ³` -/

/-- The unit vector `(a, b, c)` as the unit quaternion `a + b i + c j`. -/
def toRoundHemi (p : Hemisphere.Hemi) : Round :=
  SU2.mk ⟨p.1 0, p.1 1, p.1 2, 0⟩ <| by
    have h : ‖(⟨p.1 0, p.1 1, p.1 2, 0⟩ : ℍ)‖ ^ 2 = 1 := by
      have h1 := EuclideanSpace.real_norm_sq_eq p.1
      rw [p.2.1, Fin.sum_univ_three] at h1
      rw [norm_sq_quaternion]
      linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem isometry_toRoundHemi : Isometry toRoundHemi := by
  refine Isometry.of_dist_eq fun p q => ?_
  rw [dist_eq_angle, Hemisphere.Hemi.dist_def, InnerProductGeometry.angle,
    InnerProductGeometry.angle, norm_val, norm_val, p.2.1, q.2.1]
  congr 2
  rw [Quaternion.inner_def, PiLp.inner_apply, Fin.sum_univ_three]
  simp [toRoundHemi]
  ring

theorem range_toRoundHemi : range toRoundHemi = hemi := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.2.2, rfl⟩
  · have hn := norm_sq_quaternion (q : ℍ)
    rw [norm_val, hq.2] at hn
    refine ⟨⟨!₂[(q : ℍ).re, (q : ℍ).imI, (q : ℍ).imJ], ?_, hq.1⟩, val_injective ?_⟩
    · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val]
      linarith
    · ext
      · rfl
      · rfl
      · rfl
      · exact hq.2.symm

/-- **The hemisphere of the unit sphere of `ℝ³` has `μH[2] = 8`.** -/
theorem muH_univ_hemi : μH[2] (univ : Set Hemisphere.Hemi) = 8 := by
  rw [← isometry_toRoundHemi.hausdorffMeasure_image (Or.inl zero_le_two), image_univ,
    range_toRoundHemi, muH_hemi]

/-- **Gromov's constant is attained:** the hemisphere fills the circle of length `2π`
isometrically and has measure exactly `8`. -/
theorem exists_filling_muH_eq_eight :
    ∃ F : IsometricFilling Hemisphere.Hemi,
      F.ι = Hemisphere.ι ∧ μH[2] (univ : Set Hemisphere.Hemi) = 8 :=
  ⟨Hemisphere.hemiIsometricFilling, rfl, muH_univ_hemi⟩

/-- No constant above `8` is a lower bound for the measure of all isometric fillings. -/
theorem le_eight_of_forall_filling {c : ℝ≥0∞}
    (h : ∀ (M : Type) [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M],
      Nonempty (IsometricFilling M) → c ≤ μH[2] (univ : Set M)) : c ≤ 8 :=
  muH_univ_hemi ▸ h Hemisphere.Hemi ⟨Hemisphere.hemiIsometricFilling⟩

end HemisphereArea

end

end
