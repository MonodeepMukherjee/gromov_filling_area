/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ConformalHemisphereFilling
public import GromovFillingArea.HausdorffNormalization
public import GromovFillingArea.IvanovHemisphere
public import GromovFillingArea.IvanovShortestPaths
public import GromovFillingArea.PuConformalEight

/-!
# Gromov's bound `8 ≤ μH[2]` for disks with a continuous metric

`IvanovShortestPaths.two_pi_le_area` bounds the area integral of a continuous metric on the closed
unit disk below by `2π`. Here the integral is compared with the Hausdorff measure of a metric space
`M`, and the bound becomes `8 ≤ μH[2](M)`, the form of the conjecture in `Basic.lean`. The metric
need not be conformal to the round one.

* `IsDiskChart A Φ`: `Φ` is a chart of `M` by the closed unit disk in which the distance of `M` is,
  to first order, the continuous metric `‖A(z) ·‖`. `IsDiskChart.of_dist_eq`: this holds if the
  distance of `M` is the infimum of the lengths of curves, `diskDist A`.
* `lintegral_det_le_muH`: **the area integral is at most the Hausdorff area**,
  `(4/π) ∫_U |det A| ≤ μH[2] (Φ '' U)`, if the distances of `Φ` are to first order at least the
  lengths `‖A(z) ·‖`. On a small piece `Φ⁻¹` followed by `A(z)` is `(1 + ε)`-Lipschitz, and
  countably many small pieces cover `U`.
* `lintegral_box`: the area integral in polar coordinates is an ordinary integral over the disk.
* `exists_positive_frame`: a continuous frame can be made positive without changing lengths, by
  rotations and a reflection. So the bound does not need `IsPositive`.
* `two_pi_le_lintegral_det`: Ivanov's bound `2π ≤ ∫ |det A|`, as an ordinary integral.
* `eight_le_muH_of_isometricFilling`: **an isometric filling `M` of the circle with a disk chart
  that runs along the boundary by arc length has `8 ≤ μH[2](M)`.** The conditions on the boundary
  in `two_pi_le_lintegral_det` follow from the isometry of the boundary circle.
* `DiskSpace A hA`: the closed unit disk with the distance `diskDist A`, as a metric space.
  `DiskSpace.filling`: it is an isometric filling of the circle if the boundary has speed at most
  one and antipodal boundary points have distance at least `π`.
* `DiskSpace.eight_le_muH`: **every such disk has `8 ≤ μH[2]`.**
* `hemi_isDiskChart`: the round hemisphere, a filling of the circle, has a disk chart too.
-/

open Set Filter Topology Complex Real MeasureTheory Metric IvanovPolarChart IvanovFrameOrder
  IvanovCyclicAssembly IvanovDiskDistance
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace IvanovDiskHausdorff

variable {A : ℂ → (ℂ ≃L[ℝ] ℂ)} {z : ℂ}

/-! ### The area integral and the Hausdorff measure -/

/-- The determinant of an invertible map is not zero. -/
theorem det_ne_zero (L : ℂ ≃L[ℝ] ℂ) : (L : ℂ →L[ℝ] ℂ).det ≠ 0 :=
  (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero

section Area

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {Φ : ℂ → M}

/-- **Area of a small piece.** If `‖L (w₁ - w₂)‖ ≤ K · dist (Φ w₁) (Φ w₂)` on `T`, then
`(4/π) |det L| λ(T) ≤ K² μH[2] (Φ '' T)`. -/
theorem det_mul_volume_le_muH {L : ℂ →L[ℝ] ℂ} {T : Set ℂ} {K : ℝ≥0} (hΦi : InjOn Φ T)
    (h : ∀ w₁ ∈ T, ∀ w₂ ∈ T, ‖L (w₁ - w₂)‖ ≤ K * dist (Φ w₁) (Φ w₂)) :
    ENNReal.ofReal (4 / π) * (ENNReal.ofReal |L.det| * volume T) ≤
      (K : ℝ≥0∞) ^ 2 * μH[2] (Φ '' T) := by
  have hinv := hΦi.leftInvOn_invFunOn
  have hLip : LipschitzOnWith K (fun y => L (Function.invFunOn Φ T y)) (Φ '' T) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨w₁, h₁, rfl⟩ _ ⟨w₂, h₂, rfl⟩
    rw [hinv h₁, hinv h₂, dist_eq_norm, ← map_sub]
    exact h w₁ h₁ w₂ h₂
  have himg : (fun y => L (Function.invFunOn Φ T y)) '' (Φ '' T) = L '' T := by
    rw [image_image]
    exact image_congr fun w hw => by rw [hinv hw]
  have hH := hLip.hausdorffMeasure_image_le (d := 2) zero_le_two
  rwa [himg, HausdorffNormalization.hausdorffMeasure_two_apply,
    Measure.addHaar_image_continuousLinearMap, ENNReal.rpow_two] at hH

/-- **Local area bound.** Near `z` the area integral is at most `(1 + ε)³` times the Hausdorff
area, if `Φ` shrinks the lengths of the metric at `z` at most by the factor `1 + ε`. -/
theorem exists_nhds_lintegral_le {U : Set ℂ} (hΦi : InjOn Φ U)
    (hA : ContinuousWithinAt (fun w => (A w : ℂ →L[ℝ] ℂ)) U z) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hlow : ∀ w₁ ∈ U ∩ ball z δ, ∀ w₂ ∈ U ∩ ball z δ,
      ‖A z (w₁ - w₂)‖ ≤ (1 + ε) * dist (Φ w₁) (Φ w₂)) :
    ∃ V ∈ 𝓝[U] z, ∀ T ⊆ U ∩ V, MeasurableSet T →
      ∫⁻ w in T, ENNReal.ofReal (4 / π * |(A w : ℂ →L[ℝ] ℂ).det|) ≤
        ENNReal.ofReal ((1 + ε) ^ 3) * μH[2] (Φ '' T) := by
  have h1 : 0 < 1 + ε := by positivity
  have hd : 0 < |(A z : ℂ →L[ℝ] ℂ).det| := abs_pos.2 (det_ne_zero _)
  have hc : ContinuousWithinAt (fun w => |(A w : ℂ →L[ℝ] ℂ).det|) U z :=
    ContinuousLinearMap.continuous_det.abs.continuousAt.comp_continuousWithinAt hA
  have hV : ∀ᶠ w in 𝓝[U] z,
      |(A w : ℂ →L[ℝ] ℂ).det| < (1 + ε) * |(A z : ℂ →L[ℝ] ℂ).det| :=
    hc.eventually (gt_mem_nhds (by nlinarith))
  refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ)) hV, fun T hT hTm => ?_⟩
  have hTU : T ⊆ U := fun w hw => (hT hw).1
  have hTb : ∀ w ∈ T, w ∈ U ∩ ball z δ := fun w hw => ⟨(hT hw).1, (hT hw).2.1⟩
  have hK : ((Real.toNNReal (1 + ε) : ℝ≥0) : ℝ) = 1 + ε := Real.coe_toNNReal _ h1.le
  have key := det_mul_volume_le_muH (L := A z) (K := Real.toNNReal (1 + ε)) (hΦi.mono hTU)
    fun w₁ h₁ w₂ h₂ => by rw [hK]; exact hlow w₁ (hTb w₁ h₁) w₂ (hTb w₂ h₂)
  calc ∫⁻ w in T, ENNReal.ofReal (4 / π * |(A w : ℂ →L[ℝ] ℂ).det|)
      ≤ ∫⁻ _ in T, ENNReal.ofReal (4 / π * ((1 + ε) * |(A z : ℂ →L[ℝ] ℂ).det|)) :=
        setLIntegral_mono' hTm fun w hw => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hT hw).2.2.le (by positivity))
    _ = ENNReal.ofReal (1 + ε) *
        (ENNReal.ofReal (4 / π) * (ENNReal.ofReal |(A z : ℂ →L[ℝ] ℂ).det| * volume T)) := by
        rw [setLIntegral_const, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h1.le]
        ring
    _ ≤ ENNReal.ofReal (1 + ε) * ((Real.toNNReal (1 + ε) : ℝ≥0∞) ^ 2 * μH[2] (Φ '' T)) := by
        gcongr
    _ = ENNReal.ofReal ((1 + ε) ^ 3) * μH[2] (Φ '' T) := by
        rw [ENNReal.ofReal_pow h1.le, ← mul_assoc]
        change ENNReal.ofReal (1 + ε) * ENNReal.ofReal (1 + ε) ^ 2 * _ = _
        rw [← pow_succ']

/-- **From local to global.** A bound of an integral by the Hausdorff area of the image that holds
near every point holds on the whole set. -/
theorem lintegral_le_of_locally {U : Set ℂ} (hU : MeasurableSet U) (hΦc : ContinuousOn Φ U)
    (hΦi : InjOn Φ U) {f : ℂ → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ z ∈ U, ∃ V ∈ 𝓝[U] z, ∀ T ⊆ U ∩ V, MeasurableSet T →
      ∫⁻ w in T, f w ≤ C * μH[2] (Φ '' T)) :
    ∫⁻ w in U, f w ≤ C * μH[2] (Φ '' U) := by
  have h' : ∀ z ∈ U, ∃ O : Set ℂ, IsOpen O ∧ z ∈ O ∧ ∀ T ⊆ U ∩ O, MeasurableSet T →
      ∫⁻ w in T, f w ≤ C * μH[2] (Φ '' T) := fun z hz => by
    obtain ⟨V, hV, hT⟩ := h z hz
    obtain ⟨O, hO, hzO, hOV⟩ := mem_nhdsWithin.1 hV
    exact ⟨O, hO, hzO, fun T hTO => hT T fun w hw => ⟨(hTO hw).1, hOV ⟨(hTO hw).2, (hTO hw).1⟩⟩⟩
  choose! O hO hzO hT using h'
  obtain ⟨t, htU, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (fun z hz => mem_nhdsWithin_of_mem_nhds ((hO z hz).mem_nhds (hzO z hz)) :
      ∀ z ∈ U, O z ∈ 𝓝[U] z)
  rcases t.eq_empty_or_nonempty with rfl | htne
  · have : U = ∅ := subset_empty_iff.1 (by simpa using hcov)
    simp [this]
  obtain ⟨c, rfl⟩ := htc.exists_eq_range htne
  have hcU : ∀ n, c n ∈ U := fun n => htU (mem_range_self n)
  set T : ℕ → Set ℂ := fun n => U ∩ disjointed (fun n => O (c n)) n with hTdef
  have hTU : ∀ n, T n ⊆ U := fun n => inter_subset_left
  have hTm : ∀ n, MeasurableSet (T n) := fun n =>
    hU.inter (MeasurableSet.disjointed (fun n => (hO _ (hcU n)).measurableSet) n)
  have hTd : Pairwise (Function.onFun Disjoint T) := fun i j hij =>
    (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
  have hTun : ⋃ n, T n = U := by
    rw [hTdef, ← inter_iUnion, iUnion_disjointed]
    refine inter_eq_left.2 fun x hx => ?_
    simpa using hcov hx
  have himd : Pairwise (Function.onFun Disjoint fun n => Φ '' T n) := fun i j hij =>
    disjoint_image_image fun x hx y hy hxy =>
      (hTd hij).ne_of_mem hx hy (hΦi (hTU i hx) (hTU j hy) hxy)
  have hL : ∫⁻ w in U, f w = ∑' n, ∫⁻ w in T n, f w := by
    conv_lhs => rw [← hTun]
    exact lintegral_iUnion hTm hTd _
  have hR : μH[2] (Φ '' U) = ∑' n, μH[2] (Φ '' T n) := by
    conv_lhs => rw [← hTun, image_iUnion]
    exact measure_iUnion himd fun n =>
      (hTm n).image_of_continuousOn_injOn (hΦc.mono (hTU n)) (hΦi.mono (hTU n))
  rw [hL, hR, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => hT (c n) (hcU n) (T n)
    (inter_subset_inter_right _ (disjointed_subset _ n)) (hTm n)

/-- **The area integral is at most the Hausdorff area.** Let `Φ` be continuous and injective on
`U`, and let its distances be to first order at least the lengths `‖A(z) ·‖`. Then
`(4/π) ∫_U |det A| ≤ μH[2] (Φ '' U)`. -/
theorem lintegral_det_le_muH {U : Set ℂ} (hU : MeasurableSet U) (hΦc : ContinuousOn Φ U)
    (hΦi : InjOn Φ U) (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) U)
    (hlow : ∀ z ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ U ∩ ball z δ, ∀ w₂ ∈ U ∩ ball z δ,
      ‖A z (w₁ - w₂)‖ ≤ (1 + ε) * dist (Φ w₁) (Φ w₂)) :
    ∫⁻ w in U, ENNReal.ofReal (4 / π * |(A w : ℂ →L[ℝ] ℂ).det|) ≤ μH[2] (Φ '' U) := by
  have key : ∀ ε > 0, ∫⁻ w in U, ENNReal.ofReal (4 / π * |(A w : ℂ →L[ℝ] ℂ).det|) ≤
      ENNReal.ofReal ((1 + ε) ^ 3) * μH[2] (Φ '' U) := fun ε hε =>
    lintegral_le_of_locally hU hΦc hΦi fun z hz => by
      obtain ⟨δ, hδ, h⟩ := hlow z hz ε hε
      exact exists_nhds_lintegral_le hΦi (hA z hz) hε hδ h
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ 3) * μH[2] (Φ '' U)) (𝓝[>] 0)
      (𝓝 (1 * μH[2] (Φ '' U))) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
    have hc : Continuous fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ 3) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have := hc.tendsto 0
    simp only [add_zero, one_pow, ENNReal.ofReal_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [one_mul] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact key ε hε

end Area

/-! ### Polar coordinates -/

/-- **The area as an ordinary integral.** Integrating over the polar box with the weight `1 - r` is
integrating over the unit disk. -/
theorem lintegral_box (f : ℂ → ℝ≥0∞) :
    ∫⁻ x in IvanovPolar.box, ENNReal.ofReal (1 - x.2) * f (chart x) =
      ∫⁻ w in ball (0 : ℂ) 1, f w := by
  -- `(θ, r) ↦ (1 - r, θ - π)` takes the box to the polar coordinates of `-chart (θ, r)`
  set e : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.prodComm ℝ ℝ).trans
    ((Homeomorph.subLeft (1 : ℝ)).prodCongr (Homeomorph.subRight π)) with he
  have hex : ∀ x, e x = (1 - x.2, x.1 - π) := fun _ => rfl
  have hep : MeasurePreserving e volume volume :=
    ((Measure.measurePreserving_sub_left volume (1 : ℝ)).prod
      (measurePreserving_sub_right volume π)).comp Measure.measurePreserving_swap
  set g : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator f with hg
  have hpt : ∀ x : ℝ × ℝ, -(Complex.polarCoord.symm (e x)) =
      ((1 - x.2 : ℝ) : ℂ) * exp (x.1 * I) := fun x => by
    rw [hex, Complex.polarCoord_symm_apply, Real.cos_sub_pi, Real.sin_sub_pi, Complex.exp_mul_I]
    push_cast
    ring
  have hpre : e ⁻¹' polarCoord.target = Ioo 0 (2 * π) ×ˢ Iio 1 := by
    ext x
    simp only [mem_preimage, hex, polarCoord_target, mem_prod, mem_Ioi, mem_Ioo, mem_Iio]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  have hbox : (Ioo 0 (2 * π) ×ˢ Ioo 0 1 : Set (ℝ × ℝ)) =ᵐ[volume] IvanovPolar.box :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hind : ∀ x ∈ (Ioo 0 (2 * π) ×ˢ Iio 1 : Set (ℝ × ℝ)),
      ENNReal.ofReal (e x).1 • g (-(Complex.polarCoord.symm (e x))) =
        {x : ℝ × ℝ | 0 < x.2}.indicator (fun x => ENNReal.ofReal (1 - x.2) * f (chart x)) x := by
    intro x hx
    have hx2 : x.2 < 1 := hx.2
    have hn : ‖((1 - x.2 : ℝ) : ℂ) * exp (x.1 * I)‖ = 1 - x.2 := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hpt, smul_eq_mul]
    by_cases h0 : 0 < x.2
    · rw [indicator_of_mem (show x ∈ {x : ℝ × ℝ | 0 < x.2} from h0), hg, indicator_of_mem
        (by rw [mem_ball_zero_iff, hn]; linarith), chart, clamp01_of_mem ⟨h0.le, hx2.le⟩]
      rfl
    · rw [indicator_of_notMem (show x ∉ {x : ℝ × ℝ | 0 < x.2} from h0), hg, indicator_of_notMem
        (by rw [mem_ball_zero_iff, hn]; linarith), mul_zero]
  symm
  calc ∫⁻ w in ball (0 : ℂ) 1, f w = ∫⁻ w, g w := (lintegral_indicator measurableSet_ball f).symm
    _ = ∫⁻ w, g (-w) := (lintegral_neg_eq_self g).symm
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • g (-(Complex.polarCoord.symm p)) :=
        (Complex.lintegral_comp_polarCoord_symm fun w => g (-w)).symm
    _ = ∫⁻ x in e ⁻¹' polarCoord.target,
          ENNReal.ofReal (e x).1 • g (-(Complex.polarCoord.symm (e x))) :=
        (hep.setLIntegral_comp_preimage_emb e.measurableEmbedding _ _).symm
    _ = ∫⁻ x in Ioo 0 (2 * π) ×ˢ Iio 1,
          {x : ℝ × ℝ | 0 < x.2}.indicator (fun x => ENNReal.ofReal (1 - x.2) * f (chart x)) x := by
        rw [hpre]
        exact setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Iio) hind
    _ = ∫⁻ x in Ioo 0 (2 * π) ×ˢ Ioo 0 1, ENNReal.ofReal (1 - x.2) * f (chart x) := by
        rw [setLIntegral_indicator (measurableSet_lt measurable_const measurable_snd)]
        congr 2
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioo, mem_Iio]
        tauto
    _ = _ := setLIntegral_congr hbox

/-! ### Frames that are not positive -/

/-- `detC` is the determinant. -/
theorem detC_eq_det (L : ℂ →L[ℝ] ℂ) : detC L = L.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, detC]

/-- The complex-linear part of a real-linear map of `ℂ`. -/
def linC (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 - I * L I) / 2

/-- The conjugate-linear part of a real-linear map of `ℂ`. -/
def conjC (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 + I * L I) / 2

theorem eq_linC_add_conjC (L : ℂ →L[ℝ] ℂ) (u : ℂ) :
    L u = linC L * u + conjC L * (starRingEnd ℂ) u := by
  have h : L u = u.re * L 1 + u.im * L I := by
    rw [map_eq, real_smul, real_smul]
  have h2 : (starRingEnd ℂ) u = u.re - u.im * I := by
    apply Complex.ext <;> simp
  have h3 : u = u.re + u.im * I := (re_add_im u).symm
  rw [h, linC, conjC, h2]
  conv_rhs => rw [h3]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  linear_combination ((u.im : ℂ) * L I) * I_sq

theorem detC_eq_sub (L : ℂ →L[ℝ] ℂ) : detC L = ‖linC L‖ ^ 2 - ‖conjC L‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, linC, conjC, detC]
  simp
  ring

theorem continuous_detC : Continuous detC := by
  simp only [funext detC_eq_det]
  exact ContinuousLinearMap.continuous_det

/-- Composition with the rotation that makes the complex-linear part a positive real number. -/
def turn (L : ℂ ≃L[ℝ] ℂ) : ℂ ≃L[ℝ] ℂ :=
  L.trans (rotation (Circle.exp (-arg (linC L)))).toContinuousLinearEquiv

theorem turn_apply (L : ℂ ≃L[ℝ] ℂ) (u : ℂ) :
    turn L u = exp ((-arg (linC L) : ℝ) * I) * L u := rfl

theorem norm_turn (L : ℂ ≃L[ℝ] ℂ) (u : ℂ) : ‖turn L u‖ = ‖L u‖ := by
  rw [turn_apply, norm_mul, norm_exp_ofReal_mul_I, one_mul]

theorem exp_neg_arg_mul (a : ℂ) : exp ((-arg a : ℝ) * I) * a = ‖a‖ :=
  calc exp ((-arg a : ℝ) * I) * a
      = exp ((-arg a : ℝ) * I) * (‖a‖ * exp (arg a * I)) := by rw [norm_mul_exp_arg_mul_I]
    _ = ‖a‖ * (exp ((-arg a : ℝ) * I) * exp (arg a * I)) := by ring
    _ = ‖a‖ := by rw [← Complex.exp_add]; simp

/-- The rotated frame is positive if the determinant is. -/
theorem turn_isPositive {L : ℂ ≃L[ℝ] ℂ} (h : 0 < detC (L : ℂ →L[ℝ] ℂ)) :
    IsPositive (turn L : ℂ →L[ℝ] ℂ) := by
  intro u hu
  rw [ContinuousLinearEquiv.coe_coe, turn_apply]
  set c := exp ((-arg (linC L) : ℝ) * I) with hc
  have hu2 : u * (starRingEnd ℂ) u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  have h1 : c * L u * (starRingEnd ℂ) u =
      ((‖linC L‖ * ‖u‖ ^ 2 : ℝ) : ℂ) + c * conjC L * (starRingEnd ℂ) u ^ 2 := by
    have h2 := exp_neg_arg_mul (linC L)
    have h3 := eq_linC_add_conjC L u
    rw [ContinuousLinearEquiv.coe_coe] at h3
    rw [h3, ofReal_mul]
    linear_combination (u * (starRingEnd ℂ) u) * h2 + (‖linC L‖ : ℂ) * hu2
  have hlt : ‖conjC L‖ < ‖linC L‖ := by
    rw [detC_eq_sub] at h
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have h4 : -(‖conjC L‖ * ‖u‖ ^ 2) ≤ (c * conjC L * (starRingEnd ℂ) u ^ 2).re := by
    refine neg_le_of_abs_le ((abs_re_le_norm _).trans (le_of_eq ?_))
    rw [norm_mul, norm_mul, hc, norm_exp_ofReal_mul_I, one_mul, norm_pow, norm_conj]
  have h5 : 0 < ‖u‖ ^ 2 := by positivity
  rw [h1, add_re, ofReal_re]
  nlinarith

theorem det_turn (L : ℂ ≃L[ℝ] ℂ) : detC (turn L : ℂ →L[ℝ] ℂ) = detC (L : ℂ →L[ℝ] ℂ) := by
  have h1 : linC (turn L : ℂ →L[ℝ] ℂ) = exp ((-arg (linC L) : ℝ) * I) * linC L := by
    simp only [linC, ContinuousLinearEquiv.coe_coe, turn_apply]; ring
  have h2 : conjC (turn L : ℂ →L[ℝ] ℂ) = exp ((-arg (linC L) : ℝ) * I) * conjC L := by
    simp only [conjC, ContinuousLinearEquiv.coe_coe, turn_apply]; ring
  rw [detC_eq_sub, detC_eq_sub, h1, h2, norm_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul,
    one_mul]

theorem continuous_linC : Continuous linC := by
  have h1 : Continuous fun L : ℂ →L[ℝ] ℂ => L 1 := (ContinuousLinearMap.apply ℝ ℂ 1).continuous
  have hI : Continuous fun L : ℂ →L[ℝ] ℂ => L I := (ContinuousLinearMap.apply ℝ ℂ I).continuous
  exact (h1.sub (continuous_const.mul hI)).div_const 2

theorem continuousOn_turn {s : Set ℂ} (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) s)
    (h : ∀ w ∈ s, 0 < detC (A w : ℂ →L[ℝ] ℂ)) :
    ContinuousOn (fun w => (turn (A w) : ℂ →L[ℝ] ℂ)) s := by
  have hne : ∀ w ∈ s, linC (A w) ≠ 0 := fun w hw h0 => by
    have := h w hw
    rw [detC_eq_sub, h0, norm_zero] at this
    nlinarith [sq_nonneg ‖conjC (A w : ℂ →L[ℝ] ℂ)‖]
  have hq : ContinuousOn (fun w => (‖linC (A w)‖ : ℂ) / linC (A w)) s :=
    ((continuous_ofReal.comp continuous_linC.norm).comp_continuousOn hA).div
      (continuous_linC.comp_continuousOn hA) hne
  refine (hq.smul hA).congr fun w hw => ContinuousLinearMap.ext fun u => ?_
  change exp ((-arg (linC (A w)) : ℝ) * I) * A w u = (‖linC (A w)‖ : ℂ) / linC (A w) * A w u
  rw [← eq_div_of_mul_eq (hne w hw) (exp_neg_arg_mul _)]

/-- The determinant of a continuous frame has the same sign everywhere on the closed disk. -/
theorem detC_pos_or_neg (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) :
    (∀ w ∈ closedBall (0 : ℂ) 1, 0 < detC (A w : ℂ →L[ℝ] ℂ)) ∨
      ∀ w ∈ closedBall (0 : ℂ) 1, detC (A w : ℂ →L[ℝ] ℂ) < 0 := by
  by_contra! h
  obtain ⟨⟨w, hw, h1⟩, w', hw', h2⟩ := h
  obtain ⟨x, -, h0⟩ := (convex_closedBall (0 : ℂ) 1).isPreconnected.intermediate_value hw hw'
    (continuous_detC.comp_continuousOn hA) ⟨h1, h2⟩
  exact det_ne_zero (A x) ((detC_eq_det _).symm.trans h0)

/-- **Every continuous frame can be made positive.** It is composed with rotations, and with the
reflection if its determinant is negative. This changes neither lengths nor areas. -/
theorem exists_positive_frame
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) :
    ∃ B : ℂ → (ℂ ≃L[ℝ] ℂ), ContinuousOn (fun w => (B w : ℂ →L[ℝ] ℂ)) (closedBall 0 1) ∧
      (∀ w u, ‖B w u‖ = ‖A w u‖) ∧ ∀ w ∈ closedBall (0 : ℂ) 1,
        IsPositive (B w : ℂ →L[ℝ] ℂ) ∧ detC (B w : ℂ →L[ℝ] ℂ) = |(A w : ℂ →L[ℝ] ℂ).det| := by
  simp only [← detC_eq_det]
  rcases detC_pos_or_neg hA with h | h
  · exact ⟨fun w => turn (A w), continuousOn_turn hA h, fun w u => norm_turn _ u, fun w hw =>
      ⟨turn_isPositive (h w hw), by rw [det_turn, abs_of_pos (h w hw)]⟩⟩
  · have hdet : ∀ w, detC ((A w).trans conjCLE : ℂ →L[ℝ] ℂ) = -detC (A w : ℂ →L[ℝ] ℂ) :=
      fun w => by simp [detC]; ring
    have hpos : ∀ w ∈ closedBall (0 : ℂ) 1, 0 < detC ((A w).trans conjCLE : ℂ →L[ℝ] ℂ) :=
      fun w hw => by rw [hdet]; exact neg_pos.2 (h w hw)
    have hA' : ContinuousOn (fun w => ((A w).trans conjCLE : ℂ →L[ℝ] ℂ)) (closedBall 0 1) :=
      (continuousOn_const (c := (conjCLE : ℂ →L[ℝ] ℂ))).clm_comp hA
    exact ⟨fun w => turn ((A w).trans conjCLE), continuousOn_turn hA' hpos,
      fun w u => (norm_turn _ u).trans (norm_conj _), fun w hw =>
      ⟨turn_isPositive (hpos w hw), by rw [det_turn, hdet, abs_of_neg (h w hw)]⟩⟩

/-! ### The area of the disk -/

/-- **Ivanov's bound for disks, as an ordinary integral.** Let `‖A(w) ·‖` be a continuous metric on
the closed unit disk. If the boundary circle has speed at most one, and antipodal boundary points
have distance at least `π`, then `∫ |det A| ≥ 2π`. The frame `A` need not be positive. -/
theorem two_pi_le_lintegral_det
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1))
    (hunit : ∀ θ : ℝ, ‖A (exp (θ * I)) (exp (θ * I) * I)‖ ≤ 1)
    (hanti : ∀ p : ℂ, ‖p‖ = 1 → π ≤ diskDist A p (-p)) :
    ENNReal.ofReal (2 * π) ≤
      ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal |(A w : ℂ →L[ℝ] ℂ).det| := by
  obtain ⟨B, hB, hBn, hBp⟩ := exists_positive_frame hA
  have hdist : ∀ p q, diskDist B p q = diskDist A p q := fun p q => by
    simp only [diskDist, lengths, len, hBn]
  have h := IvanovShortestPaths.two_pi_le_area B hB
    (fun w hw => (hBp w (mem_closedBall_zero_iff.2 hw)).1)
    (fun θ => by rw [hBn]; exact hunit θ) (fun p hp => by rw [hdist]; exact hanti p hp)
  have hm : MeasurableSet IvanovPolar.box := measurableSet_Icc.prod measurableSet_Icc
  have hch : ∀ x, chart x ∈ closedBall (0 : ℂ) 1 := fun x =>
    mem_closedBall_zero_iff.2 (norm_chart_le x)
  have hint : IntegrableOn (fun x : ℝ × ℝ => detC (B (chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2))
      IvanovPolar.box := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    exact ((continuous_detC.comp_continuousOn hB).comp lipschitz_chart.continuous.continuousOn
      fun x _ => hch x).mul (by fun_prop)
  have hpt : ∀ x ∈ IvanovPolar.box, ENNReal.ofReal (detC (B (chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2)) =
      ENNReal.ofReal (1 - x.2) * ENNReal.ofReal |(A (chart x) : ℂ →L[ℝ] ℂ).det| := fun x hx => by
    rw [(hBp _ (hch x)).2, mul_comm, ENNReal.ofReal_mul (sub_nonneg.2 hx.2.2)]
  calc ENNReal.ofReal (2 * π)
      ≤ ENNReal.ofReal (∫ x in IvanovPolar.box, detC (B (chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2)) :=
        ENNReal.ofReal_le_ofReal h
    _ = ∫⁻ x in IvanovPolar.box, ENNReal.ofReal (detC (B (chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2)) :=
        ofReal_integral_eq_lintegral_ofReal hint <| ae_restrict_of_forall_mem hm fun x hx =>
          mul_nonneg ((abs_nonneg _).trans_eq (hBp _ (hch x)).2.symm) (sub_nonneg.2 hx.2.2)
    _ = _ := (setLIntegral_congr_fun hm hpt).trans
        (lintegral_box fun w => ENNReal.ofReal |(A w : ℂ →L[ℝ] ℂ).det|)

/-! ### Metric spaces with a disk chart -/

/-- **The metric is the first-order part of the distance, from above**: a segment near `z` has
length at most `‖A z (w₂ - w₁)‖ + ε ‖w₂ - w₁‖`. -/
theorem exists_diskDist_le
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) (hz : ‖z‖ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ w₁ ∈ closedBall (0 : ℂ) 1 ∩ ball z δ, ∀ w₂ ∈ closedBall (0 : ℂ) 1 ∩ ball z δ,
      diskDist A w₁ w₂ ≤ ‖A z (w₂ - w₁)‖ + ε * ‖w₂ - w₁‖ := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.1 (hA z (mem_closedBall_zero_iff.2 hz))
    ε hε
  refine ⟨δ, hδ, fun w₁ h₁ w₂ h₂ => ?_⟩
  have hseg := isCurve_segment (mem_closedBall_zero_iff.1 h₁.1) (mem_closedBall_zero_iff.1 h₂.1)
  refine hseg.diskDist_le.trans ?_
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖A (w₁ + t • (w₂ - w₁))
      (deriv (fun t : ℝ => w₁ + t • (w₂ - w₁)) t)‖ ≤ ‖A z (w₂ - w₁)‖ + ε * ‖w₂ - w₁‖ := by
    intro t ht
    rw [deriv_segment]
    set x := w₁ + t • (w₂ - w₁) with hx
    have hxs : x ∈ closedBall (0 : ℂ) 1 ∩ ball z δ :=
      ((convex_closedBall (0 : ℂ) 1).inter (convex_ball z δ)).add_smul_sub_mem h₁ h₂ ht
    have h2 : ‖(A x : ℂ →L[ℝ] ℂ) - A z‖ ≤ ε := by
      rw [← dist_eq_norm]; exact (hnear hxs.1 hxs.2).le
    calc ‖A x (w₂ - w₁)‖ = ‖A z (w₂ - w₁) + ((A x : ℂ →L[ℝ] ℂ) - A z) (w₂ - w₁)‖ := by simp
      _ ≤ ‖A z (w₂ - w₁)‖ + ε * ‖w₂ - w₁‖ := (norm_add_le _ _).trans (add_le_add_right
          ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)) _)
  have h := intervalIntegral.integral_mono_on zero_le_one (hseg.intervalIntegrable hA)
    (intervalIntegrable_const (c := ‖A z (w₂ - w₁)‖ + ε * ‖w₂ - w₁‖)) hle
  rwa [intervalIntegral.integral_const, sub_zero, one_smul] at h

section Chart

variable {M : Type*} [MetricSpace M] {Φ : ℂ → M} {p q : ℂ}

/-- `Φ` is a chart of `M` by the closed unit disk in which the distance of `M` is, to first order,
the continuous metric `‖A(z) ·‖`: for `w₁, w₂` near `z`, the distance of `Φ w₁` and `Φ w₂` differs
from `‖A z (w₁ - w₂)‖` at most by `ε ‖w₁ - w₂‖`. The metric need not be conformal. -/
structure IsDiskChart (A : ℂ → (ℂ ≃L[ℝ] ℂ)) (Φ : ℂ → M) : Prop where
  continuousOn : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)
  injOn : InjOn Φ (ball 0 1)
  metric : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0,
    ∀ w₁ ∈ closedBall (0 : ℂ) 1 ∩ ball z δ, ∀ w₂ ∈ closedBall (0 : ℂ) 1 ∩ ball z δ,
      |dist (Φ w₁) (Φ w₂) - ‖A z (w₁ - w₂)‖| ≤ ε * ‖w₁ - w₂‖

namespace IsDiskChart

/-- Near a point, distances and lengths differ at most by the factor `1 + ε`. -/
theorem exists_ratio (h : IsDiskChart A Φ) (hz : z ∈ closedBall (0 : ℂ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w₁ ∈ closedBall (0 : ℂ) 1 ∩ ball z δ, ∀ w₂ ∈ closedBall (0 : ℂ) 1 ∩ ball z δ,
      dist (Φ w₁) (Φ w₂) ≤ (1 + ε) * ‖A z (w₁ - w₂)‖ ∧
        ‖A z (w₁ - w₂)‖ ≤ (1 + ε) * dist (Φ w₁) (Φ w₂) := by
  obtain ⟨c, hc, hcA⟩ := exists_mul_norm_le h.continuousOn
  have h1 : 0 < 1 + ε := by positivity
  obtain ⟨δ, hδ, hd⟩ := h.metric z hz (c * (ε / (1 + ε))) (by positivity)
  refine ⟨δ, hδ, fun w₁ h₁ w₂ h₂ => ?_⟩
  have h2 := abs_le.1 (hd w₁ h₁ w₂ h₂)
  have h3 : c * (ε / (1 + ε)) * ‖w₁ - w₂‖ ≤ ε / (1 + ε) * ‖A z (w₁ - w₂)‖ := by
    rw [mul_right_comm, mul_comm]
    exact mul_le_mul_of_nonneg_left (hcA z hz _) (by positivity)
  have h4 : ε / (1 + ε) * ‖A z (w₁ - w₂)‖ ≤ ε * ‖A z (w₁ - w₂)‖ :=
    mul_le_mul_of_nonneg_right (div_le_self hε.le (by linarith)) (norm_nonneg _)
  have h5 : ‖A z (w₁ - w₂)‖ / (1 + ε) =
      ‖A z (w₁ - w₂)‖ - ε / (1 + ε) * ‖A z (w₁ - w₂)‖ := by field_simp; ring
  refine ⟨by linarith [h2.2], ?_⟩
  rw [mul_comm, ← div_le_iff₀ h1, h5]
  linarith [h2.1]

/-- The chart is Lipschitz on the closed disk. -/
theorem exists_lipschitzOnWith (h : IsDiskChart A Φ) :
    ∃ K, LipschitzOnWith K Φ (closedBall 0 1) := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
    fun z hz => ?_
  obtain ⟨δ, hδ, hd⟩ := h.exists_ratio hz one_pos
  refine ⟨2 * ‖(A z : ℂ →L[ℝ] ℂ)‖₊, _, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ)), LipschitzOnWith.of_dist_le_mul
    fun w₁ h₁ w₂ h₂ => (hd w₁ h₁ w₂ h₂).1.trans ?_⟩
  rw [NNReal.coe_mul, coe_nnNorm, dist_eq_norm, mul_assoc, NNReal.coe_ofNat, one_add_one_eq_two]
  exact mul_le_mul_of_nonneg_left ((A z : ℂ →L[ℝ] ℂ).le_opNorm _) zero_le_two

/-- Distances in `M` are at most the distances of the metric: a curve in the disk is at least as
long as its end points are far apart in `M`. -/
theorem dist_le_diskDist (h : IsDiskChart A Φ) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    dist (Φ p) (Φ q) ≤ diskDist A p q := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  have h1 := IvanovShortestPaths.abs_sub_le_diskDist h.continuousOn (K := K)
    (f := fun w => dist (Φ w) (Φ p)) (LipschitzOnWith.of_dist_le_mul fun w₁ h₁ w₂ h₂ =>
      (abs_dist_sub_le _ _ _).trans (hK.dist_le_mul _ h₁ _ h₂)) (fun z hz ε hε => ?_) hp hq
  · rwa [dist_self, sub_zero, abs_of_nonneg dist_nonneg, dist_comm] at h1
  · obtain ⟨δ, hδ, hd⟩ := h.exists_ratio hz hε
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ)]
      with w hw hwδ
    exact (abs_dist_sub_le _ _ _).trans (hd w ⟨hw, hwδ⟩ z ⟨hz, mem_ball_self hδ⟩).1

/-- If the boundary circle moves distances at most by the angle, it has speed at most one. -/
theorem norm_boundary_le (h : IsDiskChart A Φ)
    (hb : ∀ s t : ℝ, dist (Φ (exp (s * I))) (Φ (exp (t * I))) ≤ |s - t|) (θ : ℝ) :
    ‖A (exp (θ * I)) (exp (θ * I) * I)‖ ≤ 1 := by
  have hD : ∀ t : ℝ, exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  have hexp : HasDerivAt (fun t : ℝ => exp (t * I)) (exp (θ * I) * I) θ := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
      simpa using (hasDerivAt_id' θ).ofReal_comp.mul_const I
    exact h1.cexp
  have hB : HasDerivAt (fun t : ℝ => (A (exp (θ * I)) : ℂ →L[ℝ] ℂ) (exp (t * I)))
      ((A (exp (θ * I)) : ℂ →L[ℝ] ℂ) (exp (θ * I) * I)) θ :=
    (A (exp (θ * I)) : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt θ hexp
  refine le_of_forall_pos_le_add fun ε hε => hB.le_of_lip' (by positivity) ?_
  obtain ⟨δ, hδ, hd⟩ := h.exists_ratio (hD θ) hε
  filter_upwards [hexp.continuousAt.eventually (ball_mem_nhds _ hδ)] with t ht
  rw [← map_sub]
  refine (hd _ ⟨hD t, ht⟩ _ ⟨hD θ, mem_ball_self hδ⟩).2.trans ?_
  rw [Real.norm_eq_abs]
  gcongr
  exact hb t θ

/-- **The Hausdorff area is at least the area integral**: `(4/π) ∫ |det A| ≤ μH[2] (M)`. -/
theorem lintegral_det_le [MeasurableSpace M] [BorelSpace M] (h : IsDiskChart A Φ) :
    ENNReal.ofReal (4 / π) * ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal |(A w : ℂ →L[ℝ] ℂ).det| ≤
      μH[2] (univ : Set M) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [← ENNReal.ofReal_mul (show 0 ≤ 4 / π by positivity)]
  refine (lintegral_det_le_muH measurableSet_ball (hK.continuousOn.mono ball_subset_closedBall)
    h.injOn (h.continuousOn.mono ball_subset_closedBall) fun z hz ε hε => ?_).trans
    (measure_mono (subset_univ _))
  obtain ⟨δ, hδ, hd⟩ := h.exists_ratio (ball_subset_closedBall hz) hε
  exact ⟨δ, hδ, fun w₁ h₁ w₂ h₂ => (hd w₁ ⟨ball_subset_closedBall h₁.1, h₁.2⟩ w₂
    ⟨ball_subset_closedBall h₂.1, h₂.2⟩).2⟩

/-- **`8 ≤ μH[2]` for a metric space with a disk chart**, if the boundary circle moves distances at
most by the angle, and antipodal boundary points have distance at least `π`. -/
theorem eight_le_muH [MeasurableSpace M] [BorelSpace M] (h : IsDiskChart A Φ)
    (hb : ∀ s t : ℝ, dist (Φ (exp (s * I))) (Φ (exp (t * I))) ≤ |s - t|)
    (hanti : ∀ p : ℂ, ‖p‖ = 1 → π ≤ dist (Φ p) (Φ (-p))) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  have harea := two_pi_le_lintegral_det h.continuousOn (h.norm_boundary_le hb) fun p hp =>
    (hanti p hp).trans (h.dist_le_diskDist hp.le (by rw [norm_neg]; exact hp.le))
  rw [eight_eq_four_div_pi_mul_two_pi]
  exact (mul_le_mul_right harea _).trans h.lintegral_det_le

/-- **A disk with the distance of a continuous metric has a disk chart.** If the distance of `M` is
the distance `diskDist A` of a continuous metric on the closed unit disk, the infimum of the
lengths of curves, then it is `‖A(z) ·‖` to first order. -/
theorem of_dist_eq (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1))
    (hΦ : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → dist (Φ z) (Φ w) = diskDist A z w) :
    IsDiskChart A Φ where
  continuousOn := hA
  injOn z hz w hw hzw := by
    have hz1 := (mem_ball_zero_iff.1 hz).le
    have hw1 := (mem_ball_zero_iff.1 hw).le
    refine IvanovShortestPaths.eq_of_diskDist_le_zero hA hz1 hw1 ?_
    rw [← hΦ z w hz1 hw1, hzw, dist_self]
  metric z hz ε hε := by
    obtain ⟨L, hL⟩ := exists_lipschitzOnWith_diskDist hA
    have hz1 := mem_closedBall_zero_iff.1 hz
    obtain ⟨δ₁, hδ₁, h1⟩ := IvanovShortestPaths.exists_norm_le_diskDist hA hz1
      (ε := ε / (L + 1)) (by positivity)
    obtain ⟨δ₂, hδ₂, h2⟩ := exists_diskDist_le hA hz1 hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w₁ hw₁ w₂ hw₂ => ?_⟩
    have hlo := h1 w₁ ⟨hw₁.1, ball_subset_ball (min_le_left _ _) hw₁.2⟩ w₂
      ⟨hw₂.1, ball_subset_ball (min_le_left _ _) hw₂.2⟩
    have hhi := h2 w₁ ⟨hw₁.1, ball_subset_ball (min_le_right _ _) hw₁.2⟩ w₂
      ⟨hw₂.1, ball_subset_ball (min_le_right _ _) hw₂.2⟩
    have hn1 := mem_closedBall_zero_iff.1 hw₁.1
    have hLip : diskDist A w₁ w₂ ≤ L * ‖w₂ - w₁‖ := by
      have := (hL w₁ hn1).dist_le_mul w₂ hw₂.1 w₁ hw₁.1
      rwa [diskDist_self A hn1, dist_zero_right, Real.norm_of_nonneg (diskDist_nonneg _ _ _),
        dist_eq_norm] at this
    have h3 : ε / (L + 1) * diskDist A w₁ w₂ ≤ ε * ‖w₂ - w₁‖ := by
      calc ε / (L + 1) * diskDist A w₁ w₂ ≤ ε / (L + 1) * ((L + 1) * ‖w₂ - w₁‖) := by
            gcongr
            linarith [norm_nonneg (w₂ - w₁)]
        _ = ε * ‖w₂ - w₁‖ := by field_simp
    rw [hΦ w₁ w₂ hn1 (mem_closedBall_zero_iff.1 hw₂.1), ← norm_neg (A z (w₁ - w₂)), ← map_neg,
      neg_sub, norm_sub_rev w₁ w₂, abs_le]
    exact ⟨by linarith, by linarith⟩

end IsDiskChart

/-! ### Isometric fillings of the circle -/

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Gromov's bound for disks: `8 ≤ μH[2](M)`.** Let `M` be an isometric filling of the circle of
length `2π`. Suppose that `M` has a chart `Φ` by the closed unit disk in which the distance is, to
first order, a continuous metric `‖A(z) ·‖`, and that `Φ` runs along the boundary by arc length,
`Φ (e^{iθ}) = ι θ`. Then `8 ≤ μH[2](M)`, that is, `M` has area at least `2π`.

The metric need not be conformal to the round one, and nothing is assumed about shortest paths. -/
theorem eight_le_muH_of_isometricFilling (F : IsometricFilling M) (h : IsDiskChart A Φ)
    (hbdry : ∀ θ : ℝ, Φ (Circle.exp θ) = F.ι (θ : Circle2Pi)) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  refine h.eight_le_muH (fun s t => ?_) fun p hp => ?_
  · rw [← Circle.coe_exp, ← Circle.coe_exp, hbdry, hbdry, F.isometry_ι.dist_eq, dist_eq_norm,
      ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  · have h1 := ConformalHemisphereFilling.dist_ι_antipodal F (arg p + π / 2)
    have hp1 : ((Circle.exp (arg p + π / 2 - π / 2) : Circle) : ℂ) = p := by
      have := norm_mul_exp_arg_mul_I p
      rw [hp, ofReal_one, one_mul] at this
      rw [Circle.coe_exp, add_sub_cancel_right, this]
    have hp2 : ((Circle.exp (arg p + π / 2 + π / 2) : Circle) : ℂ) = -p := by
      rw [show arg p + π / 2 + π / 2 = arg p + π / 2 - π / 2 + π by ring, Circle.exp_add,
        Circle.coe_mul, hp1, Circle.coe_exp, exp_pi_mul_I, mul_neg_one]
    rw [← hbdry, ← hbdry, hp1, hp2] at h1
    exact h1.ge

/-- **Gromov's bound for a disk with its own distance.** The same for a filling whose distance is
the distance `diskDist A` of a continuous metric on the closed unit disk, the infimum of the
lengths of the curves in the disk. -/
theorem eight_le_muH_of_dist_eq (F : IsometricFilling M)
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1))
    (hΦ : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → dist (Φ z) (Φ w) = diskDist A z w)
    (hbdry : ∀ θ : ℝ, Φ (Circle.exp θ) = F.ι (θ : Circle2Pi)) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  eight_le_muH_of_isometricFilling F (.of_dist_eq hA hΦ) hbdry

end Chart

/-! ### The disk with the distance of a continuous metric -/

/-- `cdist` is the distance on the circle of length `2π`. -/
theorem cdist_eq_norm (s : ℝ) : IvanovPeriodic.cdist s = ‖(s : Circle2Pi)‖ := by
  have hper : Function.Periodic (fun s : ℝ => IvanovPeriodic.cdist s - ‖(s : Circle2Pi)‖)
      (2 * π) := fun s => by
    simp only
    rw [IvanovPeriodic.cdist_periodic, AddCircle.coe_add_period]
  obtain ⟨y, hy, h⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos s
  refine sub_eq_zero.1 (h.trans (sub_eq_zero.2 ?_))
  rw [IvanovPeriodic.cdist_of_mem hy, IvanovBoundary.circDist, sub_zero, abs_of_nonneg hy.1]
  have h2 : |2 * π| = 2 * π := abs_of_pos Real.two_pi_pos
  rcases le_total y π with hyπ | hyπ
  · rw [min_eq_left (by linarith), (AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').2
      (by rw [h2, abs_of_nonneg hy.1]; linarith), abs_of_nonneg hy.1]
  · have h3 : ((y - 2 * π : ℝ) : Circle2Pi) = (y : Circle2Pi) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [min_eq_right (by linarith), ← h3, (AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').2
      (by rw [h2, abs_of_neg (by linarith [hy.2])]; linarith), abs_of_neg (by linarith [hy.2])]
    ring

/-- The closed unit disk with the distance `diskDist A` of the continuous metric `‖A(w) ·‖`. -/
@[ext]
structure DiskSpace (A : ℂ → (ℂ ≃L[ℝ] ℂ))
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) where
  /-- The point of the disk. -/
  val : ℂ
  norm_le : ‖val‖ ≤ 1

namespace DiskSpace

variable {hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)}

instance : MetricSpace (DiskSpace A hA) where
  dist x y := diskDist A x.val y.val
  dist_self x := diskDist_self A x.norm_le
  dist_comm x y := diskDist_comm A x.val y.val
  dist_triangle x y w := diskDist_triangle hA x.norm_le y.norm_le w.norm_le
  eq_of_dist_eq_zero {x y} h :=
    DiskSpace.ext (IvanovShortestPaths.eq_of_diskDist_le_zero hA x.norm_le y.norm_le h.le)

instance : MeasurableSpace (DiskSpace A hA) := borel _

instance : BorelSpace (DiskSpace A hA) := ⟨rfl⟩

theorem dist_def (x y : DiskSpace A hA) : dist x y = diskDist A x.val y.val := rfl

/-- The points of the disk are those of the Euclidean disk. -/
def equiv (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) :
    closedBall (0 : ℂ) 1 ≃ DiskSpace A hA where
  toFun x := ⟨x.1, mem_closedBall_zero_iff.1 x.2⟩
  invFun x := ⟨x.val, mem_closedBall_zero_iff.2 x.norm_le⟩

theorem continuous_equiv : Continuous (equiv hA) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_diskDist hA
  refine (LipschitzWith.of_dist_le_mul (K := L) fun x y => ?_).continuous
  have hx := mem_closedBall_zero_iff.1 x.2
  have h := (hL x.1 hx).dist_le_mul y.1 y.2 x.1 x.2
  rwa [diskDist_self A hx, dist_zero_right, Real.norm_of_nonneg (diskDist_nonneg _ _ _),
    dist_comm] at h

/-- The disk is homeomorphic to the Euclidean disk. -/
def homeo (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) :
    closedBall (0 : ℂ) 1 ≃ₜ DiskSpace A hA :=
  continuous_equiv.homeoOfEquivCompactToT2

instance : CompactSpace (DiskSpace A hA) := (homeo hA).compactSpace

/-- The boundary circle of the disk. -/
def rim (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) (θ : Circle2Pi) :
    DiskSpace A hA := ⟨AddCircle.toCircle θ, (Circle.norm_coe _).le⟩

/-- If the boundary circle has speed at most one, and antipodal boundary points have distance at
least `π`, then the boundary circle has no shortcuts. -/
theorem isometry_rim (hunit : ∀ θ : ℝ, ‖A (exp (θ * I)) (exp (θ * I) * I)‖ ≤ 1)
    (hanti : ∀ p : ℂ, ‖p‖ = 1 → π ≤ diskDist A p (-p)) : Isometry (rim hA) := by
  refine Isometry.of_dist_eq fun θ φ => ?_
  induction θ using QuotientAddGroup.induction_on with | H α => ?_
  induction φ using QuotientAddGroup.induction_on with | H β => ?_
  change diskDist A (AddCircle.toCircle (α : Circle2Pi)) (AddCircle.toCircle (β : Circle2Pi)) =
    dist (α : Circle2Pi) (β : Circle2Pi)
  rw [Hemisphere.toCircle_coe, Hemisphere.toCircle_coe, diskDist_circle hA hunit hanti,
    cdist_eq_norm, AddCircle.coe_sub, dist_comm, dist_eq_norm]

/-- **Every such disk is an isometric filling of the circle** of length `2π`. That the boundary
circle is not a retract is Brouwer's theorem, in `IsometricFilling.ofDiskHomeomorph`. -/
def filling (hunit : ∀ θ : ℝ, ‖A (exp (θ * I)) (exp (θ * I) * I)‖ ≤ 1)
    (hanti : ∀ p : ℂ, ‖p‖ = 1 → π ≤ diskDist A p (-p)) : IsometricFilling (DiskSpace A hA) :=
  IsometricFilling.ofDiskHomeomorph (rim hA) (isometry_rim hunit hanti) (homeo hA).symm
    (fun θ => mem_sphere_zero_iff_norm.2 (Circle.norm_coe (AddCircle.toCircle θ))) fun z hz => by
      refine ⟨(arg z : Circle2Pi), ?_⟩
      change ((AddCircle.toCircle (arg z : Circle2Pi) : Circle) : ℂ) = z
      have h := norm_mul_exp_arg_mul_I z
      rwa [mem_sphere_zero_iff_norm.1 hz, ofReal_one, one_mul, ← Hemisphere.toCircle_coe] at h

/-- **Gromov's bound for every continuous metric on the disk.** Let `‖A(w) ·‖` be a continuous
metric on the closed unit disk. If the boundary circle has speed at most one, and antipodal
boundary points have distance at least `π`, then the disk with the distance of this metric has
`8 ≤ μH[2]`, that is, area at least `2π`. The disk is an isometric filling of the circle, see
`filling`. -/
theorem eight_le_muH (hunit : ∀ θ : ℝ, ‖A (exp (θ * I)) (exp (θ * I) * I)‖ ≤ 1)
    (hanti : ∀ p : ℂ, ‖p‖ = 1 → π ≤ diskDist A p (-p)) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set (DiskSpace A hA)) := by
  classical
  set Φ : ℂ → DiskSpace A hA := fun w =>
    if h : ‖w‖ ≤ 1 then ⟨w, h⟩ else ⟨0, norm_zero.trans_le zero_le_one⟩ with hΦ
  have hval : ∀ w : ℂ, ∀ hw : ‖w‖ ≤ 1, Φ w = ⟨w, hw⟩ := fun w hw => dite_eq_left hw
  refine eight_le_muH_of_dist_eq (Φ := Φ) (filling hunit hanti) hA (fun z w hz hw => ?_)
    fun θ => ?_
  · rw [hval z hz, hval w hw, dist_def]
  · rw [hval _ (Circle.norm_coe _).le]
    exact DiskSpace.ext (Hemisphere.toCircle_coe θ).symm

end DiskSpace

/-! ### The round hemisphere -/

/-- **The round hemisphere has a disk chart**, the stereographic one, and the chart runs along the
boundary by arc length (`PuConformalEight.hemiOf_exp`). So the hypotheses of
`eight_le_muH_of_isometricFilling` can be met. -/
theorem hemi_isDiskChart : IsDiskChart IvanovHemisphere.frame PuConformalEight.hemiOf where
  continuousOn := by
    have h : (fun w => (IvanovHemisphere.frame w : ℂ →L[ℝ] ℂ)) =
        fun w => IvanovHemisphere.conf w • ContinuousLinearMap.id ℝ ℂ := by
      funext w
      exact ContinuousLinearMap.ext fun u => by simp [IvanovHemisphere.frame_apply]
    rw [h]
    exact (IvanovHemisphere.continuous_conf.smul continuous_const).continuousOn
  injOn z hz w hw h := PuConformalEight.hemiOf_injective (mem_ball_zero_iff.1 hz).le
    (mem_ball_zero_iff.1 hw).le h
  metric z hz ε hε := by
    obtain ⟨δ, hδ, h⟩ := PuConformalEight.hemiOf_conformal z hε
    refine ⟨δ, hδ, fun w₁ h₁ w₂ h₂ => ?_⟩
    rw [IvanovHemisphere.frame_apply, norm_mul, norm_real,
      Real.norm_of_nonneg (IvanovHemisphere.conf_pos z).le]
    exact h w₁ w₂ (mem_closedBall_zero_iff.1 h₁.1) (mem_closedBall_zero_iff.1 h₂.1) h₁.2 h₂.2

end IvanovDiskHausdorff
