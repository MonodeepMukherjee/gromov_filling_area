/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RiemannArea
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# An area inequality for sets without tangent planes

Let `p` map a metric space to the plane. On a smooth surface `s`, the area formula bounds a
weighted integral `∫_{p s} ω` by a multiple of the area of `s`, if at every point the Jacobian of
`p` times the weight is small enough. Here `s` is an arbitrary set, so it need not have tangent
planes, and the condition on the Jacobian is replaced by a condition on Lipschitz constants.

* `lintegral_image_le`: suppose that near every point of `s`, and for every `C > 1`, there is a
  linear map `T` of the plane such that `T ∘ p` is `C`-Lipschitz and `ω ≤ c C |det T|`. Then
  `∫_{p s} ω ≤ c Area s`. In Mathlib's normalization, `Area = (π / 4) μH[2]`.
* `lintegral_hemiDensity`: the integral of `(1 - ‖y‖²)^(-1/2)` over the unit disk is `2π`, the area
  of the hemisphere.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace AreaInequality

open RiemannArea (Pl hausdorff_plane)

/-! ### The area inequality -/

section Inequality

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Lebesgue measure in the plane in terms of the Hausdorff measure. -/
theorem volume_eq (s : Set Pl) : volume s = ENNReal.ofReal (Real.pi / 4) * μH[2] s := by
  have h : Real.pi / 4 * (4 / Real.pi) = 1 := by field_simp
  rw [hausdorff_plane, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), h, ENNReal.ofReal_one,
    one_mul]

/-- The area inequality on a set where one linear map `T` works. -/
theorem lintegral_image_le_of_lipschitzOnWith {p : X → Pl} {ω : Pl → ℝ≥0∞} {c : ℝ≥0∞} {C : ℝ≥0}
    {T : Pl →L[ℝ] Pl} {E : Set X} (hT : LipschitzOnWith C (T ∘ p) E)
    (hω : ∀ x ∈ E, ω (p x) ≤ c * ENNReal.ofReal |T.det|) :
    ∫⁻ y in p '' E, ω y ≤ C ^ 2 * (c * ENNReal.ofReal (Real.pi / 4)) * μH[2] E := by
  have h1 : ∫⁻ y in p '' E, ω y ≤ c * ENNReal.ofReal |T.det| * volume (p '' E) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono measurable_const (forall_mem_image.2 hω)
  have h2 : ENNReal.ofReal |T.det| * volume (p '' E) = volume ((T ∘ p) '' E) := by
    rw [image_comp, Measure.addHaar_image_continuousLinearMap]
  have h3 := hT.hausdorffMeasure_image_le (d := 2) zero_le_two
  rw [ENNReal.rpow_ofNat] at h3
  calc ∫⁻ y in p '' E, ω y ≤ c * volume ((T ∘ p) '' E) := by rwa [← h2, ← mul_assoc]
    _ ≤ c * (ENNReal.ofReal (Real.pi / 4) * (C ^ 2 * μH[2] E)) := by rw [volume_eq]; gcongr
    _ = _ := by ring

/-- **Area inequality.** Let `p` map a metric space `X` to the plane, and let `s` be any subset of
`X`. Suppose that for every point `x` of `s` and every `C > 1` there is a linear map `T` of the
plane such that near `x` the map `T ∘ p` is `C`-Lipschitz and `ω (p z) ≤ c C |det T|`. Then
`∫_{p s} ω ≤ c (π / 4) μH[2] s`. -/
theorem lintegral_image_le [SecondCountableTopology X] {p : X → Pl} {ω : Pl → ℝ≥0∞} {c : ℝ≥0∞}
    {s : Set X}
    (h : ∀ x ∈ s, ∀ C : ℝ≥0, 1 < C → ∃ U ∈ 𝓝 x, ∃ T : Pl →L[ℝ] Pl, LipschitzOnWith C (T ∘ p) U ∧
      ∀ z ∈ U, ω (p z) ≤ c * C * ENNReal.ofReal |T.det|) :
    ∫⁻ y in p '' s, ω y ≤ c * ENNReal.ofReal (Real.pi / 4) * μH[2] s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  -- the inequality with a loss `C³`, from a countable cover of `s` by sets where one `T` works
  have key : ∀ C : ℝ≥0, 1 < C →
      ∫⁻ y in p '' s, ω y ≤ C ^ 3 * (c * ENNReal.ofReal (Real.pi / 4) * μH[2] s) := by
    intro C hC
    choose! U hU T hT hω using fun x hx => h x hx C hC
    obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (fun x hx => mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hU x hx)) :
        ∀ x ∈ s, interior (U x) ∈ 𝓝[s] x)
    have htne : t.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      obtain ⟨x, hx⟩ := hne
      simpa using hcov hx
    obtain ⟨f, rfl⟩ := htc.exists_eq_range htne
    have hfs : ∀ n, f n ∈ s := fun n => hts (mem_range_self n)
    set D : ℕ → Set X := disjointed fun n => interior (U (f n)) with hD
    have hDm : ∀ n, MeasurableSet (D n) :=
      MeasurableSet.disjointed fun n => isOpen_interior.measurableSet
    have hsD : s = ⋃ n, D n ∩ s := by
      rw [← iUnion_inter, iUnion_disjointed, inter_comm, eq_comm, inter_eq_left]
      simpa only [biUnion_range] using hcov
    have hloc : ∀ n, ∫⁻ y in p '' (D n ∩ s), ω y ≤
        C ^ 2 * (c * C * ENNReal.ofReal (Real.pi / 4)) * μH[2] (D n ∩ s) := fun n => by
      have hsub : D n ∩ s ⊆ U (f n) :=
        inter_subset_left.trans ((disjointed_subset _ n).trans interior_subset)
      exact lintegral_image_le_of_lipschitzOnWith ((hT _ (hfs n)).mono hsub)
        fun x hx => hω _ (hfs n) x (hsub hx)
    have hsum : ∑' n, μH[2] (D n ∩ s) = μH[2] s := by
      have h1 : (μH[2].restrict s) (⋃ n, D n) = ∑' n, (μH[2].restrict s) (D n) :=
        measure_iUnion (disjoint_disjointed _) hDm
      rw [Measure.restrict_apply (MeasurableSet.iUnion hDm), iUnion_inter, ← hsD] at h1
      rw [h1]
      exact tsum_congr fun n => (Measure.restrict_apply (hDm n)).symm
    calc ∫⁻ y in p '' s, ω y = ∫⁻ y in ⋃ n, p '' (D n ∩ s), ω y := by
          rw [← image_iUnion, ← hsD]
      _ ≤ ∑' n, ∫⁻ y in p '' (D n ∩ s), ω y := lintegral_iUnion_le _ _
      _ ≤ ∑' n, C ^ 2 * (c * C * ENNReal.ofReal (Real.pi / 4)) * μH[2] (D n ∩ s) :=
          tsum_le_tsum hloc
      _ = _ := by rw [ENNReal.tsum_mul_left, hsum]; ring
  -- let `C → 1`
  set B := c * ENNReal.ofReal (Real.pi / 4) * μH[2] s
  have hlim : Tendsto (fun C : ℝ≥0 => (C : ℝ≥0∞) ^ 3 * B) (𝓝[>] 1) (𝓝 (1 * B)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
    have h1 : Continuous fun C : ℝ≥0 => ((C ^ 3 : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp (continuous_pow 3)
    simpa using (h1.tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_mul] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

end Inequality

/-! ### The hemisphere over the disk -/

/-- The area density `(1 - ‖y‖²)^(-1/2)` of the unit hemisphere over the unit disk. -/
def hemiDensity (y : Pl) : ℝ := (√(1 - ‖y‖ ^ 2))⁻¹

theorem hasDerivAt_neg_sqrt {r : ℝ} (hr : r ^ 2 < 1) :
    HasDerivAt (fun r => -√(1 - r ^ 2)) (r * (√(1 - r ^ 2))⁻¹) r := by
  have h0 : 1 - r ^ 2 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_sub 1
  refine (h1.sqrt h0).neg.congr_deriv ?_
  have h2 : √(1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  field_simp

theorem integrableOn_radial : IntegrableOn (fun r : ℝ => r * (√(1 - r ^ 2))⁻¹) (Ioc 0 1) :=
  intervalIntegral.integrableOn_deriv_of_nonneg (g := fun r => -√(1 - r ^ 2))
    (by fun_prop) (fun r hr => hasDerivAt_neg_sqrt (by nlinarith [hr.1, hr.2]))
    fun r hr => mul_nonneg hr.1.le (inv_nonneg.2 (Real.sqrt_nonneg _))

/-- `∫₀¹ r (1 - r²)^(-1/2) dr = 1`. -/
theorem integral_radial : ∫ r in (0 : ℝ)..1, r * (√(1 - r ^ 2))⁻¹ = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r => -√(1 - r ^ 2))
    zero_le_one (by fun_prop) (fun r hr => hasDerivAt_neg_sqrt (by nlinarith [hr.1, hr.2]))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 integrableOn_radial)]
  simp

/-- **The hemisphere has area `2π`**, as an integral over the disk. -/
theorem lintegral_hemiDensity :
    ∫⁻ y in ball (0 : Pl) 1, ENNReal.ofReal (hemiDensity y) = ENNReal.ofReal (2 * Real.pi) := by
  set g : ℝ → ℝ := fun r => (√(1 - r ^ 2))⁻¹ with hg
  have hdim : Module.finrank ℝ Pl - 1 = 1 := by simp
  have hint : IntegrableOn hemiDensity (ball (0 : Pl) 1) := by
    refine (integrableOn_fun_norm_addHaar volume (f := g)).2 ?_
    simp only [hdim, pow_one, smul_eq_mul]
    exact integrableOn_radial.mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun y => inv_nonneg.2 (Real.sqrt_nonneg _))]
  -- polar coordinates
  have hl : ∫ y in ball (0 : Pl) 1, hemiDensity y = ∫ y : Pl, (Iio (1 : ℝ)).indicator g ‖y‖ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [indicator, hemiDensity, hg]
  have hr : ∫ r in Ioi (0 : ℝ),
      r ^ (Module.finrank ℝ Pl - 1) • (Iio (1 : ℝ)).indicator g r = 1 := by
    have h1 : ∀ r : ℝ, r ^ (Module.finrank ℝ Pl - 1) • (Iio (1 : ℝ)).indicator g r =
        (Iio (1 : ℝ)).indicator (fun r => r * (√(1 - r ^ 2))⁻¹) r := fun r => by
      by_cases hr : r < 1 <;> simp [indicator, hr, hg]
    simp_rw [h1]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_radial]
  have hb : volume.real (ball (0 : Pl) 1) = Real.pi := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le]
  rw [hl, integral_fun_norm_addHaar volume, hr, hb]
  simp

end AreaInequality

end

end
