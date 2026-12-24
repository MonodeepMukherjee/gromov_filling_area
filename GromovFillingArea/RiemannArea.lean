/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RiemannLength
public import GromovFillingArea.HausdorffNormalization

/-!
# The area of a Riemannian chart is at most the Hausdorff area

Let `φ` be the extended chart at `x₀` of a `C¹` Riemannian surface `M` (boundary allowed) and
`areaDens x₀ y = √(det Gram)` the Riemannian area density of the chart at `y`. For every
measurable set `S` in the chart target,

  `∫_S areaDens x₀ (φ⁻¹ x) dx ≤ (π/4) · μH[2] (φ⁻¹ S)`   (`lintegral_areaDens_le`).

Mathlib's `μH[2]` is `4/π` times area, so the right side is the area of `φ⁻¹ S`.

* `exists_nhds_volume_le`: by `normalized_dist_le` the normalized chart map is
  `1/√(1-ε)`-Lipschitz near `y₀`, so it increases `μH[2]` by at most `1/(1-ε)`; its linear part
  has determinant `areaDens x₀ y₀`.
* `exists_nhds_lintegral_le`: the density varies by a factor at most `1/(1-ε)` near `y₀`.
* `lintegral_areaDens_le`: countably many such neighbourhoods cover the chart; then `ε → 0`.
-/

@[expose] public section

namespace RiemannArea

open RiemannChart RiemannNormal RiemannDist RiemannLength Bundle Manifold Set
  Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-- The Euclidean plane. -/
abbrev Pl : Type := EuclideanSpace ℝ (Fin 2)

/-- `μH[2] = (4/π) · volume` on the Euclidean plane. -/
theorem hausdorff_plane (s : Set Pl) :
    μH[2] s = ENNReal.ofReal (4 / Real.pi) * volume s := by
  have himg : Complex.orthonormalBasisOneI.repr '' (Complex.orthonormalBasisOneI.repr ⁻¹' s) = s :=
    Complex.orthonormalBasisOneI.repr.surjective.image_preimage s
  have h1 : μH[2] s = μH[2] (Complex.orthonormalBasisOneI.repr ⁻¹' s) := by
    conv_lhs => rw [← himg]
    exact Complex.orthonormalBasisOneI.repr.isometry.hausdorffMeasure_image
      (Or.inl (by norm_num)) _
  have hmp : MeasurePreserving
      (Complex.orthonormalBasisOneI.repr.toHomeomorph.toMeasurableEquiv) volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr
  have h2 : volume (Complex.orthonormalBasisOneI.repr ⁻¹' s) = volume s :=
    hmp.measure_preimage_equiv s
  rw [h1, HausdorffNormalization.hausdorffMeasure_two_apply, h2]

theorem det_Cm (B : Fin 2 → Fin 2 → ℝ) :
    LinearMap.det ((Cm B : Pl →L[ℝ] Pl) : Pl →ₗ[ℝ] Pl) = B 0 0 * B 1 1 - B 0 1 * B 1 0 := by
  have h : ((Cm B : Pl →L[ℝ] Pl) : Pl →ₗ[ℝ] Pl) =
      Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Matrix.of B) := rfl
  rw [h, LinearMap.det_toLin, Matrix.det_fin_two]
  rfl

section Density

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]

/-- The Riemannian area density `√(det Gram)` of the chart at `x₀`, at the point `y`. -/
noncomputable def areaDens (x₀ y : M) : ℝ :=
  Real.sqrt (gram x₀ y 0 0 * gram x₀ y 1 1 - gram x₀ y 0 1 ^ 2)

theorem areaDens_pos (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) : 0 < areaDens x₀ y₀ :=
  Real.sqrt_pos.2 (gram_det_pos x₀ hy₀).2

/-- The normalizing linear map has determinant `areaDens`. -/
theorem det_Cm_Bmat (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    LinearMap.det ((Cm (Bmat x₀ y₀) : Pl →L[ℝ] Pl) : Pl →ₗ[ℝ] Pl) = areaDens x₀ y₀ := by
  obtain ⟨ha, hd⟩ := gram_det_pos x₀ hy₀
  rw [det_Cm]
  simp only [Bmat, cholBPR, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
  rw [← Real.sqrt_mul ha.le, mul_div_cancel₀ _ ha.ne']
  rfl

theorem continuousAt_areaDens [IsContinuousRiemannianBundle Pl
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    ContinuousAt (areaDens x₀) y₀ :=
  (((continuousAt_gram x₀ hy₀ 0 0).mul (continuousAt_gram x₀ hy₀ 1 1)).sub
    ((continuousAt_gram x₀ hy₀ 0 1).pow 2)).sqrt

end Density

section Area

variable {M : Type*} [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

/-- **Local area bound.** Near `y₀`, every set `A` satisfies
`(1-ε) √(det Gram y₀) λ(φ A) ≤ (π/4) μH[2] A`. -/
theorem exists_nhds_volume_le (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ U ∈ 𝓝 y₀, ∀ A ⊆ U,
      ENNReal.ofReal ((1 - ε) * areaDens x₀ y₀) * volume (extChartAt (𝓡∂ 2) x₀ '' A) ≤
        ENNReal.ofReal (Real.pi / 4) * μH[2] A := by
  obtain ⟨r, hr, hball⟩ := exists_radius x₀ hy₀ hε0
  refine ⟨{w | riemannianEDist (𝓡∂ 2) y₀ w < ENNReal.ofReal (r / 4)},
    eventually_riemannianEDist_lt (𝓡∂ 2) y₀ (ENNReal.ofReal_pos.2 (by positivity)),
    fun A hA => ?_⟩
  have h1ε : 0 < 1 - ε := by linarith
  have hs : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.2 h1ε
  set q : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (1 - ε)) with hq
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  set K : ℝ≥0 := (Real.toNNReal (Real.sqrt (1 - ε)))⁻¹ with hK
  have hKe : (K : ℝ≥0∞) = q⁻¹ := by
    rw [hK, ENNReal.coe_inv (Real.toNNReal_pos.2 hs).ne']
    rfl
  have hLip : LipschitzOnWith K (Psi x₀ y₀) A := by
    intro z hz y hy
    have h := normalized_dist_le x₀ hy₀ hε1 hr hball (hA hy) (hA hz)
    rw [← eDist_eq_eNorm_sub, ← IsRiemannianManifold.out (I := 𝓡∂ 2) y z, edist_comm y z] at h
    rw [hKe, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl hqt),
      mul_comm]
    exact h
  have hH := hLip.hausdorffMeasure_image_le (d := 2) (by norm_num)
  have himg : Psi x₀ y₀ '' A = Cm (Bmat x₀ y₀) '' (extChartAt (𝓡∂ 2) x₀ '' A) := by
    rw [image_image]
    rfl
  rw [hausdorff_plane, himg, Measure.addHaar_image_continuousLinearMap, det_Cm_Bmat x₀ hy₀,
    abs_of_pos (areaDens_pos x₀ hy₀), hKe, ENNReal.rpow_two] at hH
  have hqq : ENNReal.ofReal (1 - ε) = q * q := by
    rw [hq, ← ENNReal.ofReal_mul hs.le, Real.mul_self_sqrt h1ε.le]
  have hπ : ENNReal.ofReal (Real.pi / 4) * ENNReal.ofReal (4 / Real.pi) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have : Real.pi / 4 * (4 / Real.pi) = 1 := by field_simp
    rw [this, ENNReal.ofReal_one]
  have hqi : q * q * q⁻¹ ^ 2 = 1 := by
    rw [sq, mul_mul_mul_comm, ENNReal.mul_inv_cancel hq0 hqt, one_mul]
  set V := volume (extChartAt (𝓡∂ 2) x₀ '' A)
  set m := (μH[2] : Measure M) A
  set P := ENNReal.ofReal (Real.pi / 4)
  set D := ENNReal.ofReal (areaDens x₀ y₀) with hD
  calc ENNReal.ofReal ((1 - ε) * areaDens x₀ y₀) * V
      = q * q * D * V := by rw [ENNReal.ofReal_mul h1ε.le, hqq]
    _ = q * q * (P * ENNReal.ofReal (4 / Real.pi)) * D * V := by rw [hπ, mul_one]
    _ = q * q * P * (ENNReal.ofReal (4 / Real.pi) * (D * V)) := by ring
    _ ≤ q * q * P * (q⁻¹ ^ 2 * m) := by gcongr
    _ = q * q * q⁻¹ ^ 2 * (P * m) := by ring
    _ = P * m := by rw [hqi, one_mul]

/-- **Local bound with the density inside the integral.** -/
theorem exists_nhds_lintegral_le (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ U ∈ 𝓝 y₀, ∀ S : Set Pl, MeasurableSet S → S ⊆ (extChartAt (𝓡∂ 2) x₀).target →
      (extChartAt (𝓡∂ 2) x₀).symm '' S ⊆ U →
      ENNReal.ofReal ((1 - ε) ^ 2) *
          ∫⁻ x in S, ENNReal.ofReal (areaDens x₀ ((extChartAt (𝓡∂ 2) x₀).symm x)) ≤
        ENNReal.ofReal (Real.pi / 4) * μH[2] ((extChartAt (𝓡∂ 2) x₀).symm '' S) := by
  obtain ⟨U, hU, hbound⟩ := exists_nhds_volume_le x₀ hy₀ hε0 hε1
  have h1ε : 0 < 1 - ε := by linarith
  have hpos := areaDens_pos x₀ hy₀
  have hlt : areaDens x₀ y₀ < areaDens x₀ y₀ / (1 - ε) := by
    rw [lt_div_iff₀ h1ε]
    nlinarith
  have hU' : ∀ᶠ y in 𝓝 y₀, areaDens x₀ y < areaDens x₀ y₀ / (1 - ε) :=
    (continuousAt_areaDens x₀ hy₀).eventually_lt_const hlt
  refine ⟨U ∩ {y | areaDens x₀ y < areaDens x₀ y₀ / (1 - ε)}, inter_mem hU hU',
    fun S hS hST hSU => ?_⟩
  have himg : extChartAt (𝓡∂ 2) x₀ '' ((extChartAt (𝓡∂ 2) x₀).symm '' S) = S :=
    (extChartAt (𝓡∂ 2) x₀).image_symm_image_of_subset_target hST
  have hb := hbound _ (hSU.trans inter_subset_left)
  rw [himg] at hb
  have hint : ∫⁻ x in S, ENNReal.ofReal (areaDens x₀ ((extChartAt (𝓡∂ 2) x₀).symm x)) ≤
      ENNReal.ofReal (areaDens x₀ y₀ / (1 - ε)) * volume S := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal ?_
    exact (hSU (mem_image_of_mem _ hx)).2.le
  refine le_trans ?_ hb
  calc _ ≤ ENNReal.ofReal ((1 - ε) ^ 2) *
        (ENNReal.ofReal (areaDens x₀ y₀ / (1 - ε)) * volume S) := by gcongr
    _ = ENNReal.ofReal ((1 - ε) * areaDens x₀ y₀) * volume S := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp

omit [IsManifold (𝓡∂ 2) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] in
/-- The inverse chart maps measurable subsets of the target to measurable sets. -/
theorem measurableSet_symm_image (x₀ : M) {S : Set Pl} (hS : MeasurableSet S)
    (hST : S ⊆ (extChartAt (𝓡∂ 2) x₀).target) :
    MeasurableSet ((extChartAt (𝓡∂ 2) x₀).symm '' S) := by
  rw [(extChartAt (𝓡∂ 2) x₀).symm_image_eq_source_inter_preimage hST, ← Subtype.image_preimage_coe]
  exact (isOpen_extChartAt_source x₀).measurableSet.subtype_image
    ((continuousOn_extChartAt x₀).domRestrict.measurable hS)

/-- **Chart area inequality.** The Riemannian area of a measurable piece of a chart, computed
with the density `√(det Gram)`, is at most its Hausdorff area `(π/4) μH[2]`. -/
theorem lintegral_areaDens_le (x₀ : M) {S : Set Pl} (hS : MeasurableSet S)
    (hST : S ⊆ (extChartAt (𝓡∂ 2) x₀).target) :
    ∫⁻ x in S, ENNReal.ofReal (areaDens x₀ ((extChartAt (𝓡∂ 2) x₀).symm x)) ≤
      ENNReal.ofReal (Real.pi / 4) * μH[2] ((extChartAt (𝓡∂ 2) x₀).symm '' S) := by
  set ψ := (extChartAt (𝓡∂ 2) x₀).symm with hψ
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  -- the bound with a loss `(1-ε)²`
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 → ENNReal.ofReal ((1 - ε) ^ 2) *
      ∫⁻ x in S, ENNReal.ofReal (areaDens x₀ (ψ x)) ≤
        ENNReal.ofReal (Real.pi / 4) * μH[2] (ψ '' S) := by
    intro ε hε0 hε1
    have hloc : ∀ x ∈ S, ∃ O : Set Pl, IsOpen O ∧ x ∈ O ∧ ∀ T ⊆ S ∩ O, MeasurableSet T →
        ENNReal.ofReal ((1 - ε) ^ 2) * ∫⁻ x in T, ENNReal.ofReal (areaDens x₀ (ψ x)) ≤
          ENNReal.ofReal (Real.pi / 4) * μH[2] (ψ '' T) := by
      intro x hx
      have hsrc : ψ x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
        rw [← extChartAt_source (𝓡∂ 2)]
        exact (extChartAt (𝓡∂ 2) x₀).map_target (hST hx)
      obtain ⟨U, hU, hb⟩ := exists_nhds_lintegral_le x₀ hsrc hε0 hε1
      have hc : ψ ⁻¹' U ∈ 𝓝[(extChartAt (𝓡∂ 2) x₀).target] x :=
        (continuousOn_extChartAt_symm x₀ x (hST hx)) hU
      obtain ⟨O, hO, hxO, hOU⟩ := mem_nhdsWithin.1 hc
      refine ⟨O, hO, hxO, fun T hT hTm => hb T hTm ((hT.trans inter_subset_left).trans hST) ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hOU ⟨(hT hz).2, hST (hT hz).1⟩
    choose! O hOo hxO hOb using hloc
    obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (fun x hx => mem_nhdsWithin_of_mem_nhds ((hOo x hx).mem_nhds (hxO x hx)) :
        ∀ x ∈ S, O x ∈ 𝓝[S] x)
    have htne : t.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      subst h
      obtain ⟨x, hx⟩ := hne
      simpa using hcov hx
    obtain ⟨f, hf⟩ := htc.exists_eq_range htne
    have hfS : ∀ n, f n ∈ S := fun n => htS (hf ▸ mem_range_self n)
    set T : ℕ → Set Pl := fun n => S ∩ disjointed (fun n => O (f n)) n with hT
    have hTm : ∀ n, MeasurableSet (T n) := fun n =>
      hS.inter (MeasurableSet.disjointed (fun n => (hOo _ (hfS n)).measurableSet) n)
    have hTd : Pairwise (Function.onFun Disjoint T) := fun i j hij =>
      (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
    have hTU : ⋃ n, T n = S := by
      rw [hT, ← inter_iUnion, iUnion_disjointed]
      refine inter_eq_left.2 fun x hx => ?_
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
      rw [hf] at hy
      obtain ⟨n, rfl⟩ := hy
      exact mem_iUnion.2 ⟨n, hxy⟩
    have hTS : ∀ n, T n ⊆ (extChartAt (𝓡∂ 2) x₀).target := fun n =>
      inter_subset_left.trans hST
    have hinj : InjOn ψ (extChartAt (𝓡∂ 2) x₀).target := (extChartAt (𝓡∂ 2) x₀).symm.injOn
    have himd : Pairwise (Function.onFun Disjoint fun n => ψ '' T n) := fun i j hij =>
      disjoint_image_image fun x hx y hy h =>
      (hTd hij).ne_of_mem hx hy (hinj (hTS i hx) (hTS j hy) h)
    have hL : ∫⁻ x in S, ENNReal.ofReal (areaDens x₀ (ψ x)) =
        ∑' n, ∫⁻ x in T n, ENNReal.ofReal (areaDens x₀ (ψ x)) := by
      conv_lhs => rw [← hTU]
      exact lintegral_iUnion hTm hTd _
    have hR : μH[2] (ψ '' S) = ∑' n, μH[2] (ψ '' T n) := by
      conv_lhs => rw [← hTU, image_iUnion]
      exact measure_iUnion himd fun n => measurableSet_symm_image x₀ (hTm n) (hTS n)
    rw [hL, hR, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun n => hOb (f n) (hfS n) (T n)
      (inter_subset_inter_right _ (disjointed_subset _ n)) (hTm n)
  -- let `ε → 0`
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 - ε) ^ 2) *
      ∫⁻ x in S, ENNReal.ofReal (areaDens x₀ (ψ x))) (𝓝[>] 0)
      (𝓝 (1 * ∫⁻ x in S, ENNReal.ofReal (areaDens x₀ (ψ x)))) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
    have hc : Continuous fun ε : ℝ => ENNReal.ofReal ((1 - ε) ^ 2) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have := hc.tendsto 0
    simp only [sub_zero, one_pow, ENNReal.ofReal_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [one_mul] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  exact key ε hε.1 hε.2

end Area

end RiemannArea
