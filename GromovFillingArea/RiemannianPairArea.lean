/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.GlobalStokes
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Two `1`-Lipschitz functions on a Riemannian surface do not increase area

`volume_pair_image_le`: let `M` be a compact `C¹` surface with a continuous Riemannian metric whose
boundary is an isometric circle. If `f` and `g` are `1`-Lipschitz, then `(f, g)` maps every
measurable set `A` to a plane set of area at most `(π/4) μH[2](A)`, the Riemannian area of `A`.
No orientation is needed.
-/

@[expose] public section

namespace Stability

open RiemannChart RiemannNormal RiemannDist RiemannLength RiemannArea RiemannGrad
  RiemannSharp ChartChange ChartStokes TorusCalib Bundle Manifold Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-- Hadamard's inequality for a positive definite quadratic form in the plane. -/
theorem abs_det_le_of_grad_le {E F G p q r s : ℝ} (hE : 0 < E) (hD : 0 < E * G - F ^ 2)
    (h₁ : ∀ x y : ℝ, (p * x + q * y) ^ 2 ≤ E * x ^ 2 + 2 * F * x * y + G * y ^ 2)
    (h₂ : ∀ x y : ℝ, (r * x + s * y) ^ 2 ≤ E * x ^ 2 + 2 * F * x * y + G * y ^ 2) :
    |p * s - q * r| ≤ Real.sqrt (E * G - F ^ 2) := by
  -- in the dual form `N(p, q) = G p² - 2 F p q + E q² ≤ D`
  have dual : ∀ a b : ℝ, (∀ x y : ℝ, (a * x + b * y) ^ 2 ≤ E * x ^ 2 + 2 * F * x * y + G * y ^ 2) →
      G * a ^ 2 - 2 * F * a * b + E * b ^ 2 ≤ E * G - F ^ 2 := fun a b h => by
    have h0 := h (G * a - F * b) (E * b - F * a)
    have e1 : a * (G * a - F * b) + b * (E * b - F * a) =
        G * a ^ 2 - 2 * F * a * b + E * b ^ 2 := by ring
    have e2 : E * (G * a - F * b) ^ 2 + 2 * F * (G * a - F * b) * (E * b - F * a) +
        G * (E * b - F * a) ^ 2 =
        (E * G - F ^ 2) * (G * a ^ 2 - 2 * F * a * b + E * b ^ 2) := by ring
    rw [e1, e2] at h0
    by_contra hlt
    push Not at hlt
    nlinarith
  have d1 := dual p q h₁
  have d2 := dual r s h₂
  refine Real.abs_le_sqrt ?_
  set D := E * G - F ^ 2 with hDd
  set N₁ := G * p ^ 2 - 2 * F * p * q + E * q ^ 2 with hN1
  set N₂ := G * r ^ 2 - 2 * F * r * s + E * s ^ 2 with hN2
  have id : N₁ * N₂ = (G * p * r - F * (p * s + q * r) + E * q * s) ^ 2 +
      D * (p * s - q * r) ^ 2 := by rw [hN1, hN2, hDd]; ring
  have n1 : 0 ≤ E * N₁ := by
    have : E * N₁ = (E * q - F * p) ^ 2 + D * p ^ 2 := by rw [hN1, hDd]; ring
    rw [this]; positivity
  have n1' : 0 ≤ N₁ := nonneg_of_mul_nonneg_right n1 hE
  have : D * (p * s - q * r) ^ 2 ≤ D * D := by
    calc _ ≤ N₁ * N₂ := by
          rw [id]
          exact le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ D * D := mul_le_mul d1 d2 (by
          have : 0 ≤ E * N₂ := by
            have : E * N₂ = (E * s - F * r) ^ 2 + D * r ^ 2 := by rw [hN2, hDd]; ring
            rw [this]; positivity
          exact nonneg_of_mul_nonneg_right this hE) hD.le
  exact le_of_mul_le_mul_left this hD

/-- `(x, y) ↦ (x 0, x 1)` from the Euclidean plane preserves area. -/
theorem volume_image_coords {X : Type*} (f g : X → ℝ) (A : Set X) :
    volume ((fun x => (f x, g x)) '' A) = volume ((fun x => (!₂[f x, g x] : Pl)) '' A) := by
  have hmp : MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
      MeasurableEquiv.finTwoArrow) (volume : Measure Pl) (volume : Measure (ℝ × ℝ)) :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  rw [← hmp.measure_preimage_equiv]
  congr 1
  ext v
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

section Metric

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- In a chart, a Lipschitz map to the plane sends null sets to null sets. -/
theorem volume_image_null (z : M) {G : M → Pl} {K : ℝ≥0} (hG : LipschitzWith K G) {N : Set Pl}
    (hN : N ⊆ dom z) (h0 : volume N = 0) :
    volume ((fun x => G ((extChartAt (𝓡∂ 2) z).symm x)) '' N) = 0 := by
  set H : Pl → Pl := fun x => G ((extChartAt (𝓡∂ 2) z).symm x) with hH
  have key : OuterMeasure.comap H (volume : Measure Pl).toOuterMeasure N = 0 := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    obtain ⟨ρ, hρ, C, -, hC⟩ := exists_lipschitzOnWith_symm z (interior_subset (hN hx))
    refine ⟨N ∩ Metric.ball x ρ, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hρ), ?_⟩
    have hL : LipschitzOnWith (K * C) H (N ∩ Metric.ball x ρ) :=
      hG.comp_lipschitzOnWith (hC.mono fun y hy =>
        ⟨hy.2, extChartAt_target_subset_range z (interior_subset (hN hy.1))⟩)
    have h1 := hL.hausdorffMeasure_image_le (d := 2) (by norm_num)
    rw [hausdorff_plane, hausdorff_plane, measure_mono_null inter_subset_left h0, mul_zero,
      mul_zero] at h1
    have h2 := (mul_eq_zero.1 (le_antisymm h1 zero_le)).resolve_left
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
    simpa [OuterMeasure.comap_apply] using h2
  simpa [OuterMeasure.comap_apply] using key

omit [MeasurableSpace M] [BorelSpace M] in
/-- At a point where both functions are differentiable, their Jacobian is at most the density. -/
theorem abs_det_fderiv_le (z : M) {f g : M → ℝ} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g)
    {x : Pl} (hx : x ∈ dom z)
    (hdf : DifferentiableAt ℝ (fun y => f ((extChartAt (𝓡∂ 2) z).symm y)) x)
    (hdg : DifferentiableAt ℝ (fun y => g ((extChartAt (𝓡∂ 2) z).symm y)) x) {L : Pl →L[ℝ] Pl}
    (hL0 : ∀ w, L w 0 = fderiv ℝ (fun y => f ((extChartAt (𝓡∂ 2) z).symm y)) x w)
    (hL1 : ∀ w, L w 1 = fderiv ℝ (fun y => g ((extChartAt (𝓡∂ 2) z).symm y)) x w) :
    |L.det| ≤ areaDens z ((extChartAt (𝓡∂ 2) z).symm x) := by
  set ψ := (extChartAt (𝓡∂ 2) z).symm
  have hxn : (extChartAt (𝓡∂ 2) z).target ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 hx
  have hsrc : ψ x ∈ (chartAt (EuclideanHalfSpace 2) z).source := by
    rw [← extChartAt_source (𝓡∂ 2)]
    exact (extChartAt (𝓡∂ 2) z).map_target (interior_subset hx)
  obtain ⟨hE, hD⟩ := gram_det_pos z hsrc
  have hdet : L.det = L (!₂[1, 0]) 0 * L (!₂[0, 1]) 1 - L (!₂[0, 1]) 0 * L (!₂[1, 0]) 1 := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    have e0 : (EuclideanSpace.single 0 1 : Pl) = !₂[1, 0] := by
      ext i; fin_cases i <;> simp
    have e1 : (EuclideanSpace.single 1 1 : Pl) = !₂[0, 1] := by
      ext i; fin_cases i <;> simp
    simp [LinearMap.toMatrix_apply, e0, e1]
  have lin : ∀ (i : Fin 2) (a b : ℝ),
      L (!₂[a, b]) i = L (!₂[1, 0]) i * a + L (!₂[0, 1]) i * b := by
    intro i a b
    have : (!₂[a, b] : Pl) = a • !₂[1, 0] + b • !₂[0, 1] := by
      ext j; fin_cases j <;> simp
    rw [this, map_add, map_smul, map_smul]
    simp
    ring
  have quad : ∀ a b : ℝ, quadForm (gram z (ψ x)) (fun i => (!₂[a, b] : Pl) i) =
      gram z (ψ x) 0 0 * a ^ 2 + 2 * gram z (ψ x) 0 1 * a * b + gram z (ψ x) 1 1 * b ^ 2 := by
    intro a b
    simp only [quadForm, Fin.sum_univ_two, gram_symm z (ψ x) 1 0]
    simp
    ring
  have bd : ∀ {h : M → ℝ} (i : Fin 2), LipschitzWith 1 h →
      DifferentiableAt ℝ (fun y => h (ψ y)) x →
      (∀ w, L w i = fderiv ℝ (fun y => h (ψ y)) x w) → ∀ a b : ℝ,
      (L (!₂[1, 0]) i * a + L (!₂[0, 1]) i * b) ^ 2 ≤
        gram z (ψ x) 0 0 * a ^ 2 + 2 * gram z (ψ x) 0 1 * a * b + gram z (ψ x) 1 1 * b ^ 2 := by
    intro h i hh hd hLi a b
    have h1 := abs_fderiv_comp_symm_le z hxn hh hd (!₂[a, b])
    rw [← hLi, lin, NNReal.coe_one, one_mul, quad] at h1
    have h2 : 0 ≤ gram z (ψ x) 0 0 * a ^ 2 + 2 * gram z (ψ x) 0 1 * a * b +
        gram z (ψ x) 1 1 * b ^ 2 := by
      have : gram z (ψ x) 0 0 * (gram z (ψ x) 0 0 * a ^ 2 + 2 * gram z (ψ x) 0 1 * a * b +
          gram z (ψ x) 1 1 * b ^ 2) = (gram z (ψ x) 0 0 * a + gram z (ψ x) 0 1 * b) ^ 2 +
          (gram z (ψ x) 0 0 * gram z (ψ x) 1 1 - gram z (ψ x) 0 1 ^ 2) * b ^ 2 := by ring
      refine nonneg_of_mul_nonneg_right (a := gram z (ψ x) 0 0) ?_ hE
      rw [this]
      positivity
    have h3 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    rwa [Real.sq_sqrt h2] at h3
  rw [hdet]
  exact abs_det_le_of_grad_le hE hD (bd 0 hf hdf hL0) (bd 1 hg hdg hL1)

/-- The area bound inside one chart. -/
theorem volume_image_chart_le (z : M) {f g : M → ℝ} (hf : LipschitzWith 1 f)
    (hg : LipschitzWith 1 g) {G : M → Pl} {K : ℝ≥0} (hG : LipschitzWith K G)
    (hGe : ∀ y, G y = !₂[f y, g y]) {S : Set Pl} (hS : MeasurableSet S) (hSd : S ⊆ dom z) :
    volume (G '' ((extChartAt (𝓡∂ 2) z).symm '' S)) ≤
      ENNReal.ofReal (Real.pi / 4) * μH[2] ((extChartAt (𝓡∂ 2) z).symm '' S) := by
  set ψ := (extChartAt (𝓡∂ 2) z).symm with hψ
  set T : Set Pl := {x | DifferentiableAt ℝ (fun y => f (ψ y)) x} ∩
    {x | DifferentiableAt ℝ (fun y => g (ψ y)) x} with hT
  have hTm : MeasurableSet T :=
    (measurableSet_of_differentiableAt ℝ _).inter (measurableSet_of_differentiableAt ℝ _)
  have hnull : volume (S \ T) = 0 := by
    have h1 := ae_iff.1 ((ae_differentiableAt_comp_symm z hf).and
      (ae_differentiableAt_comp_symm z hg))
    refine measure_mono_null (fun x hx => ?_) h1
    simp only [mem_ofPred_eq]
    exact fun h => hx.2 ⟨h.1 (hSd hx.1), h.2 (hSd hx.1)⟩
  have h0 := volume_image_null z hG (sdiff_subset.trans hSd) hnull
  rw [image_image]
  have hsplit : (fun x => G (ψ x)) '' S ⊆
      (fun x => G (ψ x)) '' (S ∩ T) ∪ (fun x => G (ψ x)) '' (S \ T) := by
    rw [← image_union, inter_union_sdiff]
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans ?_)
  rw [h0, add_zero]
  have hd : ∀ x ∈ S ∩ T, HasFDerivWithinAt (fun x => G (ψ x))
      (fderiv ℝ (fun x => G (ψ x)) x) (S ∩ T) x ∧
      |(fderiv ℝ (fun x => G (ψ x)) x).det| ≤ areaDens z (ψ x) := by
    intro x hx
    have hdiff : DifferentiableAt ℝ (fun x => G (ψ x)) x := by
      rw [differentiableAt_euclidean]
      intro i
      fin_cases i
      · simpa [hGe] using hx.2.1
      · simpa [hGe] using hx.2.2
    refine ⟨hdiff.hasFDerivAt.hasFDerivWithinAt, abs_det_fderiv_le z hf hg (hSd hx.1) hx.2.1 hx.2.2
      (fun w => ?_) fun w => ?_⟩
    · have h1 := ((EuclideanSpace.proj (0 : Fin 2) : Pl →L[ℝ] ℝ).hasFDerivAt.comp x
        hdiff.hasFDerivAt).fderiv
      have he : (⇑(EuclideanSpace.proj (0 : Fin 2) : Pl →L[ℝ] ℝ) ∘ fun x => G (ψ x)) =
          fun y => f (ψ y) := by
        funext y
        simp [hGe]
      rw [he] at h1
      rw [h1]
      rfl
    · have h1 := ((EuclideanSpace.proj (1 : Fin 2) : Pl →L[ℝ] ℝ).hasFDerivAt.comp x
        hdiff.hasFDerivAt).fderiv
      have he : (⇑(EuclideanSpace.proj (1 : Fin 2) : Pl →L[ℝ] ℝ) ∘ fun x => G (ψ x)) =
          fun y => g (ψ y) := by
        funext y
        simp [hGe]
      rw [he] at h1
      rw [h1]
      rfl
  calc _ ≤ ∫⁻ x in S ∩ T, ENNReal.ofReal |(fderiv ℝ (fun x => G (ψ x)) x).det| :=
        addHaar_image_le_lintegral_abs_det_fderiv volume (hS.inter hTm) fun x hx => (hd x hx).1
    _ ≤ ∫⁻ x in S ∩ T, ENNReal.ofReal (areaDens z (ψ x)) :=
        setLIntegral_mono' (hS.inter hTm) fun x hx => ENNReal.ofReal_le_ofReal (hd x hx).2
    _ ≤ ∫⁻ x in S, ENNReal.ofReal (areaDens z (ψ x)) :=
        lintegral_mono_set inter_subset_left
    _ ≤ _ := lintegral_areaDens_le z hS (hSd.trans interior_subset)

/-- **Two `1`-Lipschitz functions do not increase Riemannian area.** -/
theorem volume_pair_image_le [CompactSpace M] {ι : Circle2Pi → M} (hι : Isometry ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) {f g : M → ℝ} (hf : LipschitzWith 1 f)
    (hg : LipschitzWith 1 g) {A : Set M} (hA : MeasurableSet A) :
    volume ((fun x => (f x, g x)) '' A) ≤ ENNReal.ofReal (Real.pi / 4) * μH[2] A := by
  rw [volume_image_coords]
  obtain ⟨G, hGe⟩ : ∃ G : M → Pl, ∀ y, G y = !₂[f y, g y] := ⟨_, fun _ => rfl⟩
  have hG : LipschitzWith 2 G := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hf.dist_le_mul x y
    have h2 := hg.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at h1 h2
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [hGe]
    have h1' := mul_self_le_mul_self dist_nonneg h1
    have h2' := mul_self_le_mul_self dist_nonneg h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_ofNat]
    nlinarith [sq_nonneg (dist x y)]
  simp_rw [← hGe]
  -- the rim has area zero
  have hrim : volume (G '' range ι) = 0 := by
    have hL : LipschitzWith (2 * 1 * 1) fun t : ℝ => G (ι (t : Circle2Pi)) := by
      refine (hG.comp hι.lipschitzWith).comp (LipschitzWith.of_dist_le_mul fun s t => ?_)
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub]
      exact QuotientAddGroup.norm_mk_le_norm
    have hdim : dimH (range fun t : ℝ => G (ι (t : Circle2Pi))) < (2 : ℝ≥0) := by
      refine (hL.dimH_range_le).trans_lt ?_
      rw [Real.dimH_univ]
      norm_num
    have h1 := hausdorffMeasure_of_dimH_lt hdim
    have he : G '' range ι = range fun t : ℝ => G (ι (t : Circle2Pi)) := by
      ext v
      constructor
      · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
        exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨_, ⟨_, rfl⟩, rfl⟩
    rw [he]
    have h2 : μH[2] (range fun t : ℝ => G (ι (t : Circle2Pi))) = 0 := by simpa using h1
    rw [hausdorff_plane] at h2
    exact (mul_eq_zero.1 h2).resolve_left (ENNReal.ofReal_pos.2 (by positivity)).ne'
  -- finitely many charts
  have hfin : ∀ (t : Finset M) (B : Set M), MeasurableSet B →
      (B ⊆ ⋃ z ∈ t, (extChartAt (𝓡∂ 2) z).symm '' dom z) →
      volume (G '' B) ≤ ENNReal.ofReal (Real.pi / 4) * μH[2] B := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro B _ hB
      have : B = ∅ := by simpa using hB
      simp [this]
    | insert z t _ ih =>
      intro B hB hBt
      set P := (extChartAt (𝓡∂ 2) z).symm '' dom z with hP
      have hPm : MeasurableSet P :=
        measurableSet_symm_image z isOpen_interior.measurableSet interior_subset
      have h1 : volume (G '' (B ∩ P)) ≤ ENNReal.ofReal (Real.pi / 4) * μH[2] (B ∩ P) := by
        set S := dom z ∩ (extChartAt (𝓡∂ 2) z).symm ⁻¹' B with hS
        have hSm : MeasurableSet S := by
          have hc : ContinuousOn (extChartAt (𝓡∂ 2) z).symm (dom z) :=
            (continuousOn_extChartAt_symm z).mono interior_subset
          have h1 := isOpen_interior.measurableSet.subtype_image (hc.domRestrict.measurable hB)
          convert h1 using 1
          ext x
          constructor
          · exact fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩
          · rintro ⟨y, hy, rfl⟩
            exact ⟨y.2, hy⟩
        have he : B ∩ P = (extChartAt (𝓡∂ 2) z).symm '' S := by
          rw [hS, image_inter_preimage, inter_comm]
        rw [he]
        exact volume_image_chart_le z hf hg hG hGe hSm inter_subset_left
      have h2 := ih (B \ P) (hB.diff hPm) fun y hy => by
        have := hBt hy.1
        rw [Finset.set_biUnion_insert] at this
        exact this.resolve_left hy.2
      calc volume (G '' B) ≤ volume (G '' (B ∩ P)) + volume (G '' (B \ P)) := by
            rw [← inter_union_sdiff B P, image_union, inter_union_sdiff]
            exact measure_union_le _ _
        _ ≤ _ := add_le_add h1 h2
        _ = _ := by rw [← mul_add, measure_inter_add_sdiff _ hPm]
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun z : M => (extChartAt (𝓡∂ 2) z).source) fun z _ => extChartAt_source_mem_nhds z
  have hRm : MeasurableSet (range ι) := (isCompact_range hι.continuous).isClosed.measurableSet
  have hcov : A \ range ι ⊆ ⋃ z ∈ t, (extChartAt (𝓡∂ 2) z).symm '' dom z := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    refine mem_iUnion₂.2 ⟨z, hz, extChartAt (𝓡∂ 2) z y, ?_, (extChartAt (𝓡∂ 2) z).left_inv hyz⟩
    have htar := (extChartAt (𝓡∂ 2) z).map_source hyz
    rw [mem_dom_iff]
    refine ⟨htar, lt_of_le_of_ne ?_ fun h => hy.2 ?_⟩
    · have := extChartAt_target_subset_range z htar
      rwa [range_modelWithCornersEuclideanHalfSpace] at this
    · rw [← hbd]
      exact (mem_boundary_iff z hyz).2 h.symm
  calc volume (G '' A) ≤ volume (G '' (A \ range ι)) + volume (G '' range ι) := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        rw [← image_union, sdiff_union_self]
        exact image_mono subset_union_left
    _ = volume (G '' (A \ range ι)) := by rw [hrim, add_zero]
    _ ≤ _ := hfin t _ (hA.diff hRm) hcov
    _ ≤ _ := by gcongr; exact sdiff_subset

end Metric

end Stability

end
