/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.RiemannDist
public import GromovFillingArea.RiemannPath
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Lengths of paths in a normalized chart

The normalized chart map `Ψ x₀ y = C (φ y)`, with `C` the linear map of the matrix `B₀` of
`RiemannDist`, is `1 / √(1 - ε)`-Lipschitz for the Riemannian length of paths in the region where
the normalization sandwich holds: `√(1 - ε) |Ψ(γ 1) - Ψ(γ 0)| ≤ pathELength γ 0 1`.
-/

@[expose] public section

namespace RiemannLength

open RiemannSharp RiemannChart RiemannNormal RiemannDist RiemannPath Bundle Manifold Set
  Filter Topology MeasureTheory

/-- The linear map of a `2 × 2` matrix on the Euclidean plane. -/
noncomputable def Cm (B : Fin 2 → Fin 2 → ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B : Matrix (Fin 2) (Fin 2) ℝ))

theorem Cm_apply (B : Fin 2 → Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    Cm B x i = ∑ j, B i j * x j := by
  change (Matrix.toEuclideanLin (B : Matrix (Fin 2) (Fin 2) ℝ) x) i = _
  rw [show Matrix.toEuclideanLin (B : Matrix (Fin 2) (Fin 2) ℝ) x =
      WithLp.toLp 2 (Matrix.mulVec (B : Matrix (Fin 2) (Fin 2) ℝ) (WithLp.ofLp x)) from rfl]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem norm_Cm (B : Fin 2 → Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Cm B x‖ = Real.sqrt (RiemannSharp.sq (RiemannNormal.lin B (fun k => x k))) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  unfold RiemannSharp.sq RiemannNormal.lin
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Cm_apply]

/-- The normalized chart map at `x₀`: `Ψ y = B₀ (φ y)`, with `B₀` taken at `y₀`. -/
noncomputable def Psi {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    (x₀ y₀ y : M) : EuclideanSpace ℝ (Fin 2) :=
  Cm (Bmat x₀ y₀) (extChartAt (𝓡∂ 2) x₀ y)

section Riemann

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
  (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
/-- **Pointwise length bound.** Where the normalization sandwich holds, the normalized chart
map is `1/√(1-ε)`-Lipschitz along a path, at each time of differentiability. -/
theorem sqrt_mul_norm_deriv_Psi_le (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source)
    {ε : ℝ} (hε1 : ε < 1) (γ : ℝ → M) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) γ t)
    (hx : γ t ∈ (chartAt (EuclideanHalfSpace 2) x₀).source)
    (hsand : ∀ u : Fin 2 → ℝ, (1 - ε) * RiemannSharp.sq u ≤
        quadForm (transf (A0 x₀ y₀) (gram x₀ (γ t))) u ∧
      quadForm (transf (A0 x₀ y₀) (gram x₀ (γ t))) u ≤ (1 + ε) * RiemannSharp.sq u) :
    Real.sqrt (1 - ε) * ‖deriv (fun s => Psi x₀ y₀ (γ s)) t‖ ≤ ‖mfderiv% γ t 1‖ := by
  have hφ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (extChartAt (𝓡∂ 2) x₀) (γ t) := mdifferentiableAt_extChartAt hx
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (extChartAt (𝓡∂ 2) x₀ ∘ γ) t := hφ.comp t hγ
  have hdiff : DifferentiableAt ℝ (fun s => extChartAt (𝓡∂ 2) x₀ (γ s)) t :=
    mdifferentiableAt_iff_differentiableAt.1 hc
  have hd := RiemannPath.deriv_extChartAt_comp x₀ γ hγ hx
  have hPsi : HasDerivAt (fun s => Psi x₀ y₀ (γ s))
      (Cm (Bmat x₀ y₀) (chartVec x₀ (γ t) (mfderiv% γ t 1))) t := by
    rw [← hd]
    exact (Cm (Bmat x₀ y₀)).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  rw [hPsi.deriv, norm_Cm]
  have hb := norm_ge_normalized x₀ hy₀ (γ t) hx hε1 hsand (mfderiv% γ t 1)
  exact hb

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
  (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
/-- **Path bound.** A path in the region where the normalization sandwich holds has normalized
displacement at most `1/√(1-ε)` times its Riemannian length. -/
theorem sqrt_mul_enorm_Psi_sub_le (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) {ε : ℝ} (hε1 : ε < 1) (γ : ℝ → M)
    (hγ : CMDiff[Icc 0 1] 1 γ)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (chartAt (EuclideanHalfSpace 2) x₀).source ∧
      ∀ u : Fin 2 → ℝ, (1 - ε) * RiemannSharp.sq u ≤
        quadForm (transf (A0 x₀ y₀) (gram x₀ (γ t))) u ∧
        quadForm (transf (A0 x₀ y₀) (gram x₀ (γ t))) u ≤ (1 + ε) * RiemannSharp.sq u) :
    ENNReal.ofReal (Real.sqrt (1 - ε)) * ‖Psi x₀ y₀ (γ 1) - Psi x₀ y₀ (γ 0)‖ₑ ≤
      pathELength (𝓡∂ 2) γ 0 1 := by
  have hφc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
      (extChartAt (𝓡∂ 2) x₀ ∘ γ) (Icc 0 1) :=
    (contMDiffOn_extChartAt (I := 𝓡∂ 2) (x := x₀)).comp hγ
      (fun t ht => (hin t ht).1)
  have hcd : ContDiffOn ℝ 1 (fun s => Psi x₀ y₀ (γ s)) (Icc 0 1) := by
    have h1 : ContDiffOn ℝ 1 (fun s => extChartAt (𝓡∂ 2) x₀ (γ s)) (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.1 hφc
    exact (Cm (Bmat x₀ y₀)).contDiff.comp_contDiffOn h1
  have hbound := eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hcd zero_le_one
  have hpt : ∀ x ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (1 - ε)) * ‖derivWithin (fun s => Psi x₀ y₀ (γ s)) (Icc 0 1) x‖ₑ ≤
        ‖mfderiv% γ x 1‖ₑ := by
    intro x hx
    have hγx : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) γ x :=
      ((hγ x (Ioo_subset_Icc_self hx)).mdifferentiableWithinAt (by norm_num)).mdifferentiableAt
        (Icc_mem_nhds hx.1 hx.2)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    have hb := sqrt_mul_norm_deriv_Psi_le x₀ hy₀ hε1 γ hγx (hin x (Ioo_subset_Icc_self hx)).1
      (hin x (Ioo_subset_Icc_self hx)).2
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hb
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc ENNReal.ofReal (Real.sqrt (1 - ε)) * ‖Psi x₀ y₀ (γ 1) - Psi x₀ y₀ (γ 0)‖ₑ
      ≤ ENNReal.ofReal (Real.sqrt (1 - ε)) *
          ∫⁻ x in Icc (0 : ℝ) 1, ‖derivWithin (fun s => Psi x₀ y₀ (γ s)) (Icc 0 1) x‖ₑ :=
        by gcongr
    _ = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (1 - ε)) *
          ‖derivWithin (fun s => Psi x₀ y₀ (γ s)) (Icc 0 1) x‖ₑ := by
        rw [restrict_Ioo_eq_restrict_Icc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ‖mfderiv% γ x 1‖ₑ :=
        setLIntegral_mono' measurableSet_Ioo (fun x hx => hpt x hx)

end Riemann

section Distance

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]

/-- There is a Riemannian radius around `y₀` inside which the normalization sandwich holds. -/
theorem exists_radius [RegularSpace M] [IsRiemannianManifold (𝓡∂ 2) M] (x₀ : M)
    {y₀ : M} (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : M, riemannianEDist (𝓡∂ 2) y₀ w < ENNReal.ofReal r →
      w ∈ (chartAt (EuclideanHalfSpace 2) x₀).source ∧
        ∀ u : Fin 2 → ℝ, (1 - ε) * RiemannSharp.sq u ≤
          quadForm (transf (A0 x₀ y₀) (gram x₀ w)) u ∧
          quadForm (transf (A0 x₀ y₀) (gram x₀ w)) u ≤ (1 + ε) * RiemannSharp.sq u := by
  have hW : ∀ᶠ w in 𝓝 y₀, w ∈ (chartAt (EuclideanHalfSpace 2) x₀).source ∧
      ∀ u : Fin 2 → ℝ, (1 - ε) * RiemannSharp.sq u ≤
        quadForm (transf (A0 x₀ y₀) (gram x₀ w)) u ∧
        quadForm (transf (A0 x₀ y₀) (gram x₀ w)) u ≤ (1 + ε) * RiemannSharp.sq u := by
    filter_upwards [chart_normalized x₀ hy₀ hε,
      (chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds hy₀]
      with w hw hsrc
    exact ⟨hsrc, hw⟩
  obtain ⟨c, hc, hsub⟩ := setOfPred_riemannianEDist_lt_subset_nhds' (I := 𝓡∂ 2) hW
  have hc' : min c 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hcpos : min c 1 ≠ 0 := (lt_min hc zero_lt_one).ne'
  refine ⟨(min c 1).toReal, ENNReal.toReal_pos hcpos hc', fun w hw => ?_⟩
  rw [ENNReal.ofReal_toReal hc'] at hw
  exact hsub (lt_of_lt_of_le hw (min_le_left _ _))

omit [IsManifold (𝓡∂ 2) 1 M] [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
  (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
/-- A path of short length starting in a small ball stays in a larger ball. -/
theorem stay_in_ball (x₀ y : M) {r : ℝ} (hr : 0 < r) {γ : ℝ → M}
    (hγ : CMDiff[Icc 0 1] 1 γ) (h0 : γ 0 = y)
    (hy : riemannianEDist (𝓡∂ 2) x₀ y < ENNReal.ofReal (r / 2))
    (hL : pathELength (𝓡∂ 2) γ 0 1 < ENNReal.ofReal (r / 2)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    riemannianEDist (𝓡∂ 2) x₀ (γ t) < ENNReal.ofReal r := by
  have h1 : riemannianEDist (𝓡∂ 2) y (γ t) ≤ pathELength (𝓡∂ 2) γ 0 t :=
    riemannianEDist_le_pathELength (I := 𝓡∂ 2) (hγ.mono (Icc_subset_Icc le_rfl ht.2))
      h0 rfl ht.1
  have h2 : pathELength (𝓡∂ 2) γ 0 t ≤ pathELength (𝓡∂ 2) γ 0 1 :=
    pathELength_mono (I := 𝓡∂ 2) le_rfl ht.2
  have h3 : riemannianEDist (𝓡∂ 2) x₀ (γ t) ≤
      riemannianEDist (𝓡∂ 2) x₀ y + riemannianEDist (𝓡∂ 2) y (γ t) :=
    riemannianEDist_triangle (I := 𝓡∂ 2)
  calc riemannianEDist (𝓡∂ 2) x₀ (γ t)
      ≤ riemannianEDist (𝓡∂ 2) x₀ y + riemannianEDist (𝓡∂ 2) y (γ t) := h3
    _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) :=
        ENNReal.add_lt_add hy (lt_of_le_of_lt (h1.trans h2) hL)
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
  (fun x : M ↦ TangentSpace (𝓡∂ 2) x)] in
/-- **Distance comparison.** For `y, z` near `y₀`, the normalized displacement is bounded by the
Riemannian distance: `√(1-ε) |Ψ z - Ψ y| ≤ d(y, z)`. -/
theorem normalized_dist_le (x₀ : M) {y₀ : M}
    (hy₀ : y₀ ∈ (chartAt (EuclideanHalfSpace 2) x₀).source)
    {ε : ℝ} (hε1 : ε < 1) {r : ℝ} (hr : 0 < r)
    (hball : ∀ w : M, riemannianEDist (𝓡∂ 2) y₀ w < ENNReal.ofReal r →
      w ∈ (chartAt (EuclideanHalfSpace 2) x₀).source ∧
        ∀ u : Fin 2 → ℝ, (1 - ε) * RiemannSharp.sq u ≤
          quadForm (transf (A0 x₀ y₀) (gram x₀ w)) u ∧
          quadForm (transf (A0 x₀ y₀) (gram x₀ w)) u ≤ (1 + ε) * RiemannSharp.sq u)
    {y z : M} (hy : riemannianEDist (𝓡∂ 2) y₀ y < ENNReal.ofReal (r / 4))
    (hz : riemannianEDist (𝓡∂ 2) y₀ z < ENNReal.ofReal (r / 4)) :
    ENNReal.ofReal (Real.sqrt (1 - ε)) * ‖Psi x₀ y₀ z - Psi x₀ y₀ y‖ₑ ≤
      riemannianEDist (𝓡∂ 2) y z := by
  have hD : riemannianEDist (𝓡∂ 2) y z < ENNReal.ofReal (r / 2) := by
    have h := riemannianEDist_triangle (I := 𝓡∂ 2) (x := y) (y := y₀) (z := z)
    have hc : riemannianEDist (𝓡∂ 2) y y₀ = riemannianEDist (𝓡∂ 2) y₀ y := riemannianEDist_comm
    rw [hc] at h
    calc riemannianEDist (𝓡∂ 2) y z
        ≤ riemannianEDist (𝓡∂ 2) y₀ y + riemannianEDist (𝓡∂ 2) y₀ z := h
      _ < ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) := ENNReal.add_lt_add hy hz
      _ = ENNReal.ofReal (r / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  have hm : riemannianEDist (𝓡∂ 2) y z < min a (ENNReal.ofReal (r / 2)) := lt_min ha hD
  obtain ⟨a', hDa', ha'm⟩ := exists_between hm
  have ha'a : a' < a := lt_of_lt_of_le ha'm (min_le_left _ _)
  have ha'r : a' < ENNReal.ofReal (r / 2) := lt_of_lt_of_le ha'm (min_le_right _ _)
  obtain ⟨γ, h0, h1, hγ, hL⟩ := exists_lt_of_riemannianEDist_lt (I := 𝓡∂ 2) hDa'
  have hy' : riemannianEDist (𝓡∂ 2) y₀ y < ENNReal.ofReal (r / 2) :=
    hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (chartAt (EuclideanHalfSpace 2) x₀).source ∧
      ∀ u : Fin 2 → ℝ, (1 - ε) * RiemannSharp.sq u ≤
        quadForm (transf (A0 x₀ y₀) (gram x₀ (γ t))) u ∧
        quadForm (transf (A0 x₀ y₀) (gram x₀ (γ t))) u ≤ (1 + ε) * RiemannSharp.sq u :=
    fun t ht => hball (γ t) (stay_in_ball y₀ y hr hγ h0 hy' (hL.trans ha'r) ht)
  have hpb := sqrt_mul_enorm_Psi_sub_le x₀ hy₀ hε1 γ hγ hin
  rw [h0, h1] at hpb
  exact le_of_lt (hpb.trans_lt (hL.trans ha'a))

end Distance

end RiemannLength
