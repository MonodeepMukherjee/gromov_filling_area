/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.BoxStokes
public import GromovFillingArea.RiemannGrad

/-!
# Stokes' theorem near a point of a Riemannian surface

Let `M` be a `C¹` Riemannian surface whose boundary is an isometric circle `ι`. Every point `z₀`
has a neighbourhood `V` and a sign `s = ±1` such that, for all Lipschitz `f, g : M → ℝ` with
`f = 0` off `V`,

  `∫ det (∇(f ∘ ψ), ∇(g ∘ ψ)) = s ∮ f dg`,

where `ψ` is the inverse chart at `z₀`, the left integral is over the interior of its domain and
the right one is over the boundary circle (`exists_chart_stokes`). For interior points both
sides vanish.
-/

@[expose] public section

namespace ChartStokes

open Set Filter Topology MeasureTheory BoxStokes BoundaryEdge TorusAnchors TorusForm RiemannArea
  RiemannGrad Bundle Manifold
open scoped NNReal

/-- The Jacobian of two functions on `M`, read in the chart at `x₀`. -/
noncomputable def chartJac {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (x₀ : M) (f g : M → ℝ) (x : Pl) : ℝ :=
  det2 (grad (fun z => f ((extChartAt (𝓡∂ 2) x₀).symm z)) x)
    (grad (fun z => g ((extChartAt (𝓡∂ 2) x₀).symm z)) x)

theorem isClosed_cbox (a₁ a₂ b₁ b₂ : ℝ) : IsClosed (cbox a₁ a₂ b₁ b₂) :=
  (isClosed_Icc.preimage (by fun_prop : Continuous fun v : Pl => v 0)).inter
    (isClosed_Icc.preimage (by fun_prop : Continuous fun v : Pl => v 1))

theorem dist_le_of_mem_cbox {p v : Pl} {δ : ℝ} (h0 : |v 0 - p 0| ≤ δ) (h1 : |v 1 - p 1| ≤ δ) :
    dist v p ≤ 2 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h0
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have a := sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
  have b := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  nlinarith

section Topological

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M]

/-- A point is a boundary point iff its first chart coordinate vanishes. -/
theorem mem_boundary_iff (x₀ : M) {y : M} (hy : y ∈ (extChartAt (𝓡∂ 2) x₀).source) :
    y ∈ (𝓡∂ 2).boundary M ↔ (extChartAt (𝓡∂ 2) x₀ y : Pl) 0 = 0 := by
  have hyt := (extChartAt (𝓡∂ 2) x₀).map_source hy
  have hr : extChartAt (𝓡∂ 2) x₀ y ∈ range (𝓡∂ 2) := extChartAt_target_subset_range x₀ hyt
  have h0 : 0 ≤ (extChartAt (𝓡∂ 2) x₀ y : Pl) 0 := by
    rwa [range_modelWithCornersEuclideanHalfSpace] at hr
  have hint : (𝓡∂ 2).IsInteriorPoint y ↔ 0 < (extChartAt (𝓡∂ 2) x₀ y : Pl) 0 := by
    rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas _ x₀)
      (by rwa [extChartAt_source] at hy)]
    change extChartAt (𝓡∂ 2) x₀ y ∈ interior (extChartAt (𝓡∂ 2) x₀).target ↔ _
    constructor
    · intro h
      have := interior_mono (extChartAt_target_subset_range x₀) h
      rwa [interior_range_modelWithCornersEuclideanHalfSpace] at this
    · intro h
      have hn : range (𝓡∂ 2) ∈ 𝓝 (extChartAt (𝓡∂ 2) x₀ y) := by
        rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
        exact h
      rw [mem_interior_iff_mem_nhds, ← nhdsWithin_eq_nhds.2 hn]
      exact extChartAt_target_mem_nhdsWithin_of_mem hyt
  change (𝓡∂ 2).IsBoundaryPoint y ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, hint, not_lt]
  exact ⟨fun h => le_antisymm h h0, fun h => h.le⟩

end Topological

section Metric

variable {M : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

/-- **Stokes' theorem near a point.** -/
theorem exists_chart_stokes {ι : Circle2Pi → M} (hι : RimBiLip ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) (z₀ : M) :
    ∃ V : Set M, IsOpen V ∧ z₀ ∈ V ∧ V ⊆ (extChartAt (𝓡∂ 2) z₀).source ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ (f g : M → ℝ) (Kf Kg : ℝ≥0), LipschitzWith Kf f →
        LipschitzWith Kg g → (∀ x ∉ V, f x = 0) →
        ∫ x in interior (extChartAt (𝓡∂ 2) z₀).target, chartJac z₀ f g x = s * circ ι f g := by
  have hπ := Real.pi_pos
  obtain ⟨K, hK⟩ := hι.anti
  set φ := extChartAt (𝓡∂ 2) z₀ with hφ
  set ψ := φ.symm with hψ
  set p : Pl := φ z₀ with hp
  have hpt : p ∈ φ.target := mem_extChartAt_target z₀
  have hψp : ψ p = z₀ := extChartAt_to_inv z₀
  have hrange : ∀ v : Pl, v ∈ range (𝓡∂ 2) ↔ 0 ≤ v 0 := fun v => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl
  have hp0 : 0 ≤ p 0 := (hrange p).1 (extChartAt_target_subset_range z₀ hpt)
  obtain ⟨ρ, hρ, C, hsub, hLip⟩ := exists_lipschitzOnWith_symm z₀ hpt
  -- the size of the box
  obtain ⟨δ, hδ, hδρ, hδC, hδp⟩ : ∃ δ > 0, 2 * δ < ρ ∧ (K * C : ℝ≥0) * (2 * δ) ≤ Real.pi / 4 ∧
      (0 < p 0 → δ ≤ p 0) := by
    refine ⟨min (min (ρ / 3) (Real.pi / (8 * ((K * C : ℝ≥0) + 1)))) (if 0 < p 0 then p 0 else 1),
      ?_, ?_, ?_, ?_⟩
    · refine lt_min (lt_min (by positivity) (by positivity)) ?_
      split_ifs with h
      · exact h
      · exact one_pos
    · have := (min_le_left (min (ρ / 3) (Real.pi / (8 * ((K * C : ℝ≥0) + 1))))
        (if 0 < p 0 then p 0 else 1)).trans (min_le_left _ _)
      linarith
    · have := (min_le_left (min (ρ / 3) (Real.pi / (8 * ((K * C : ℝ≥0) + 1))))
        (if 0 < p 0 then p 0 else 1)).trans (min_le_right _ _)
      have hC0 : (0 : ℝ) ≤ (K * C : ℝ≥0) := (K * C).coe_nonneg
      calc ((K * C : ℝ≥0) : ℝ) * (2 * _)
          ≤ (K * C : ℝ≥0) * (2 * (Real.pi / (8 * ((K * C : ℝ≥0) + 1)))) := by gcongr
        _ = Real.pi / 4 * ((K * C : ℝ≥0) / ((K * C : ℝ≥0) + 1)) := by
            field_simp
            ring
        _ ≤ Real.pi / 4 * 1 := by
            gcongr
            exact (div_le_one (by positivity)).2 (by linarith)
        _ = Real.pi / 4 := mul_one _
    · intro h
      refine (min_le_right _ _).trans_eq (by rw [ite_eq_left h])
  -- the neighbourhood
  set O : Set Pl := obox (p 0 - δ / 2) (p 1 - δ / 2) (p 0 + δ / 2) (p 1 + δ / 2) with hO
  set V : Set M := φ.source ∩ φ ⁻¹' O with hV
  have hVo : IsOpen V := isOpen_extChartAt_preimage' z₀ (isOpen_obox _ _ _ _)
  have hzV : z₀ ∈ V := ⟨mem_extChartAt_source z₀, by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [← hp] <;> linarith⟩
  -- a function vanishing off `V`, read in the chart, vanishes off `O`
  have hoff : ∀ f : M → ℝ, (∀ x ∉ V, f x = 0) → ∀ v ∈ φ.target, v ∉ O → f (ψ v) = 0 := by
    intro f hf v hv hvO
    refine hf _ fun h => hvO ?_
    have h2 : φ (ψ v) ∈ O := h.2
    rwa [φ.right_inv hv] at h2
  -- the general computation for a box with left side `a`
  have hbox : ∀ a : ℝ, 0 ≤ a → p 0 - δ ≤ a → a ≤ p 0 → (a = p 0 - δ ∨ a = 0) →
      (cbox a (p 1 - δ) (p 0 + δ) (p 1 + δ) ⊆ φ.target) ∧
      LipschitzOnWith C ψ (cbox a (p 1 - δ) (p 0 + δ) (p 1 + δ)) ∧
      (∀ v ∈ cbox a (p 1 - δ) (p 0 + δ) (p 1 + δ), K * dist (ψ v) z₀ ≤ Real.pi / 4) ∧
      ∀ (f g : M → ℝ) (Kf Kg : ℝ≥0), LipschitzWith Kf f → LipschitzWith Kg g →
        (∀ x ∉ V, f x = 0) → ∫ x in interior φ.target, chartJac z₀ f g x =
          -∫ y in p 1 - δ..p 1 + δ, f (ψ (toPl (a, y))) *
            deriv (fun y => g (ψ (toPl (a, y)))) y := by
    intro a ha0 ha1 ha2 ha3
    have hdist : ∀ v ∈ cbox a (p 1 - δ) (p 0 + δ) (p 1 + δ), dist v p ≤ 2 * δ := by
      rintro v ⟨⟨h1, h2⟩, h3, h4⟩
      exact dist_le_of_mem_cbox (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩)
    have hin : cbox a (p 1 - δ) (p 0 + δ) (p 1 + δ) ⊆ Metric.ball p ρ ∩ range (𝓡∂ 2) :=
      fun v hv => ⟨(hdist v hv).trans_lt hδρ, (hrange v).2 (ha0.trans hv.1.1)⟩
    have hLQ := hLip.mono hin
    have hpin : p ∈ Metric.ball p ρ ∩ range (𝓡∂ 2) := ⟨Metric.mem_ball_self hρ, (hrange p).2 hp0⟩
    refine ⟨hin.trans hsub, hLQ, fun v hv => ?_, fun f g Kf Kg hf hg hf0 => ?_⟩
    · have h := hLip.dist_le_mul v (hin hv) p hpin
      change dist (ψ v) (ψ p) ≤ _ at h
      rw [hψp] at h
      refine (mul_le_mul_of_nonneg_left (h.trans
        (mul_le_mul_of_nonneg_left (hdist v hv) C.coe_nonneg)) K.coe_nonneg).trans ?_
      rwa [← mul_assoc, ← NNReal.coe_mul]
    · have hT : ∀ v ∈ cbox a (p 1 - δ) (p 0 + δ) (p 1 + δ), v ∉ O → f (ψ v) = 0 :=
        fun v hv => hoff f hf0 v (hsub (hin hv))
      have hoc : obox a (p 1 - δ) (p 0 + δ) (p 1 + δ) ⊆ cbox a (p 1 - δ) (p 0 + δ) (p 1 + δ) :=
        fun v hv => ⟨Ioo_subset_Icc_self hv.1, Ioo_subset_Icc_self hv.2⟩
      have hst := box_stokes (F := fun v => f (ψ v)) (G := fun v => g (ψ v))
        (a₁ := a) (a₂ := p 1 - δ) (b₁ := p 0 + δ) (b₂ := p 1 + δ) (by linarith) (by linarith)
        (hf.comp_lipschitzOnWith hLQ) (hg.comp_lipschitzOnWith hLQ)
        (fun y hy => hT _ ⟨⟨by simp; linarith, le_rfl⟩, hy⟩ fun h => by
          have := h.1.2
          simp at this
          linarith)
        (fun x hx => hT _ ⟨hx, ⟨le_rfl, by simp; linarith⟩⟩ fun h => by
          have := h.2.1
          simp at this
          linarith)
        (fun x hx => hT _ ⟨hx, ⟨by simp; linarith, le_rfl⟩⟩ fun h => by
          have := h.2.2
          simp at this
          linarith)
      rw [← hst]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_interior.measurableSet
        (interior_maximal ((hoc.trans hin).trans hsub) (isOpen_obox _ _ _ _)) ?_
      rintro x ⟨hxi, hxo⟩
      have hx0 : 0 < x 0 := by
        have := interior_mono (extChartAt_target_subset_range z₀) hxi
        rwa [interior_range_modelWithCornersEuclideanHalfSpace] at this
      have hxc : x ∉ cbox (p 0 - δ / 2) (p 1 - δ / 2) (p 0 + δ / 2) (p 1 + δ / 2) := by
        rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine hxo ⟨⟨?_, by linarith⟩, by linarith, by linarith⟩
        rcases ha3 with h | h
        · linarith
        · rwa [h]
      have hev : (fun z => f (ψ z)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isOpen_interior.mem_nhds hxi,
          (isClosed_cbox _ _ _ _).isOpen_compl.mem_nhds hxc] with v hv hvc
        exact hoff f hf0 v (interior_subset hv)
          fun h => hvc ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
      unfold chartJac grad
      rw [hev.fderiv_eq]
      simp [det2]
  refine ⟨V, hVo, hzV, inter_subset_left, ?_⟩
  rcases hp0.eq_or_lt with hzero | hpos
  · -- a boundary point: the left edge is an arc of the circle
    obtain ⟨hQt, hQL, hQd, hform⟩ := hbox 0 le_rfl (by linarith) hp0 (Or.inr rfl)
    have hedge : ∀ y ∈ Icc (p 1 - δ) (p 1 + δ),
        toPl (0, y) ∈ cbox 0 (p 1 - δ) (p 0 + δ) (p 1 + δ) := fun y hy =>
      ⟨⟨le_rfl, by simp; linarith⟩, hy⟩
    have hEb : ∀ y ∈ Icc (p 1 - δ) (p 1 + δ), ψ (toPl (0, y)) ∈ range ι := by
      intro y hy
      have ht := hQt (hedge y hy)
      rw [← hbd, mem_boundary_iff z₀ (φ.map_target ht)]
      change (φ (ψ _) : Pl) 0 = 0
      rw [φ.right_inv ht]
      rfl
    have hz₀ : z₀ ∈ range ι := by
      rw [← hbd, mem_boundary_iff z₀ (mem_extChartAt_source z₀)]
      exact hzero.symm
    have hEL : LipschitzOnWith (C * 1) (fun y : ℝ => ψ (toPl (0, y)))
        (Icc (p 1 - δ) (p 1 + δ)) := by
      refine hQL.comp (LipschitzWith.of_dist_le_mul fun y z => ?_).lipschitzOnWith
        fun y hy => hedge y hy
      rw [EuclideanSpace.dist_eq]
      simp [Fin.sum_univ_two, Real.sqrt_sq dist_nonneg]
    obtain ⟨s, hs, hE⟩ := edge_integral hι hK (by linarith) hEL
      (fun y hy z hz h => by
        have h1 := φ.symm.injOn (hQt (hedge y hy)) (hQt (hedge z hz)) h
        exact congrArg (fun v : Pl => v 1) h1)
      hEb hz₀ (fun y hy => hQd _ (hedge y hy))
    refine ⟨-s, by rcases hs with rfl | rfl <;> simp, fun f g Kf Kg hf hg hf0 => ?_⟩
    rw [hform f g Kf Kg hf hg hf0, hE f g Kf Kg hf hg fun x hx hxE => hf0 x fun hxV => hxE ?_,
      neg_mul]
    -- a boundary point in `V` lies on the edge
    obtain ⟨hxs, ⟨h1, h2⟩, h3, h4⟩ := hxV
    have hx0 : (φ x : Pl) 0 = 0 := by
      rw [← hbd] at hx
      exact (mem_boundary_iff z₀ hxs).1 hx
    refine ⟨(φ x : Pl) 1, ⟨by linarith, by linarith⟩, ?_⟩
    have : toPl (0, (φ x : Pl) 1) = φ x := by
      rw [← hx0]
      exact toPl_eta _
    change ψ (toPl (0, (φ x : Pl) 1)) = x
    rw [this]
    exact φ.left_inv hxs
  · -- an interior point: both sides vanish
    obtain ⟨hQt, -, -, hform⟩ := hbox (p 0 - δ) (by linarith [hδp hpos]) le_rfl (by linarith)
      (Or.inl rfl)
    refine ⟨1, Or.inl rfl, fun f g Kf Kg hf hg hf0 => ?_⟩
    rw [hform f g Kf Kg hf hg hf0, one_mul]
    have h1 : ∫ y in p 1 - δ..p 1 + δ, f (ψ (toPl (p 0 - δ, y))) *
        deriv (fun y => g (ψ (toPl (p 0 - δ, y)))) y = ∫ _ in p 1 - δ..p 1 + δ, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun y hy => ?_
      have hm : toPl (p 0 - δ, y) ∈ cbox (p 0 - δ) (p 1 - δ) (p 0 + δ) (p 1 + δ) :=
        ⟨⟨le_rfl, by simp; linarith⟩, Ioo_subset_Icc_self hy⟩
      have h0 : f (ψ (toPl (p 0 - δ, y))) = 0 := hoff f hf0 _ (hQt hm) fun h => by
        have := h.1.1
        simp at this
        linarith
      simp only [h0, zero_mul]
    have h2 : ∀ t, f (bpt ι t) = 0 := by
      intro t
      refine hf0 _ fun hxV => ?_
      have hb : bpt ι t ∈ (𝓡∂ 2).boundary M := by
        rw [hbd]
        exact ⟨_, rfl⟩
      have h3 := (mem_boundary_iff z₀ hxV.1).1 hb
      have h4 : p 0 - δ / 2 < (φ (bpt ι t) : Pl) 0 := hxV.2.1.1
      linarith [hδp hpos]
    rw [h1]
    simp [circ, h2]

end Metric

end ChartStokes
