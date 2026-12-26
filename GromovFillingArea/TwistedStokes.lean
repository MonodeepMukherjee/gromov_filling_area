/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.GlobalStokes
public import GromovFillingArea.OrientableSurface

/-!
# Stokes' theorem for twisted functions on any compact surface

On a surface that need not be orientable, the integral of a Jacobian `det (∇f, ∇g)` depends on the
chart. It does not if `f` is a *twisted function*: a family `f z`, one function for each chart `z`,
with `f z' = ± f z` on overlaps, where the sign is the sign `sg z z'` of the coordinate change.

* `integral_change`: the integral of the Jacobian of a twisted function does not depend on the
  chart.
* `StokesCover`: a finite partition of unity with Stokes' theorem in each chart;
  `exists_stokesCover` constructs one on every compact surface.
* `StokesCover.sign_boundary`: the boundary orientation is a twisted function on the boundary.
* `StokesCover.total`: the integral of the Jacobian of a twisted function over a Borel set;
  `total_chart` computes it in one chart and `total_univ` is Stokes' theorem.
-/

@[expose] public section

namespace TwistedStokes

open Set Filter Topology MeasureTheory TorusForm TorusCalib TorusAnchors BoundaryEdge ChartStokes
  RiemannArea RiemannGrad SurfaceOrientation ChartChange GluingTools GlobalStokes Bundle Manifold
open scoped NNReal ENNReal

section Near

variable {M : Type*} [MetricSpace M] [CompactSpace M] {f g : M → ℝ} {y : M}

/-- Near `y`, the function `f` agrees with a Lipschitz function. -/
def LipNear (f : M → ℝ) (y : M) : Prop := ∃ h, Lip h ∧ f =ᶠ[𝓝 y] h

omit [CompactSpace M] in
theorem Lip.near (hf : Lip f) (y : M) : LipNear f y := ⟨f, hf, EventuallyEq.rfl⟩

theorem LipNear.mul (hf : LipNear f y) (hg : LipNear g y) : LipNear (fun x => f x * g x) y := by
  obtain ⟨a, ha, ha'⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hg
  exact ⟨_, ha.mul hb, ha'.mul hb'⟩

/-- A function on a compact space that is Lipschitz near every point is Lipschitz. -/
theorem lip_of_near (h : ∀ y, LipNear f y) : Lip f := by
  have hl : LocallyLipschitzOn univ f := by
    intro y _
    obtain ⟨k, ⟨K, hK⟩, hfk⟩ := h y
    refine ⟨K, {x | f x = k x}, by rwa [nhdsWithin_univ], fun a ha b hb => ?_⟩
    rw [show f a = k a from ha, show f b = k b from hb]
    exact hK a b
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact isCompact_univ
  exact ⟨K, lipschitzOnWith_univ.1 hK⟩

end Near

section Sign

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The sign of the coordinate change from the chart at `z` to the chart at `z'`. -/
noncomputable def sg (z z' y : M) : ℝ :=
  if 0 < coordDet (chartAt (EuclideanHalfSpace 2) z) (chartAt (EuclideanHalfSpace 2) z') y
    then 1 else -1

theorem sg_or (z z' y : M) : sg z z' y = 1 ∨ sg z z' y = -1 := by
  unfold sg
  split_ifs <;> simp

theorem sg_mul_self (z z' y : M) : sg z z' y * sg z z' y = 1 := by
  rcases sg_or z z' y with h | h <;> rw [h] <;> norm_num

variable [IsManifold (𝓡∂ 2) 1 M] {z z' z'' y : M}

theorem coordDet_ne_zero (h : y ∈ (extChartAt (𝓡∂ 2) z).source)
    (h' : y ∈ (extChartAt (𝓡∂ 2) z').source) :
    coordDet (chartAt (EuclideanHalfSpace 2) z) (chartAt (EuclideanHalfSpace 2) z') y ≠ 0 := by
  rw [extChartAt_source] at h h'
  have h1 := coordDet_mul (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := 1) z)
    (IsManifold.chart_mem_maximalAtlas z') (IsManifold.chart_mem_maximalAtlas z) h h' h
  rw [coordDet_self h] at h1
  exact right_ne_zero_of_mul (h1 ▸ one_ne_zero)

theorem sg_mul_abs (h : y ∈ (extChartAt (𝓡∂ 2) z).source)
    (h' : y ∈ (extChartAt (𝓡∂ 2) z').source) :
    sg z z' y *
      |coordDet (chartAt (EuclideanHalfSpace 2) z) (chartAt (EuclideanHalfSpace 2) z') y| =
      coordDet (chartAt (EuclideanHalfSpace 2) z) (chartAt (EuclideanHalfSpace 2) z') y := by
  have h0 := coordDet_ne_zero h h'
  unfold sg
  split_ifs with hp
  · rw [abs_of_pos hp, one_mul]
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hp) h0)]
    ring

theorem sg_trans (h : y ∈ (extChartAt (𝓡∂ 2) z).source) (h' : y ∈ (extChartAt (𝓡∂ 2) z').source)
    (h'' : y ∈ (extChartAt (𝓡∂ 2) z'').source) : sg z z'' y = sg z' z'' y * sg z z' y := by
  have h1 := coordDet_ne_zero h h'
  have h2 := coordDet_ne_zero h' h''
  rw [extChartAt_source] at h h' h''
  unfold sg
  rw [coordDet_mul (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := 1) z)
    (IsManifold.chart_mem_maximalAtlas z') (IsManifold.chart_mem_maximalAtlas z'') h h' h'']
  rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b
  · rw [ite_eq_left (mul_pos_of_neg_of_neg b a), ite_eq_right b.not_gt, ite_eq_right a.not_gt]
    norm_num
  · rw [ite_eq_right (mul_neg_of_pos_of_neg b a).not_gt, ite_eq_left b, ite_eq_right a.not_gt]
    norm_num
  · rw [ite_eq_right (mul_neg_of_neg_of_pos b a).not_gt, ite_eq_right b.not_gt, ite_eq_left a]
    norm_num
  · rw [ite_eq_left (mul_pos b a), ite_eq_left b, ite_eq_left a]
    norm_num

/-- The sign is locally constant. -/
theorem sg_eventually (h : y ∈ (extChartAt (𝓡∂ 2) z).source)
    (h' : y ∈ (extChartAt (𝓡∂ 2) z').source) : ∀ᶠ w in 𝓝 y, sg z z' w = sg z z' y := by
  have h0 := coordDet_ne_zero h h'
  rw [extChartAt_source] at h h'
  have hc := continuousAt_coordDet (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := 1) z)
    (IsManifold.chart_mem_maximalAtlas z') h h'
  rcases lt_or_gt_of_ne h0 with a | a
  · filter_upwards [hc.eventually_lt_const a] with w hw
    rw [sg, sg, ite_eq_right hw.not_gt, ite_eq_right a.not_gt]
  · filter_upwards [hc.eventually_const_lt a] with w hw
    rw [sg, sg, ite_eq_left hw, ite_eq_left a]

end Sign

section Change

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The part of the chart at `z` that lies over `A`, without the boundary. -/
noncomputable def pull (z : M) (A : Set M) : Set Pl := dom z ∩ (extChartAt (𝓡∂ 2) z).symm ⁻¹' A

/-- The Jacobian only depends on the germ of the first function. -/
theorem chartJac_congr (z : M) {f f' : M → ℝ} (g : M → ℝ) {x : Pl} (hx : x ∈ dom z)
    (h : f =ᶠ[𝓝 ((extChartAt (𝓡∂ 2) z).symm x)] f') : chartJac z f g x = chartJac z f' g x := by
  have hc := continuousAt_extChartAt_symm'' (I := 𝓡∂ 2) (x := z) (interior_subset hx)
  have hev : (fun v => f ((extChartAt (𝓡∂ 2) z).symm v)) =ᶠ[𝓝 x]
      fun v => f' ((extChartAt (𝓡∂ 2) z).symm v) := hc h
  unfold chartJac grad
  rw [hev.fderiv_eq]

theorem chartJac_const_mul (z : M) (c : ℝ) (f g : M → ℝ) (x : Pl) :
    chartJac z (fun y => c * f y) g x = c * chartJac z f g x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [chartJac, grad, det2]
  · have := invertibleOfNonzero hc
    have h := fderiv_const_smul_of_invertible (𝕜 := ℝ) (x := x)
      (f := fun v => f ((extChartAt (𝓡∂ 2) z).symm v)) c
    have h2 : fderiv ℝ (fun v => c * f ((extChartAt (𝓡∂ 2) z).symm v)) x =
        c • fderiv ℝ (fun v => f ((extChartAt (𝓡∂ 2) z).symm v)) x := h
    unfold chartJac grad
    rw [h2]
    simp only [det2, _root_.smul_apply, smul_eq_mul]
    ring

theorem measurableSet_pull [MeasurableSpace M] [BorelSpace M] (z : M) {A : Set M}
    (hA : MeasurableSet A) : MeasurableSet (pull z A) := by
  have hc : ContinuousOn (extChartAt (𝓡∂ 2) z).symm (dom z) :=
    (continuousOn_extChartAt_symm z).mono interior_subset
  have hm : Measurable ((dom z).domRestrict (extChartAt (𝓡∂ 2) z).symm) :=
    (continuousOn_iff_continuous_domRestrict.1 hc).measurable
  have hd : MeasurableSet (dom z) := isOpen_interior.measurableSet
  have h := MeasurableSet.subtype_image hd (hm hA)
  convert h using 1
  ext x
  simp [pull, and_comm]

variable [IsManifold (𝓡∂ 2) 1 M] [MeasurableSpace M] [BorelSpace M]

/-- **The Jacobian integral of a twisted function does not depend on the chart.** -/
theorem integral_change (z z' : M) {A : Set M} (hA : MeasurableSet A)
    (hz : A ⊆ (extChartAt (𝓡∂ 2) z).source) (hz' : A ⊆ (extChartAt (𝓡∂ 2) z').source)
    {f f' : M → ℝ} (g : M → ℝ) (hf : ∀ y ∈ A, ∀ᶠ w in 𝓝 y, f' w = sg z z' y * f w) :
    (IntegrableOn (chartJac z' f' g) (pull z' A) ↔ IntegrableOn (chartJac z f g) (pull z A)) ∧
      ∫ x in pull z' A, chartJac z' f' g x = ∫ x in pull z A, chartJac z f g x := by
  set ψ := (extChartAt (𝓡∂ 2) z).symm with hψ
  set ψ' := (extChartAt (𝓡∂ 2) z').symm with hψ'
  set τ : Pl → Pl := fun v => extChartAt (𝓡∂ 2) z' (ψ v) with hτ
  have hinv : ∀ x ∈ pull z A, ψ' (τ x) = ψ x := fun x hx =>
    (extChartAt (𝓡∂ 2) z').left_inv (hz' hx.2)
  have himg : τ '' pull z A = pull z' A := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨change_mem_dom z z' hx.1 (hz' hx.2), ?_⟩
      change ψ' (τ x) ∈ A
      rw [hinv x hx]
      exact hx.2
    · rintro ⟨hv, hvA⟩
      have h1 := change_mem_dom z' z hv (hz hvA)
      have h2 : ψ (extChartAt (𝓡∂ 2) z (ψ' v)) = ψ' v := (extChartAt (𝓡∂ 2) z).left_inv (hz hvA)
      refine ⟨extChartAt (𝓡∂ 2) z (ψ' v), ⟨h1, ?_⟩, ?_⟩
      · change ψ (extChartAt (𝓡∂ 2) z (ψ' v)) ∈ A
        rw [h2]
        exact hvA
      · simp only [hτ]
        rw [h2]
        exact (extChartAt (𝓡∂ 2) z').right_inv (interior_subset hv)
  have hinj : InjOn τ (pull z A) := by
    intro x hx y hy hxy
    have h1 : ψ x = ψ y := by rw [← hinv x hx, ← hinv y hy, hxy]
    exact (extChartAt (𝓡∂ 2) z).symm.injOn (interior_subset hx.1) (interior_subset hy.1) h1
  have hsrc : ∀ {w y : M}, y ∈ (extChartAt (𝓡∂ 2) w).source →
      y ∈ (chartAt (EuclideanHalfSpace 2) w).source := fun {w y} hy => by
    rwa [extChartAt_source] at hy
  have hder : ∀ x ∈ pull z A, ∃ L : Pl →L[ℝ] Pl, HasFDerivAt τ L x ∧
      L.det = coordDet (chartAt (EuclideanHalfSpace 2) z) (chartAt (EuclideanHalfSpace 2) z')
        (ψ x) := fun x hx => hasFDerivAt_coordChange z z' hx.1 (hsrc (hz' hx.2))
  choose! L hL hLdet using hder
  have hm := measurableSet_pull z hA
  have hLw : ∀ x ∈ pull z A, HasFDerivWithinAt τ (L x) (pull z A) x := fun x hx =>
    (hL x hx).hasFDerivWithinAt
  have hpt : ∀ x ∈ pull z A, |(L x).det| • chartJac z' f' g (τ x) = chartJac z f g x := by
    intro x hx
    have hτx := change_mem_dom z z' hx.1 (hz' hx.2)
    have h1 : chartJac z' f' g (τ x) = sg z z' (ψ x) * chartJac z' f g (τ x) := by
      rw [← chartJac_const_mul]
      refine chartJac_congr z' g hτx ?_
      change ∀ᶠ w in 𝓝 (ψ' (τ x)), f' w = _
      rw [hinv x hx]
      exact hf _ hx.2
    rw [h1, chartJac_change z z' f g hx.1 (hz' hx.2) (hL x hx), hLdet x hx, smul_eq_mul]
    have h2 := sg_mul_abs (hz hx.2) (hz' hx.2)
    rw [← mul_assoc, mul_comm |_|, h2]
  rw [← himg, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hLw hinj,
    integral_image_eq_integral_abs_det_fderiv_smul volume hm hLw hinj]
  exact ⟨integrableOn_congr_fun hpt hm, setIntegral_congr_fun hm hpt⟩

end Change

section Metric

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]

/-- A finite Lipschitz partition of unity with Stokes' theorem in each chart. -/
structure StokesCover (ι : Circle2Pi → M) where
  /-- the centres of the charts -/
  t : Finset M
  /-- the partition of unity -/
  ρ : M → M → ℝ
  /-- the domains of the charts -/
  V : M → Set M
  /-- the signs of the charts -/
  s : M → ℝ
  lip : ∀ z, Lip (ρ z)
  nonneg : ∀ z y, 0 ≤ ρ z y
  sum_eq : ∀ y, ∑ z ∈ t, ρ z y = 1
  supp : ∀ z, ∃ C : Set M, IsClosed C ∧ C ⊆ V z ∧ ∀ y ∉ C, ρ z y = 0
  isOpen : ∀ z, IsOpen (V z)
  sub : ∀ z, V z ⊆ (extChartAt (𝓡∂ 2) z).source
  sign : ∀ z, s z = 1 ∨ s z = -1
  stokes : ∀ (z : M) (f g : M → ℝ), Lip f → Lip g → (∀ y ∉ V z, f y = 0) →
    ∫ x in dom z, chartJac z f g x = s z * circ ι f g

namespace StokesCover

variable {ι : Circle2Pi → M} (D : StokesCover ι)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ 2) 1 M] in
theorem mem_V {z y : M} (h : D.ρ z y ≠ 0) : y ∈ D.V z := by
  obtain ⟨C, -, hCV, hC0⟩ := D.supp z
  by_contra hy
  exact h (hC0 y fun hc => hy (hCV hc))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ 2) 1 M] in
/-- Outside the chart the partition function vanishes near every point. -/
theorem eventually_zero {z y : M} (h : y ∉ D.V z) : ∀ᶠ w in 𝓝 y, D.ρ z w = 0 := by
  obtain ⟨C, hC, hCV, hC0⟩ := D.supp z
  filter_upwards [hC.isOpen_compl.mem_nhds fun hc => h (hCV hc)] with w hw using hC0 w hw

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [IsManifold (𝓡∂ 2) 1 M] in
/-- The Jacobian is zero away from the support of the partition function. -/
theorem chartJac_eq_zero {z : M} (f g : M → ℝ) (w : M) {x : Pl} (hx : x ∈ dom w)
    (h : (extChartAt (𝓡∂ 2) w).symm x ∉ D.V z) :
    chartJac w (fun y => D.ρ z y * f y) g x = 0 := by
  have h1 := chartJac_congr w (f' := fun _ => (0 : ℝ)) (f := fun y => D.ρ z y * f y) g hx (by
    filter_upwards [D.eventually_zero h] with v hv
    rw [hv, zero_mul])
  rw [h1]
  simp [chartJac, grad, det2]

/-- **The boundary orientation.** Where two charts meet at the boundary, the sign of the coordinate
change is the product of the two boundary signs. -/
theorem sign_boundary (hι : Isometry ι) {z z' : M} {u : ℝ} (h : bpt ι u ∈ D.V z)
    (h' : bpt ι u ∈ D.V z') : D.s z * sg z z' (bpt ι u) = D.s z' := by
  set y := bpt ι u with hy
  set c := sg z z' y with hc
  have hev : ∀ᶠ w in 𝓝 y, (w ∈ D.V z ∧ w ∈ D.V z') ∧ sg z z' w = c :=
    (((D.isOpen z).eventually_mem h).and ((D.isOpen z').eventually_mem h')).and
      (sg_eventually (D.sub z h) (D.sub z' h'))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set f : M → ℝ := fun w => max 0 (r - dist w y) with hf
  have hfL : Lip f := by
    refine lip_of_abs zero_le_one fun a b => ?_
    simp only [hf]
    rw [one_mul, max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show r - dist a y - (r - dist b y) = dist b y - dist a y by ring, dist_comm a b]
    exact abs_dist_sub_le b a y
  have hf0 : ∀ w ∉ Metric.ball y r, f w = 0 := fun w hw => by
    have : r - dist w y ≤ 0 := by linarith [not_lt.1 fun h3 => hw (Metric.mem_ball.2 h3)]
    simp only [hf, max_eq_left this]
  -- both charts see the same integral, up to the sign `c`
  have hred : ∀ (w : M) (g : M → ℝ), ∫ x in dom w, chartJac w f g x =
      ∫ x in pull w (Metric.ball y r), chartJac w f g x := by
    intro w g
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero isOpen_interior.nullMeasurableSet
      inter_subset_left ?_)
    have hs : ∀ᵐ x : Pl, x ∈ dom w → chartJac w f g x = 0 ∨
        (extChartAt (𝓡∂ 2) w).symm x ∈ Metric.ball y r := by
      refine Eventually.of_forall fun x hx => ?_
      by_cases hb : (extChartAt (𝓡∂ 2) w).symm x ∈ Metric.ball y r
      · exact Or.inr hb
      · left
        -- `f ≥ 0` has a minimum here
        have hc := continuousAt_extChartAt_symm'' (I := 𝓡∂ 2) (x := w) (interior_subset hx)
        have hmin : IsLocalMin (fun v => f ((extChartAt (𝓡∂ 2) w).symm v)) x := by
          refine Eventually.of_forall fun v => ?_
          simp only [hf0 _ hb]
          exact le_max_left _ _
        unfold chartJac grad
        rw [hmin.fderiv_eq_zero]
        simp [det2]
    filter_upwards [hs] with x hx hxd
    exact (hx hxd.1).resolve_right fun hb => hxd.2 ⟨hxd.1, hb⟩
  have key : ∀ g : M → ℝ, Lip g → D.s z' * circ ι f g = D.s z * (c * circ ι f g) := by
    intro g hg
    have a1 := D.stokes z f g hfL hg fun w hw => hf0 w fun hb => hw (hball w hb).1.1
    have a2 := D.stokes z' f g hfL hg fun w hw => hf0 w fun hb => hw (hball w hb).1.2
    have a3 := (integral_change z z' Metric.isOpen_ball.measurableSet
      (fun w hw => D.sub z (hball w hw).1.1) (fun w hw => D.sub z' (hball w hw).1.2)
      (f := f) (f' := fun w => c * f w) g fun w hw => by
        rw [(hball w hw).2]
        exact Eventually.of_forall fun _ => rfl).2
    simp only [chartJac_const_mul] at a3
    rw [integral_const_mul, ← hred, ← hred, a1, a2] at a3
    have hcc : c * c = 1 := sg_mul_self z z' y
    linear_combination (c : ℝ) * a3 - (D.s z' * circ ι f g) * hcc
  by_contra hne
  set d := D.s z' - D.s z * c with hd
  have hd0 : d ≠ 0 := fun h0 => hne (by linarith)
  have hconst := eq_of_circ_eq_zero hι (S := fun w => d * f w) ((lip_const d).mul hfL)
    fun g hg => by
      have h1 : circ ι (fun w => d * f w) g = d * circ ι f g := by
        unfold circ
        rw [← intervalIntegral.integral_const_mul]
        simp only [mul_assoc]
      rw [h1, hd]
      linear_combination key g hg
  have hfc : ∀ v ∈ Icc (0 : ℝ) (2 * Real.pi), f (bpt ι v) = f (bpt ι 0) := fun v hv =>
    mul_left_cancel₀ hd0 (hconst v hv)
  -- so all boundary points would coincide
  have hπ := Real.pi_pos
  obtain ⟨v, hv, hvy⟩ : ∃ v ∈ Icc (0 : ℝ) (2 * Real.pi), bpt ι v = y := by
    have := Fact.mk (show 0 < 2 * Real.pi by positivity)
    obtain ⟨v, hv, hv2⟩ :=
      (AddCircle.coe_image_Icc_eq (2 * Real.pi) 0).ge (mem_univ (u : Circle2Pi))
    exact ⟨v, by simpa using hv, congrArg ι hv2⟩
  have hfy : f y = r := by simp [hf, hr.le]
  have hall : ∀ v ∈ Icc (0 : ℝ) (2 * Real.pi), bpt ι v = y := by
    intro w hw
    have h1 : f (bpt ι w) = r := by rw [hfc w hw, ← hfc v hv, hvy, hfy]
    have h2 : r - dist (bpt ι w) y = r := by
      rcases max_choice 0 (r - dist (bpt ι w) y) with h3 | h3
      · simp only [hf, h3] at h1
        exact absurd h1 hr.ne
      · rw [← h3]
        exact h1
    exact dist_eq_zero.1 (by linarith)
  have h0 := (hall 0 ⟨le_rfl, by positivity⟩).trans (hall Real.pi ⟨hπ.le, by linarith⟩).symm
  have h1 : ((0 : ℝ) : Circle2Pi) = ((Real.pi : ℝ) : Circle2Pi) := hι.injective h0
  have h2 := circle2Pi_norm_coe_of_abs_le Real.pi (abs_of_pos hπ).le
  rw [← h1, AddCircle.coe_zero, norm_zero, abs_of_pos hπ] at h2
  exact hπ.ne h2

/-- A twisted function: one function for each chart, with the sign of the coordinate change on
overlaps, Lipschitz near every point of the chart. -/
structure _root_.TwistedStokes.Twisted (f : M → M → ℝ) : Prop where
  change : ∀ z z' y, y ∈ (extChartAt (𝓡∂ 2) z).source → y ∈ (extChartAt (𝓡∂ 2) z').source →
    f z' y = sg z z' y * f z y
  near : ∀ z, ∀ y ∈ (extChartAt (𝓡∂ 2) z).source, LipNear (f z) y

variable {f : M → M → ℝ} {g : M → ℝ}

omit [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ 2) 1 M] in
theorem lip_mul (hf : Twisted f) (z : M) : Lip fun y => D.ρ z y * f z y := by
  refine lip_of_near fun y => ?_
  by_cases hy : y ∈ D.V z
  · exact (Lip.near (D.lip z) y).mul (hf.near z y (D.sub z hy))
  · refine ⟨_, lip_const 0, ?_⟩
    filter_upwards [D.eventually_zero hy] with w hw
    rw [hw, zero_mul]

/-- The Jacobian integral of a twisted function over the set `A`. -/
noncomputable def total (f : M → M → ℝ) (g : M → ℝ) (A : Set M) : ℝ :=
  ∑ z ∈ D.t, ∫ x in pull z A, chartJac z (fun y => D.ρ z y * f z y) g x

omit [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ 2) 1 M] in
/-- **Stokes' theorem for twisted functions.** -/
theorem total_univ (hι : Isometry ι) (hf : Twisted f) (hg : Lip g) {w : M → ℝ}
    (hw : ∀ z u, bpt ι u ∈ D.V z → D.s z * f z (bpt ι u) = w (bpt ι u)) :
    D.total f g univ = circ ι w g := by
  have h1 : ∀ z, ∫ x in pull z univ, chartJac z (fun y => D.ρ z y * f z y) g x =
      D.s z * circ ι (fun y => D.ρ z y * f z y) g := fun z => by
    rw [← D.stokes z _ g (D.lip_mul hf z) hg fun y hy => by
      rw [(D.eventually_zero hy).self_of_nhds, zero_mul]]
    simp [pull]
  simp only [total, h1]
  rw [circ_sum hι D.t D.s (fun z => (D.lip_mul hf z).continuous) hg]
  unfold circ
  congr 1
  funext u
  congr 1
  calc ∑ z ∈ D.t, D.s z * (D.ρ z (bpt ι u) * f z (bpt ι u))
      = ∑ z ∈ D.t, D.ρ z (bpt ι u) * w (bpt ι u) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h : D.ρ z (bpt ι u) = 0
        · rw [h]
          ring
        · rw [← hw z u (D.mem_V h)]
          ring
    _ = w (bpt ι u) := by rw [← Finset.sum_mul, D.sum_eq, one_mul]

variable [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

theorem integrableOn_dom (hf : Twisted f) (hg : Lip g) (z : M) :
    IntegrableOn (chartJac z (fun y => D.ρ z y * f z y) g) (dom z) := by
  obtain ⟨K, hK⟩ := D.lip_mul hf z
  obtain ⟨Kg, hKg⟩ := hg
  have h := integrableOn_chartJac OrientableSurface.muH_univ_ne_top z hK hKg
    (h := fun _ => 1) continuous_const (B := 1) (by simp)
  simpa using h

theorem total_union (hf : Twisted f) (hg : Lip g) {A B : Set M} (hAB : Disjoint A B)
    (hB : MeasurableSet B) : D.total f g (A ∪ B) = D.total f g A + D.total f g B := by
  unfold total
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : pull z (A ∪ B) = pull z A ∪ pull z B := by
    simp only [pull, preimage_union, inter_union_distrib_left]
  rw [h1]
  refine setIntegral_union ?_ (measurableSet_pull z hB)
    ((D.integrableOn_dom hf hg z).mono_set inter_subset_left)
    ((D.integrableOn_dom hf hg z).mono_set inter_subset_left)
  exact (hAB.preimage _).mono inter_subset_right inter_subset_right

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem ae_differentiableAt_of_near (z : M) {h : M → ℝ}
    (hh : ∀ y ∈ (extChartAt (𝓡∂ 2) z).source, LipNear h y) :
    ∀ᵐ x : Pl, x ∈ dom z →
      DifferentiableAt ℝ (fun v => h ((extChartAt (𝓡∂ 2) z).symm v)) x := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  simp only [Classical.not_imp, mem_ofPred_eq] at hx
  obtain ⟨hxd, -⟩ := hx
  have hxt := interior_subset hxd
  obtain ⟨k, ⟨K, hK⟩, hkh⟩ := hh _ ((extChartAt (𝓡∂ 2) z).map_target hxt)
  have hc := continuousAt_extChartAt_symm'' (I := 𝓡∂ 2) (x := z) hxt
  have hev := (hc.eventually hkh.eventually_nhds)
  refine ⟨_, inter_mem_nhdsWithin _ hev, ?_⟩
  refine measure_mono_null (fun v hv => ?_) (ae_iff.1 (ae_differentiableAt_comp_symm z hK))
  simp only [Classical.not_imp, mem_inter_iff, mem_ofPred_eq] at hv ⊢
  obtain ⟨⟨hvd, hvn⟩, hv2⟩ := hv
  refine ⟨hvd, fun hd => hvn (hd.congr_of_eventuallyEq ?_)⟩
  exact (continuousAt_extChartAt_symm'' (I := 𝓡∂ 2) (x := z) (interior_subset hvd)).eventually hv2

/-- **The integral over a set in one chart.** -/
theorem total_chart (hf : Twisted f) (hg : Lip g) (z : M) {A : Set M} (hA : MeasurableSet A)
    (hAz : A ⊆ (extChartAt (𝓡∂ 2) z).source) :
    D.total f g A = ∫ x in pull z A, chartJac z (f z) g x := by
  have hsub : ∀ m w : M, ∀ x ∈ pull w A \ pull w (A ∩ D.V m),
      chartJac w (fun y => D.ρ m y * f w y) g x = 0 := fun m w x hx =>
    D.chartJac_eq_zero (f w) g w hx.1.1 fun h => hx.2 ⟨hx.1.1, hx.1.2, h⟩
  have hmono : ∀ m w : M, pull w (A ∩ D.V m) ⊆ pull w A := fun m w =>
    inter_subset_inter_right _ (preimage_mono inter_subset_left)
  have hmV : ∀ m, MeasurableSet (A ∩ D.V m) := fun m => hA.inter (D.isOpen m).measurableSet
  have hch := fun m => integral_change m z (hmV m) (fun y hy => D.sub m hy.2)
    (fun y hy => hAz hy.1) (f := fun y => D.ρ m y * f m y) (f' := fun y => D.ρ m y * f z y) g
    fun y hy => by
      filter_upwards [sg_eventually (D.sub m hy.2) (hAz hy.1),
        (isOpen_extChartAt_source (I := 𝓡∂ 2) m).mem_nhds (D.sub m hy.2),
        (isOpen_extChartAt_source (I := 𝓡∂ 2) z).mem_nhds (hAz hy.1)] with w h1 h2 h3
      rw [hf.change m z w h2 h3, h1]
      ring
  have hint : ∀ m, IntegrableOn (chartJac z (fun y => D.ρ m y * f z y) g) (pull z A) := by
    intro m
    have h1 := (hch m).1.2 ((D.integrableOn_dom hf hg m).mono_set inter_subset_left)
    exact h1.of_forall_sdiff_eq_zero (measurableSet_pull z hA) (hsub m z)
  have h1 : ∀ m, ∫ x in pull m A, chartJac m (fun y => D.ρ m y * f m y) g x =
      ∫ x in pull z A, chartJac z (fun y => D.ρ m y * f z y) g x := fun m => by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_pull m hA) (hmono m m)
      (hsub m m), setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_pull z hA)
      (hmono m z) (hsub m z), (hch m).2]
  unfold total
  rw [Finset.sum_congr rfl fun m _ => h1 m, ← integral_finsetSum _ fun m _ => hint m]
  refine setIntegral_congr_ae (measurableSet_pull z hA) ?_
  have hd : ∀ᵐ x : Pl, ∀ m ∈ D.t, x ∈ dom z → DifferentiableAt ℝ (fun v =>
      D.ρ m ((extChartAt (𝓡∂ 2) z).symm v) * f z ((extChartAt (𝓡∂ 2) z).symm v)) x :=
    (Finset.eventually_all D.t).2 fun m _ => ae_differentiableAt_of_near z fun y hy =>
      (Lip.near (D.lip m) y).mul (hf.near z y hy)
  filter_upwards [hd] with x hx hxd
  have he : (fun v => f z ((extChartAt (𝓡∂ 2) z).symm v)) = fun v => ∑ m ∈ D.t,
      D.ρ m ((extChartAt (𝓡∂ 2) z).symm v) * f z ((extChartAt (𝓡∂ 2) z).symm v) := by
    funext v
    rw [← Finset.sum_mul, D.sum_eq, one_mul]
  have hfd : fderiv ℝ (fun v => f z ((extChartAt (𝓡∂ 2) z).symm v)) x = ∑ m ∈ D.t, fderiv ℝ
      (fun v => D.ρ m ((extChartAt (𝓡∂ 2) z).symm v) * f z ((extChartAt (𝓡∂ 2) z).symm v)) x := by
    conv_lhs => rw [he]
    exact fderiv_fun_sum fun m hm => hx m hm hxd.1
  unfold chartJac grad
  rw [hfd]
  simp only [det2, _root_.sum_apply, Finset.sum_mul, Finset.sum_sub_distrib]

end StokesCover

omit [MeasurableSpace M] [BorelSpace M] in
/-- Every compact surface whose boundary is an isometric circle has a `StokesCover`. -/
theorem exists_stokesCover [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] {ι : Circle2Pi → M} (hι : Isometry ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) : Nonempty (StokesCover ι) := by
  choose V hVo hzV hVs s hs hst using exists_chart_stokes hι hbd
  obtain ⟨t, ρ, -, hρL, hρ0, hρ1, hρC, -⟩ := exists_partition hVo hzV (bpt ι 0)
  exact ⟨⟨t, ρ, V, s, hρL, hρ0, hρ1, hρC, hVo, hVs, hs, fun z f g ⟨Kf, hf⟩ ⟨Kg, hg⟩ h0 =>
    hst z f g Kf Kg hf hg h0⟩⟩

end Metric

end TwistedStokes

end
