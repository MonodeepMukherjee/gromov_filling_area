/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ChartChange
public import GromovFillingArea.GluingTools

/-!
# Stokes' theorem on a compact orientable surface

`M` is a compact orientable `C¹` Riemannian surface of finite area whose boundary is a
bi-Lipschitz circle `ι`. `global_stokes` gives a Lipschitz partition of unity `ρ` subordinate to
charts, signs `σ` of the charts and one global sign `ε` with

  `∑ z, σ z * ∫ (ρ z ∘ ψ z) * det (∇(f ∘ ψ z), ∇(g ∘ ψ z)) = ε * ∮ f dg`

for all Lipschitz `f, g : M → ℝ`.
-/

@[expose] public section

namespace GlobalStokes

open Set Filter Topology MeasureTheory TorusForm TorusCalib RiemannArea TorusAnchors
  BoundaryEdge ChartStokes SurfaceOrientation ChartChange GluingTools Bundle Manifold
open scoped NNReal ENNReal

section Circle

variable {M : Type*} [MetricSpace M] {ι : Circle2Pi → M}

theorem circ_integrable (hι : RimBiLip ι) {f g : M → ℝ} (hf : Continuous f) (hg : Lip g) :
    IntervalIntegrable (fun t => f (bpt ι t) * deriv (fun t => g (bpt ι t)) t) volume 0
      (2 * Real.pi) := by
  obtain ⟨K, hK⟩ := hg
  have hb := lipschitz_bpt hι
  have hgL : LipschitzWith (K * 1) fun t => g (bpt ι t) := hK.comp hb
  have h1 : IntervalIntegrable (deriv fun t => g (bpt ι t)) volume 0 (2 * Real.pi) := by
    refine (intervalIntegrable_const (c := ((K * 1 : ℝ≥0) : ℝ))).mono_fun
      (measurable_deriv _).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    refine (norm_deriv_le_of_lipschitz hgL).trans (le_abs_self _)
  exact h1.continuousOn_mul (hf.comp hb.continuous).continuousOn

theorem circ_sum (hι : RimBiLip ι) (t : Finset M) (c : M → ℝ) {F : M → M → ℝ} {g : M → ℝ}
    (hF : ∀ z, Continuous (F z)) (hg : Lip g) :
    ∑ z ∈ t, c z * circ ι (F z) g = circ ι (fun y => ∑ z ∈ t, c z * F z y) g := by
  unfold circ
  simp only [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun z _ => circ_integrable (f := fun y => c z * F z y)
    hι (continuous_const.mul (hF z)) hg]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  simp only [mul_assoc]

end Circle

section Metric

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The Jacobian is additive over a partition of unity in the first function. -/
theorem ae_chartJac_partition (z : M) {f : M → ℝ} (g : M → ℝ) (hf : Lip f) (t : Finset M)
    {ρ : M → M → ℝ} (hρ : ∀ m, Lip (ρ m)) (hsum : ∀ y, ∑ m ∈ t, ρ m y = 1) :
    ∀ᵐ x : Pl, x ∈ dom z →
      chartJac z f g x = ∑ m ∈ t, chartJac z (fun y => ρ m y * f y) g x := by
  have hd : ∀ᵐ x : Pl, ∀ m ∈ t, x ∈ dom z → DifferentiableAt ℝ
      (fun v => ρ m ((extChartAt (𝓡∂ 2) z).symm v) * f ((extChartAt (𝓡∂ 2) z).symm v)) x := by
    refine (Finset.eventually_all t).2 fun m _ => ?_
    obtain ⟨K, hK⟩ := (hρ m).mul hf
    exact ae_differentiableAt_comp_symm z hK
  filter_upwards [hd] with x hx hxd
  have he : (fun v => f ((extChartAt (𝓡∂ 2) z).symm v)) = fun v =>
      ∑ m ∈ t, ρ m ((extChartAt (𝓡∂ 2) z).symm v) * f ((extChartAt (𝓡∂ 2) z).symm v) := by
    funext v
    rw [← Finset.sum_mul, hsum, one_mul]
  have hfd : fderiv ℝ (fun v => f ((extChartAt (𝓡∂ 2) z).symm v)) x = ∑ m ∈ t, fderiv ℝ
      (fun v => ρ m ((extChartAt (𝓡∂ 2) z).symm v) * f ((extChartAt (𝓡∂ 2) z).symm v)) x := by
    conv_lhs => rw [he]
    exact fderiv_fun_sum fun m hm => hx m hm hxd
  unfold chartJac grad
  rw [hfd]
  simp only [det2, _root_.sum_apply, Finset.sum_mul, Finset.sum_sub_distrib]

/-- **Stokes' theorem on a compact orientable surface of finite area.** -/
theorem global_stokes (hor : IsOrientable M) (hfin : μH[2] (univ : Set M) ≠ ⊤)
    {ι : Circle2Pi → M} (hι : RimBiLip ι) (hbd : (𝓡∂ 2).boundary M = range ι) :
    ∃ (t : Finset M) (ρ : M → M → ℝ) (σ : M → ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ z, σ z = 1 ∨ σ z = -1) ∧ (∀ z, Lip (ρ z)) ∧ (∀ z y, 0 ≤ ρ z y) ∧
      (∀ y, ∑ z ∈ t, ρ z y = 1) ∧ ∀ f g : M → ℝ, Lip f → Lip g →
        ∑ z ∈ t, σ z * ∫ x in dom z, ρ z ((extChartAt (𝓡∂ 2) z).symm x) * chartJac z f g x =
          ε * circ ι f g := by
  obtain ⟨σ, W, hσ⟩ := exists_chart_signs hor
  choose V hVo hzV hVs s hs hst using exists_chart_stokes hι hbd
  obtain ⟨t, ρ, hx₀, hρL, hρ0, hρ1, hρC, hρx⟩ := exists_partition (U := fun z => V z ∩ W z)
    (fun z => (hVo z).inter (hσ z).2.1) (fun z => ⟨hzV z, (hσ z).2.2.1⟩) (bpt ι 0)
  choose B _ hB using fun z => bounded_of_continuous (hρL z).continuous
  have hoffW : ∀ z, ∀ y ∉ W z, ρ z y = 0 := fun z y hy => by
    obtain ⟨C, -, hCU, hC0⟩ := hρC z
    exact hC0 y fun h => hy (hCU h).2
  have hoffV : ∀ z, ∀ y ∉ V z, ρ z y = 0 := fun z y hy => by
    obtain ⟨C, -, hCU, hC0⟩ := hρC z
    exact hC0 y fun h => hy (hCU h).1
  set S : M → ℝ := fun y => ∑ m ∈ t, σ m * s m * ρ m y with hS
  have hSL : Lip S := lip_sum t fun m _ => (lip_const _).mul (hρL m)
  -- the glued integral, before the weight is known
  have key : ∀ f g : M → ℝ, Lip f → Lip g →
      ∑ z ∈ t, σ z * ∫ x in dom z, ρ z ((extChartAt (𝓡∂ 2) z).symm x) * chartJac z f g x =
        circ ι (fun y => S y * f y) g := by
    intro f g hf hg
    obtain ⟨Kg, hKg⟩ := id hg
    have hρf : ∀ m, Lip fun y => ρ m y * f y := fun m => (hρL m).mul hf
    have hint : ∀ l m z : M, IntegrableOn (fun x => ρ l ((extChartAt (𝓡∂ 2) z).symm x) *
        chartJac z (fun y => ρ m y * f y) g x) (dom z) := fun l m z => by
      obtain ⟨K, hK⟩ := hρf m
      exact integrableOn_chartJac hfin z hK hKg (hρL l).continuous (hB l)
    have h1 : ∀ l, σ l * ∫ x in dom l, ρ l ((extChartAt (𝓡∂ 2) l).symm x) * chartJac l f g x =
        ∑ m ∈ t, σ m * ∫ x in dom m, ρ l ((extChartAt (𝓡∂ 2) m).symm x) *
          chartJac m (fun y => ρ m y * f y) g x := by
      intro l
      have h2 : ∫ x in dom l, ρ l ((extChartAt (𝓡∂ 2) l).symm x) * chartJac l f g x =
          ∫ x in dom l, ∑ m ∈ t, ρ l ((extChartAt (𝓡∂ 2) l).symm x) *
            chartJac l (fun y => ρ m y * f y) g x := by
        refine setIntegral_congr_ae isOpen_interior.measurableSet ?_
        filter_upwards [ae_chartJac_partition l g hf t hρL hρ1] with x hx hxd
        rw [hx hxd, Finset.mul_sum]
      rw [h2, integral_finsetSum _ fun m _ => hint l m l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      obtain ⟨C, hC, hCU, hC0⟩ := hρC m
      exact signed_integral_change hσ l m g (hoffW l) hC (fun y hy => (hCU hy).2)
        fun y hy => by rw [hC0 y hy, zero_mul]
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_comm]
    have h3 : ∀ m, ∑ l ∈ t, σ m * ∫ x in dom m, ρ l ((extChartAt (𝓡∂ 2) m).symm x) *
        chartJac m (fun y => ρ m y * f y) g x =
        (σ m * s m) * circ ι (fun y => ρ m y * f y) g := by
      intro m
      rw [← Finset.mul_sum, ← integral_finsetSum _ fun l _ => hint l m m, mul_assoc]
      congr 1
      simp only [← Finset.sum_mul, hρ1, one_mul]
      obtain ⟨K, hK⟩ := hρf m
      exact hst m _ g K Kg hK hKg fun y hy => by rw [hoffV m y hy, zero_mul]
    rw [Finset.sum_congr rfl fun m _ => h3 m,
      circ_sum hι t (fun m => σ m * s m) (fun m => (hρf m).continuous) hg]
    congr 1
    funext y
    simp only [hS, Finset.sum_mul, mul_assoc]
  -- the weight is constant
  have hconst := eq_of_circ_eq_zero hι hSL fun g hg => by
    have h := key (fun _ => 1) g (lip_const 1) hg
    simp only [mul_one] at h
    rw [← h]
    refine Finset.sum_eq_zero fun z _ => ?_
    have h0 : ∀ x, chartJac z (fun _ => 1) g x = 0 := fun x => by
      simp [chartJac, grad, det2]
    simp only [h0, mul_zero, integral_zero]
  have hSx : S (bpt ι 0) = σ (bpt ι 0) * s (bpt ι 0) := by
    have h1 : ρ (bpt ι 0) (bpt ι 0) = 1 := by
      rw [← hρ1 (bpt ι 0)]
      exact (Finset.sum_eq_single_of_mem _ hx₀ fun m _ hm => hρx m hm).symm
    simp only [hS]
    rw [Finset.sum_eq_single_of_mem _ hx₀ fun m _ hm => by rw [hρx m hm, mul_zero], h1, mul_one]
  refine ⟨t, ρ, σ, S (bpt ι 0), ?_, fun z => (hσ z).1, hρL, hρ0, hρ1, fun f g hf hg => ?_⟩
  · rw [hSx]
    rcases (hσ (bpt ι 0)).1 with h | h <;> rcases hs (bpt ι 0) with h' | h' <;> simp [h, h']
  · rw [key f g hf hg]
    unfold circ
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by positivity)] at hu
    simp only [hconst u hu, mul_assoc]

end Metric

end GlobalStokes
