/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CapProfile
public import GromovFillingArea.TorusBound
public import GromovFillingArea.RiemannianArea

/-!
# Filling the rim of a spherical cap by surfaces of any genus

`M` is a compact oriented Riemannian surface of any genus. Its boundary is a circle whose points
are at least as far apart in `M` as the corresponding points on the rim of the geodesic cap of
radius `ρ` in the unit sphere.

* `three_function_bound`: for three `1`-Lipschitz functions the boundary integral of
  `f₀ df₁ + f₁ df₂ + f₂ df₀` is at most `3 √3 / 2` times the area.
* `riemannianArea_ge`: the area of `M` is at least `π (s + s³ / 8)²`, where `s = sin ρ`.
* `riemannianArea_ge_cap`: so it is at least the area `2π (1 - cos ρ)` of the cap, minus
  `(47 / 64) π sin⁶ ρ`. A surface with handles saves at most this much.

For `ρ = π / 2` the cap is the hemisphere, and Gromov's conjecture says that nothing is saved.
-/

@[expose] public section

namespace CapFilling

open Set Filter Topology MeasureTheory TorusForm TorusCalib RiemannArea TorusAnchors BoundaryEdge
  ChartStokes SurfaceOrientation ChartChange GluingTools GlobalStokes Bundle Manifold RiemannGrad
  RiemannNormal RiemannChart RiemannianArea
open scoped NNReal ENNReal

/-- The cyclic sum of the determinants of three plane vectors of length at most `1`. -/
theorem abs_cyclic_le {a b c a' b' c' : ℝ} (ha : a ^ 2 + a' ^ 2 ≤ 1) (hb : b ^ 2 + b' ^ 2 ≤ 1)
    (hc : c ^ 2 + c' ^ 2 ≤ 1) :
    |(a * b' - a' * b) + (b * c' - b' * c) + (c * a' - c' * a)| ≤ 3 * √3 / 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √3 := by positivity
  set T := (a * b' - a' * b) + (b * c' - b' * c) + (c * a' - c' * a) with hT
  have hsum := sq_nonneg (a + b + c)
  have hsum' := sq_nonneg (a' + b' + c')
  have e : 2 * T = (2 * a - b - c) * (b' - c') - (2 * a' - b' - c') * (b - c) := by
    rw [hT]
    ring
  have key : ∀ ε : ℝ, ε ^ 2 = 1 → ε * (√3 * T) ≤ 9 / 2 := by
    intro ε hε
    have k1 := sq_nonneg ((2 * a - b - c) - ε * √3 * (b' - c'))
    have k2 := sq_nonneg ((2 * a' - b' - c') + ε * √3 * (b - c))
    have k3 : (ε * √3) ^ 2 = 3 := by rw [mul_pow, hε, h3, one_mul]
    have k4 : ((2 * a - b - c) - ε * √3 * (b' - c')) ^ 2 +
        ((2 * a' - b' - c') + ε * √3 * (b - c)) ^ 2 =
        (2 * a - b - c) ^ 2 + (2 * a' - b' - c') ^ 2 +
          (ε * √3) ^ 2 * ((b - c) ^ 2 + (b' - c') ^ 2) - 4 * (ε * (√3 * T)) := by
      linear_combination (2 * ε * √3) * e
    rw [k3] at k4
    nlinarith
  have k1 := key 1 (by norm_num)
  have k2 := key (-1) (by norm_num)
  rw [abs_le]
  constructor <;> nlinarith

section Metric

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

/-- The cyclic sum of the Jacobians of three functions in the chart at `z`. -/
noncomputable def cyc (z : M) (f g h : M → ℝ) (x : Pl) : ℝ :=
  chartJac z f g x + chartJac z g h x + chartJac z h f x

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The pointwise bound**: the cyclic sum is at most `3 √3 / 2` times the area density. -/
theorem ae_abs_cyc_le (z : M) {f g h : M → ℝ} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g)
    (hh : LipschitzWith 1 h) :
    ∀ᵐ x : Pl, x ∈ dom z → |cyc z f g h x| ≤
      3 * √3 / 2 * areaDens z ((extChartAt (𝓡∂ 2) z).symm x) := by
  filter_upwards [ae_differentiableAt_comp_symm z hf, ae_differentiableAt_comp_symm z hg,
    ae_differentiableAt_comp_symm z hh] with x h1 h2 h3 hx
  have hxn := mem_interior_iff_mem_nhds.1 hx
  set y := (extChartAt (𝓡∂ 2) z).symm x with hy
  have hsrc : y ∈ (chartAt (EuclideanHalfSpace 2) z).source := by
    rw [← extChartAt_source (𝓡∂ 2)]
    exact (extChartAt (𝓡∂ 2) z).map_target (interior_subset hx)
  have hlin : ∀ k : M → ℝ, LipschitzWith 1 k →
      DifferentiableAt ℝ (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x →
      (A0 z y 0 0 * (grad (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x).1 +
          A0 z y 1 0 * (grad (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x).2) ^ 2 +
        (A0 z y 0 1 * (grad (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x).1 +
          A0 z y 1 1 * (grad (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x).2) ^ 2 ≤
        (1 : ℝ) ^ 2 := by
    intro k hk hd
    refine normalized_grad_le (transf_A0_gram z hsrc) fun w => ?_
    have h := abs_fderiv_comp_symm_le z hxn hk hd (WithLp.toLp 2 w)
    have he : fderiv ℝ (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x (WithLp.toLp 2 w) =
        w 0 * (grad (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x).1 +
        w 1 * (grad (fun v => k ((extChartAt (𝓡∂ 2) z).symm v)) x).2 := by
      conv_lhs => rw [vec_eq_sum (WithLp.toLp 2 w), map_sum]
      simp [Fin.sum_univ_two, grad]
    rw [he] at h
    exact h
  have a1 := hlin f hf (h1 hx)
  have a2 := hlin g hg (h2 hx)
  have a3 := hlin h hh (h3 hx)
  rw [one_pow] at a1 a2 a3
  have hdet := det_A0_mul_areaDens z hsrc
  have hDpos := areaDens_pos z hsrc
  have hb := abs_cyclic_le a1 a2 a3
  unfold cyc chartJac
  set P := grad (fun v => f ((extChartAt (𝓡∂ 2) z).symm v)) x
  set Q := grad (fun v => g ((extChartAt (𝓡∂ 2) z).symm v)) x
  set R := grad (fun v => h ((extChartAt (𝓡∂ 2) z).symm v)) x
  set A := A0 z y
  set D := areaDens z y
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb hDpos.le)
  rw [← abs_of_pos hDpos, ← abs_mul]
  congr 1
  simp only [det2]
  linear_combination (-(P.1 * Q.2 - P.2 * Q.1 + (Q.1 * R.2 - Q.2 * R.1) +
    (R.1 * P.2 - R.2 * P.1))) * hdet

variable [CompactSpace M] {ι : Circle2Pi → M}

/-- **Three `1`-Lipschitz functions bound the area from below**, for every genus. -/
theorem three_function_bound (hor : IsOrientable M) (hι : RimBiLip ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) {f g h : M → ℝ} (hf : LipschitzWith 1 f)
    (hg : LipschitzWith 1 g) (hh : LipschitzWith 1 h) :
    ENNReal.ofReal |circ ι f g + circ ι g h + circ ι h f| ≤
      ENNReal.ofReal (3 * √3 / 2) * riemannianArea M := by
  have hc0 : (0 : ℝ) < 3 * √3 / 2 := by positivity
  rw [riemannianArea_eq]
  rcases eq_or_ne (μH[2] (univ : Set M)) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne']
    exact le_top
  obtain ⟨t, ρ, σ, ε, hε, hσ, hρL, hρ0, hρ1, hst⟩ := global_stokes hor hfin hι hbd
  have hint : ∀ z, ∀ {k l : M → ℝ}, LipschitzWith 1 k → LipschitzWith 1 l →
      IntegrableOn (fun x => ρ z ((extChartAt (𝓡∂ 2) z).symm x) * chartJac z k l x) (dom z) := by
    intro z k l hk hl
    obtain ⟨B, -, hB⟩ := bounded_of_continuous (hρL z).continuous
    exact integrableOn_chartJac hfin z hk hl (hρL z).continuous hB
  have htotal : ∑ z ∈ t, σ z * ∫ x in dom z, ρ z ((extChartAt (𝓡∂ 2) z).symm x) *
      cyc z f g h x = ε * (circ ι f g + circ ι g h + circ ι h f) := by
    rw [mul_add, mul_add, ← hst f g ⟨1, hf⟩ ⟨1, hg⟩, ← hst g h ⟨1, hg⟩ ⟨1, hh⟩,
      ← hst h f ⟨1, hh⟩ ⟨1, hf⟩, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_add, ← mul_add, ← integral_add (hint z hf hg) (hint z hg hh),
      ← integral_add (f := fun x => ρ z ((extChartAt (𝓡∂ 2) z).symm x) * chartJac z f g x +
        ρ z ((extChartAt (𝓡∂ 2) z).symm x) * chartJac z g h x)
        ((hint z hf hg).add (hint z hg hh)) (hint z hh hf)]
    simp only [cyc, mul_add]
  have hchart : ∀ z, ENNReal.ofReal
      |σ z * ∫ x in dom z, ρ z ((extChartAt (𝓡∂ 2) z).symm x) * cyc z f g h x| ≤
        ENNReal.ofReal (3 * √3 / 2) * (ENNReal.ofReal (Real.pi / 4) *
          ∫⁻ y, ENNReal.ofReal (ρ z y) ∂(μH[2] : Measure M)) := by
    intro z
    have h1 : |σ z| = 1 := by rcases hσ z with h | h <;> simp [h]
    rw [abs_mul, h1, one_mul, ← Real.norm_eq_abs, ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    refine le_trans ?_ (mul_le_mul_right (TorusBound.lintegral_weight_le z (hρL z).continuous) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_iff' isOpen_interior.measurableSet).2 ?_)
    filter_upwards [ae_abs_cyc_le z hf hg hh] with x hx hxd
    have h2 := hx hxd
    rw [← ofReal_norm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ0 _ _),
      ← ENNReal.ofReal_mul (hρ0 _ _), ← ENNReal.ofReal_mul hc0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ ρ z ((extChartAt (𝓡∂ 2) z).symm x) *
          (3 * √3 / 2 * areaDens z ((extChartAt (𝓡∂ 2) z).symm x)) :=
            mul_le_mul_of_nonneg_left h2 (hρ0 _ _)
      _ = _ := by ring
  have hsum : ∑ z ∈ t, ∫⁻ y, ENNReal.ofReal (ρ z y) ∂(μH[2] : Measure M) =
      μH[2] (univ : Set M) := by
    rw [← lintegral_finsetSum _ fun z _ => (hρL z).continuous.measurable.ennreal_ofReal]
    have h1 : ∀ y, ∑ z ∈ t, ENNReal.ofReal (ρ z y) = 1 := fun y => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => hρ0 z y, hρ1, ENNReal.ofReal_one]
    simp only [h1, lintegral_one]
  have h1 : |circ ι f g + circ ι g h + circ ι h f| ≤ ∑ z ∈ t,
      |σ z * ∫ x in dom z, ρ z ((extChartAt (𝓡∂ 2) z).symm x) * cyc z f g h x| := by
    refine le_trans (le_of_eq ?_) (Finset.abs_sum_le_sum_abs _ _)
    rw [htotal, abs_mul, show |ε| = 1 by rcases hε with h | h <;> simp [h], one_mul]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun z _ => abs_nonneg _, ← hsum, Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => hchart z

end Metric

section Rim

variable {M : Type*} [MetricSpace M] {ι : Circle2Pi → M} {s : ℝ}

/-- The points of the rim `ι` are at least as far apart as on the rim of the cap with
`sin ρ = s`, and the rim is not longer than the circle of length `2π`. -/
structure IsCapRim (s : ℝ) (ι : Circle2Pi → M) : Prop where
  /-- The rim has length at most `2π`. -/
  le_dist : ∀ a b, dist (ι a) (ι b) ≤ dist a b
  /-- There are no shortcuts, compared with the cap. -/
  cap_le : ∀ a b, 2 * Real.arcsin (s * Real.sin (dist a b / 2)) ≤ dist (ι a) (ι b)

theorem IsCapRim.rimBiLip (hs0 : 0 < s) (hs1 : s ≤ 1) (h : IsCapRim s ι) : RimBiLip ι := by
  refine ⟨h.le_dist, Real.toNNReal (Real.pi / (2 * s)), fun a b => ?_⟩
  have hπ := Real.pi_pos
  rw [Real.coe_toNNReal _ (by positivity)]
  have hle : dist a b ≤ Real.pi := by
    rw [dist_eq_norm]
    refine (AddCircle.norm_le_half_period _ (by positivity)).trans_eq ?_
    rw [abs_of_pos (by positivity)]
    ring
  have h1 := Real.mul_le_sin (x := dist a b / 2) (by positivity) (by linarith)
  have h0 : 0 ≤ Real.sin (dist a b / 2) := le_trans (by positivity) h1
  have h2 : s * Real.sin (dist a b / 2) ≤ Real.arcsin (s * Real.sin (dist a b / 2)) := by
    have h3 := Real.sin_le_one (dist a b / 2)
    have h4 : 0 ≤ s * Real.sin (dist a b / 2) := by positivity
    have h5 : s * Real.sin (dist a b / 2) ≤ 1 := by nlinarith
    calc _ = Real.sin (Real.arcsin (s * Real.sin (dist a b / 2))) :=
          (Real.sin_arcsin (by linarith) h5).symm
      _ ≤ _ := Real.sin_le (Real.arcsin_nonneg.2 h4)
  have h6 := h.cap_le a b
  have h7 : 2 * s * dist a b / Real.pi ≤ dist (ι a) (ι b) := by
    refine le_trans ?_ h6
    calc 2 * s * dist a b / Real.pi = 2 * (s * (2 / Real.pi * (dist a b / 2))) := by ring
      _ ≤ 2 * (s * Real.sin (dist a b / 2)) := by gcongr
      _ ≤ _ := by linarith
  calc dist a b = Real.pi / (2 * s) * (2 * s * dist a b / Real.pi) := by field_simp
    _ ≤ _ := by gcongr

/-- The rotated boundary function extends to a `1`-Lipschitz function on the surface. -/
theorem IsCapRim.exists_extension (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h : IsCapRim s ι) (φ : ℝ) :
    ∃ f : M → ℝ, LipschitzWith 1 f ∧ ∀ t, f (bpt ι t) = profile s (t - φ) := by
  have hL : ∀ a b, |profile s (a - φ) - profile s (b - φ)| ≤ dist (bpt ι a) (bpt ι b) := by
    intro a b
    refine (abs_profile_sub_le hs0 hs1 _ _).trans ?_
    rw [show a - φ - (b - φ) = a - b by ring, ← sin_half_dist]
    exact h.cap_le _ _
  have hfac : Function.FactorsThrough (fun t => profile s (t - φ)) (bpt ι) := by
    intro a b hab
    have := hL a b
    rw [hab, dist_self] at this
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
  set F : M → ℝ := Function.extend (bpt ι) (fun t => profile s (t - φ)) 0 with hF
  have hFt : ∀ t, F (bpt ι t) = profile s (t - φ) := fun t => hfac.extend_apply 0 t
  have hFL : LipschitzOnWith 1 F (range (bpt ι)) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [hFt, hFt, Real.dist_eq, NNReal.coe_one, one_mul]
    exact hL a b
  obtain ⟨f, hf, hfe⟩ := hFL.extend_real
  exact ⟨f, hf, fun t => by rw [← hfe (mem_range_self t), hFt]⟩

theorem hasDerivAt_profile (s t : ℝ) :
    HasDerivAt (profile s)
      (-((s + s ^ 3 / 8) * Real.sin t) - s ^ 3 / 8 * Real.sin (3 * t)) t := by
  have h1 := (Real.hasDerivAt_cos t).const_mul (s + s ^ 3 / 8)
  have h2 := (((hasDerivAt_id t).const_mul 3).cos).const_mul (s ^ 3 / 24)
  have h3 : profile s = fun t => (s + s ^ 3 / 8) * Real.cos t + s ^ 3 / 24 * Real.cos (3 * t) :=
    funext (profile_eq s)
  rw [h3]
  refine (h1.add h2).congr_deriv ?_
  simp only [id]
  ring

omit [MetricSpace M] in
/-- The boundary integral of two rotated copies. -/
theorem circ_profile {f g : M → ℝ} {φ ψ : ℝ} (hf : ∀ t, f (bpt ι t) = profile s (t - φ))
    (hg : ∀ t, g (bpt ι t) = profile s (t - ψ)) :
    circ ι f g = ∫ t in (0 : ℝ)..2 * Real.pi, profile s (t - φ) *
      (-((s + s ^ 3 / 8) * Real.sin (t - ψ)) - s ^ 3 / 8 * Real.sin (3 * (t - ψ))) := by
  unfold circ
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [hf, hg]
  rw [((hasDerivAt_profile s (t - ψ)).comp_sub_const t ψ).deriv]

omit [MetricSpace M] in
/-- **The rim value**: the three rotated copies see the first Fourier mode only. -/
theorem circ_total {f g h : M → ℝ} (hf : ∀ t, f (bpt ι t) = profile s (t - 0))
    (hg : ∀ t, g (bpt ι t) = profile s (t - 2 * Real.pi / 3))
    (hh : ∀ t, h (bpt ι t) = profile s (t - 4 * Real.pi / 3)) :
    circ ι f g + circ ι g h + circ ι h f =
      3 * √3 / 2 * (Real.pi * (s + s ^ 3 / 8) ^ 2) := by
  have hc : ∀ φ ψ : ℝ, IntervalIntegrable (fun t => profile s (t - φ) *
      (-((s + s ^ 3 / 8) * Real.sin (t - ψ)) - s ^ 3 / 8 * Real.sin (3 * (t - ψ))))
      volume 0 (2 * Real.pi) := fun φ ψ => by
    refine Continuous.intervalIntegrable ?_ _ _
    unfold profile
    fun_prop
  rw [circ_profile hf hg, circ_profile hg hh, circ_profile hh hf,
    ← intervalIntegral.integral_add (hc _ _) (hc _ _),
    ← intervalIntegral.integral_add ((hc _ _).add (hc _ _)) (hc _ _)]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have c1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have s1 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have c2 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
    ring
  have s2 : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have t1 : ∀ t : ℝ, Real.cos (3 * (t - 2 * Real.pi / 3)) = Real.cos (3 * t) := fun t => by
    rw [show 3 * (t - 2 * Real.pi / 3) = 3 * t - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  have t2 : ∀ t : ℝ, Real.cos (3 * (t - 4 * Real.pi / 3)) = Real.cos (3 * t) := fun t => by
    rw [show 3 * (t - 4 * Real.pi / 3) = 3 * t - 2 * Real.pi - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, Real.cos_sub_two_pi]
  have u1 : ∀ t : ℝ, Real.sin (3 * (t - 2 * Real.pi / 3)) = Real.sin (3 * t) := fun t => by
    rw [show 3 * (t - 2 * Real.pi / 3) = 3 * t - 2 * Real.pi by ring, Real.sin_sub_two_pi]
  have u2 : ∀ t : ℝ, Real.sin (3 * (t - 4 * Real.pi / 3)) = Real.sin (3 * t) := fun t => by
    rw [show 3 * (t - 4 * Real.pi / 3) = 3 * t - 2 * Real.pi - 2 * Real.pi by ring,
      Real.sin_sub_two_pi, Real.sin_sub_two_pi]
  set A := s + s ^ 3 / 8 with hA
  have hF : ∀ t, HasDerivAt (fun t : ℝ => 3 * √3 / 4 * A ^ 2 * t +
      3 * (s ^ 3 / 24) ^ 2 / 2 * Real.cos (3 * t) ^ 2)
      (3 * √3 / 4 * A ^ 2 - 9 * (s ^ 3 / 24) ^ 2 * (Real.cos (3 * t) * Real.sin (3 * t))) t := by
    intro t
    have k1 := (hasDerivAt_id t).const_mul (3 * √3 / 4 * A ^ 2)
    have k2 := ((((hasDerivAt_id t).const_mul 3).cos).pow 2).const_mul
      (3 * (s ^ 3 / 24) ^ 2 / 2)
    refine (k1.add k2).congr_deriv ?_
    simp only [id]
    push_cast
    ring
  rw [intervalIntegral.integral_congr (g := fun t => 3 * √3 / 4 * A ^ 2 -
    9 * (s ^ 3 / 24) ^ 2 * (Real.cos (3 * t) * Real.sin (3 * t))) fun t _ => ?_]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [show 3 * (2 * Real.pi) = ((3 : ℕ) : ℝ) * (2 * Real.pi) by norm_num,
      Real.cos_nat_mul_two_pi, mul_zero, mul_zero, Real.cos_zero]
    ring
  · simp only [profile_eq, sub_zero, t1, t2, u1, u2, Real.cos_sub, Real.sin_sub, c1, c2, s1, s2,
      ← hA]
    linear_combination (3 * √3 / 4 * A ^ 2) * Real.sin_sq_add_cos_sq t -
      A ^ 2 / 4 * Real.cos t * Real.sin t * h3

end Rim

section Surface

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] {ι : Circle2Pi → M} {s ρ : ℝ}

/-- **Filling the rim of a cap, any genus.** The area is at least `π (s + s³ / 8)²`. -/
theorem riemannianArea_ge (hor : IsOrientable M) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hrim : IsCapRim s ι) (hbd : (𝓡∂ 2).boundary M = range ι) :
    ENNReal.ofReal (Real.pi * (s + s ^ 3 / 8) ^ 2) ≤ riemannianArea M := by
  obtain ⟨f, hf, hft⟩ := hrim.exists_extension hs0.le hs1 0
  obtain ⟨g, hg, hgt⟩ := hrim.exists_extension hs0.le hs1 (2 * Real.pi / 3)
  obtain ⟨h, hh, hht⟩ := hrim.exists_extension hs0.le hs1 (4 * Real.pi / 3)
  have hc0 : (0 : ℝ) < 3 * √3 / 2 := by positivity
  have hπ := Real.pi_pos
  have key := three_function_bound hor (hrim.rimBiLip hs0 hs1) hbd hf hg hh
  rw [circ_total hft hgt hht, abs_of_nonneg (by positivity), ENNReal.ofReal_mul hc0.le] at key
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top).1 key

/-- **Handles save at most `(47 / 64) π sin⁶ ρ`** against the cap of radius `ρ`, for every
genus. -/
theorem riemannianArea_ge_cap (hor : IsOrientable M) (h0 : 0 < ρ) (h1 : ρ ≤ Real.pi / 2)
    (hrim : IsCapRim (Real.sin ρ) ι) (hbd : (𝓡∂ 2).boundary M = range ι) :
    ENNReal.ofReal (2 * Real.pi * (1 - Real.cos ρ) - 47 / 64 * Real.pi * Real.sin ρ ^ 6) ≤
      riemannianArea M :=
  (ENNReal.ofReal_le_ofReal (cap_area_sub_le h0.le h1)).trans
    (riemannianArea_ge hor (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))
      (Real.sin_le_one ρ) hrim hbd)

end Surface

end CapFilling
