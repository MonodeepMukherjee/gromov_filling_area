/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.DiamondAreaBound
public import GromovFillingArea.SphericalFilling
public import Mathlib.Topology.TietzeExtension

/-!
# Filling bounds that survive a change of metric

Three facts in the spirit of Gromov's *Metric structures for Riemannian and non-Riemannian
spaces*. `M` is any compact metric space, so nothing here assumes a Riemannian metric.

* `eight_le_sq_mul_muH_of_sphere_map` (dilatation): a filling of any genus with a `K`-Lipschitz map
  to a round sphere that wraps the rim round a great circle has `8 ≤ K² μH[2](M)`.
* `mem_range_of_segments` (stable covering): a map to the plane keeps covering a point `q` as long
  as the straight homotopy that corrects its values on the rim avoids `q`.
* `rim_defect_bound`: if the rim is only isometric up to an additive error `ε`, then
  `(π - 2 ε)² / 2 ≤ μH[2](M)`. For `ε = 0` this is the universal bound `π² / 2`.
* `sum_volume_le_muH`: areas of plane sets covered by disjoint pieces of `M` add up.
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace MetricStructures

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-! ### Dilatation -/

/-- **Dilatation bound, every genus.** -/
theorem eight_le_sq_mul_muH_of_sphere_map {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F : IsometricFilling M) {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1)
    (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0) {f : M → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hS : ∀ x, ‖f x‖ = 1)
    (hbd : ∀ t : ℝ, f (F.ι (t : Circle2Pi)) = Real.cos t • e₁ + Real.sin t • e₂) :
    (8 : ℝ≥0∞) ≤ (K : ℝ≥0∞) ^ 2 * μH[2] (univ : Set M) := by
  have hL : LipschitzWith K fun x => SphericalFilling.fold e₁ e₂ (f x) := by
    have h' := (SphericalFilling.lipschitzWith_fold h₁ h₂ h).comp hf
    rwa [one_mul] at h'
  calc (8 : ℝ≥0∞) ≤ μH[2] (SphericalFilling.stereo '' ball 0 1) :=
        SphericalFilling.eight_le_muH_stereo
    _ ≤ μH[2] ((fun x => SphericalFilling.fold e₁ e₂ (f x)) '' univ) :=
        measure_mono (SphericalFilling.hemisphere_covered F h₁ h₂ h hf.continuous hS hbd)
    _ ≤ (K : ℝ≥0∞) ^ 2 * μH[2] (univ : Set M) := by
        simpa using hL.hausdorffMeasure_image_le (d := 2) (by norm_num) univ

/-! ### Stable covering -/

/-- The diamond curve `y ↦ (d(y, 0), d(y, π/2))`. -/
def rimCurve (y : Circle2Pi) : Fin 2 → ℝ :=
  ![dist y 0, dist y ((Real.pi / 2 : ℝ) : Circle2Pi)]

theorem continuous_rimCurve : Continuous rimCurve := by
  refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact continuous_id.dist continuous_const
  · exact continuous_id.dist continuous_const

theorem diamondGauge_rimCurve (y : Circle2Pi) : diamondGauge (rimCurve y) = Real.pi / 2 := by
  have := quarterCircle_boundary_diamond y
  rw [dist_comm (0 : Circle2Pi) y, dist_comm ((Real.pi / 2 : ℝ) : Circle2Pi) y] at this
  exact this

/-- The diamond curve, straightened to a round circle, is a homeomorphism. -/
theorem exists_rimHomeo : ∃ e : Circle2Pi ≃ₜ sphere (0 : ℂ) (Real.pi / 2),
    ∀ y, (e y : ℂ) = diamondToComplex (rimCurve y) := by
  have hF := fun y => quarterPairMap_boundary_apply Hemisphere.hemiIsometricFilling y
  have hg_cont : Continuous fun y : Circle2Pi => (⟨diamondToComplex (rimCurve y), by
      rw [mem_sphere_zero_iff_norm, norm_diamondToComplex, diamondGauge_rimCurve]⟩ :
      sphere (0 : ℂ) (Real.pi / 2)) :=
    (continuous_diamondToComplex.comp continuous_rimCurve).subtype_mk _
  have hg_bij : Function.Bijective fun y : Circle2Pi => (⟨diamondToComplex (rimCurve y), by
      rw [mem_sphere_zero_iff_norm, norm_diamondToComplex, diamondGauge_rimCurve]⟩ :
      sphere (0 : ℂ) (Real.pi / 2)) := by
    refine ⟨fun a b h => ?_, ?_⟩
    · have h' := diamondToComplex_injective (congrArg Subtype.val h)
      refine quarterPairMap_boundary_injective Hemisphere.hemiIsometricFilling ?_
      simp only [hF]
      exact h'
    · rintro ⟨w, hw⟩
      obtain ⟨y, hy⟩ :=
        diamondToComplex_boundary_surjective Hemisphere.hemiIsometricFilling hw
      rw [hF] at hy
      exact ⟨y, Subtype.ext hy⟩
  exact ⟨hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hg_bij), fun _ => rfl⟩

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A map that agrees with the diamond curve on the rim covers the open diamond. -/
theorem mem_range_of_rim_eq {ι : Circle2Pi → M}
    (hr : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ y, r (ι y) = y)
    {G : M → Fin 2 → ℝ} (hG : Continuous G) (hb : ∀ y, G (ι y) = rimCurve y)
    {q : Fin 2 → ℝ} (hq : diamondGauge q < Real.pi / 2) : q ∈ range G := by
  by_contra hmiss
  obtain ⟨e, he⟩ := exists_rimHomeo
  have hR : 0 < Real.pi / 2 := by positivity
  have hlt : ‖diamondToComplex q‖ < Real.pi / 2 := by rwa [norm_diamondToComplex]
  have hne : ∀ x, diamondToComplex (G x) ≠ diamondToComplex q := fun x hx =>
    hmiss ⟨x, diamondToComplex_injective hx⟩
  have hrc : Continuous fun x =>
      radialProj (diamondToComplex q) (Real.pi / 2) (diamondToComplex (G x)) :=
    (radialProj_continuousOn _ _).comp_continuous (continuous_diamondToComplex.comp hG) hne
  refine hr ⟨fun x => e.symm ⟨_, radialProj_mem_sphere hR hlt (hne x)⟩,
    e.symm.continuous.comp (hrc.subtype_mk _), fun y => ?_⟩
  have hmem : diamondToComplex (G (ι y)) ∈ sphere (0 : ℂ) (Real.pi / 2) := by
    rw [hb, ← he]
    exact (e y).2
  rw [Homeomorph.symm_apply_eq]
  refine Subtype.ext ?_
  change radialProj _ _ _ = _
  rw [radialProj_eq_self_of_mem_sphere hR hlt hmem, hb, he]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Stable covering.** `G` need not follow the diamond curve on the rim. If no segment from
`G (ι y)` to the curve point of `y` meets `q`, and `q` is inside the diamond, `G` covers `q`. -/
theorem mem_range_of_segments {ι : Circle2Pi → M} (hι : Continuous ι)
    (hinj : Function.Injective ι)
    (hr : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ y, r (ι y) = y)
    {G : M → Fin 2 → ℝ} (hG : Continuous G) {q : Fin 2 → ℝ}
    (hq : diamondGauge q < Real.pi / 2)
    (hseg : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, G (ι y) + t • (rimCurve y - G (ι y)) ≠ q) :
    q ∈ range G := by
  have hemb : Topology.IsClosedEmbedding ι := hι.isClosedEmbedding hinj
  obtain ⟨κ, hκ⟩ := ContinuousMap.exists_extension hemb
    (⟨fun y => rimCurve y - G (ι y), continuous_rimCurve.sub (hG.comp hι)⟩ :
      C(Circle2Pi, Fin 2 → ℝ))
  have hκ' : ∀ y, κ (ι y) = rimCurve y - G (ι y) := fun y => DFunLike.congr_fun hκ y
  -- the points where the homotopy meets `q`
  let B : Set M := Prod.fst '' {p : M × Icc (0 : ℝ) 1 | G p.1 + (p.2 : ℝ) • κ p.1 = q}
  have hB : IsClosed B := by
    refine (IsClosed.isCompact ?_).image continuous_fst |>.isClosed
    exact isClosed_eq (by fun_prop) continuous_const
  have hdisj : Disjoint B (range ι) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨x, t⟩, ht, rfl⟩ ⟨y, hy⟩
    refine hseg y t t.2 ?_
    rw [← hκ' y, hy]
    exact ht
  obtain ⟨χ, h0, h1, hχ⟩ := exists_continuous_zero_one_of_isClosed hB hemb.isClosed_range hdisj
  obtain ⟨x, hx⟩ := mem_range_of_rim_eq hr (G := fun x => G x + χ x • κ x) (by fun_prop)
    (fun y => by
      have : χ (ι y) = 1 := h1 (mem_range_self y)
      simp [this, hκ' y]) hq
  have hxB : x ∈ B := ⟨(x, ⟨χ x, hχ x⟩), hx, rfl⟩
  have h0x : χ x = 0 := h0 hxB
  refine ⟨x, ?_⟩
  simpa [h0x] using hx

/-! ### Rims that are isometric only up to an additive error -/

/-- The gauge of the diamond of centre `(π - ε) / 2` in both coordinates. -/
def shiftedGauge (ε : ℝ) (p : Fin 2 → ℝ) : ℝ :=
  |p 0 - (Real.pi - ε) / 2| + |p 1 - (Real.pi - ε) / 2|

theorem shiftedGauge_ge {ε a b s t : ℝ} (h : |a - Real.pi / 2| + |b - Real.pi / 2| = Real.pi / 2)
    (hs : s ∈ Icc 0 ε) (ht : t ∈ Icc 0 ε) :
    Real.pi / 2 - ε ≤ |a - s - (Real.pi - ε) / 2| + |b - t - (Real.pi - ε) / 2| := by
  have h1 := abs_sub_abs_le_abs_sub (a - Real.pi / 2) (s - ε / 2)
  have h2 := abs_sub_abs_le_abs_sub (b - Real.pi / 2) (t - ε / 2)
  have h3 : |s - ε / 2| ≤ ε / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h4 : |t - ε / 2| ≤ ε / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [show a - s - (Real.pi - ε) / 2 = a - Real.pi / 2 - (s - ε / 2) by ring,
    show b - t - (Real.pi - ε) / 2 = b - Real.pi / 2 - (t - ε / 2) by ring]
  linarith

theorem diamondGauge_le_shiftedGauge {ε : ℝ} (hε : 0 ≤ ε) (p : Fin 2 → ℝ) :
    diamondGauge p ≤ shiftedGauge ε p + ε := by
  have h1 := abs_add_le (p 0 - (Real.pi - ε) / 2) (-(ε / 2))
  have h2 := abs_add_le (p 1 - (Real.pi - ε) / 2) (-(ε / 2))
  rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ ε / 2)] at h1 h2
  rw [show p 0 - (Real.pi - ε) / 2 + -(ε / 2) = p 0 - Real.pi / 2 by ring] at h1
  rw [show p 1 - (Real.pi - ε) / 2 + -(ε / 2) = p 1 - Real.pi / 2 by ring] at h2
  unfold diamondGauge shiftedGauge
  linarith

/-- Distances to the rim points `0` and `π/2`. -/
def rimPair (ι : Circle2Pi → M) (x : M) : Fin 2 → ℝ :=
  ![dist x (ι 0), dist x (ι ((Real.pi / 2 : ℝ) : Circle2Pi))]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem lipschitzWith_rimPair (ι : Circle2Pi → M) : LipschitzWith 1 (rimPair ι) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact dist_dist_dist_le_left x y _
  · exact dist_dist_dist_le_left x y _

omit [MeasurableSpace M] [BorelSpace M] in
/-- The open shrunken diamond is covered. -/
theorem mem_range_rimPair {ι : Circle2Pi → M} (hinj : Function.Injective ι) {ε : ℝ}
    (hε : 0 ≤ ε) (hup : ∀ a b, dist (ι a) (ι b) ≤ dist a b)
    (hlo : ∀ a b, dist a b - ε ≤ dist (ι a) (ι b))
    (hr : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ y, r (ι y) = y) {q : Fin 2 → ℝ}
    (hq : shiftedGauge ε q < Real.pi / 2 - ε) : q ∈ range (rimPair ι) := by
  have hι : Continuous ι := (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
    simpa using hup a b).continuous
  refine mem_range_of_segments hι hinj hr (lipschitzWith_rimPair ι).continuous
    (by linarith [diamondGauge_le_shiftedGauge hε q]) fun y t ht hyq => ?_
  have key : ∀ c, (1 - t) * (dist y c - dist (ι y) (ι c)) ∈ Icc 0 ε := fun c => by
    have h1 := hup y c
    have h2 := hlo y c
    have h3 : 0 ≤ 1 - t := by linarith [ht.2]
    exact ⟨mul_nonneg h3 (by linarith), by nlinarith [ht.1]⟩
  have h0 := congrFun hyq 0
  have h1 := congrFun hyq 1
  simp only [rimPair, rimCurve, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hge := shiftedGauge_ge (diamondGauge_rimCurve y) (key 0)
    (key ((Real.pi / 2 : ℝ) : Circle2Pi))
  simp only [rimCurve, Matrix.cons_val_zero, Matrix.cons_val_one] at hge
  unfold shiftedGauge at hq
  rw [← h0, ← h1] at hq
  ring_nf at hge hq
  linarith

omit [MeasurableSpace M] [BorelSpace M] in
/-- The shrunken diamond is a homothetic copy of `quarterDiamond`, with centre `(π/4, π/4)`. -/
theorem homothety_subset {ι : Circle2Pi → M} (hinj : Function.Injective ι) {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε < Real.pi / 2) (hup : ∀ a b, dist (ι a) (ι b) ≤ dist a b)
    (hlo : ∀ a b, dist a b - ε ≤ dist (ι a) (ι b))
    (hr : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ y, r (ι y) = y) :
    AffineMap.homothety (fun _ => Real.pi / 4 : Fin 2 → ℝ) (1 - 2 * ε / Real.pi) ''
      quarterDiamond ⊆ range (rimPair ι) := by
  have hπ := Real.pi_pos
  rintro _ ⟨p, hp, rfl⟩
  have hclosed : IsClosed (range (rimPair ι)) :=
    (isCompact_range (lipschitzWith_rimPair ι).continuous).isClosed
  -- approach the point from inside the open diamond
  let c : Fin 2 → ℝ := fun _ => (Real.pi - ε) / 2
  let z := AffineMap.homothety (fun _ => Real.pi / 4 : Fin 2 → ℝ) (1 - 2 * ε / Real.pi) p
  have hz : ∀ i, z i - (Real.pi - ε) / 2 = (1 - 2 * ε / Real.pi) * (p i - Real.pi / 2) := by
    intro i
    simp only [z, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  have hk : 0 < 1 - 2 * ε / Real.pi := by
    rw [sub_pos, div_lt_one hπ]
    linarith
  have hgz : shiftedGauge ε z ≤ Real.pi / 2 - ε := by
    have hp' : |p 0 - Real.pi / 2| + |p 1 - Real.pi / 2| ≤ Real.pi / 2 := hp
    unfold shiftedGauge
    rw [hz, hz, abs_mul, abs_mul, abs_of_pos hk, ← mul_add]
    calc _ ≤ (1 - 2 * ε / Real.pi) * (Real.pi / 2) := by gcongr
      _ = Real.pi / 2 - ε := by field_simp
  have hlim : Filter.Tendsto (fun s : ℝ => c + s • (z - c)) (nhdsWithin 1 (Iio 1)) (nhds z) := by
    have hc : Continuous fun s : ℝ => c + s • (z - c) := by fun_prop
    have := hc.tendsto 1
    simp only [one_smul, add_sub_cancel] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hclosed.mem_of_tendsto hlim ?_
  have hpos : Ioo (0 : ℝ) 1 ∈ nhdsWithin 1 (Iio 1) := Ioo_mem_nhdsLT one_pos
  filter_upwards [hpos] with s hs
  refine mem_range_rimPair hinj hε hup hlo hr ?_
  have : shiftedGauge ε (c + s • (z - c)) = s * shiftedGauge ε z := by
    simp only [shiftedGauge, c, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      add_sub_cancel_left, abs_mul, abs_of_pos hs.1]
    ring
  rw [this]
  nlinarith [hs.1, hs.2]

/-- **Universal bound for rims with shortcuts of size `ε`, every genus, any metric.** `ι` is an
injective curve in a compact metric space `M`, it is not longer than the circle of length `2π`,
its distances fall short of the circle's by at most `ε`, and it is not a retract of `M`. Then
`(π - 2 ε)² / 2 ≤ μH[2](M)`. -/
theorem rim_defect_bound {ι : Circle2Pi → M} (hinj : Function.Injective ι) {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε < Real.pi / 2) (hup : ∀ a b, dist (ι a) (ι b) ≤ dist a b)
    (hlo : ∀ a b, dist a b - ε ≤ dist (ι a) (ι b))
    (hr : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ y, r (ι y) = y) :
    ENNReal.ofReal ((Real.pi - 2 * ε) ^ 2 / 2) ≤ μH[2] (univ : Set M) := by
  have hπ := Real.pi_pos
  have hvol : (volume : Measure (Fin 2 → ℝ)) = μH[2] := by
    rw [← hausdorffMeasure_pi_real]
    norm_num
  have himg := (lipschitzWith_rimPair ι).hausdorffMeasure_image_le (d := 2)
    (by norm_num) (univ : Set M)
  rw [image_univ, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at himg
  refine le_trans (le_of_eq ?_)
    ((measure_mono (homothety_subset hinj hε hε' hup hlo hr)).trans himg)
  rw [← hvol, Measure.addHaar_image_homothety, hvol, hausdorffMeasure_two_quarterDiamond,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [Module.finrank_fin_fun, abs_of_nonneg (sq_nonneg _)]
  field_simp

/-! ### Adding up the areas of tiles -/

omit [CompactSpace M] in
/-- Disjoint measurable pieces `U k` of `M`, each with a `1`-Lipschitz map to the sup-norm plane
that covers `Q k`: the areas of the `Q k` add up to at most `μH[2](M)`. -/
theorem sum_volume_le_muH {κ : Type*} [Fintype κ] {U : κ → Set M}
    (hU : ∀ k, MeasurableSet (U k)) (hd : Pairwise (Function.onFun Disjoint U))
    {f : κ → M → Fin 2 → ℝ} (hf : ∀ k, LipschitzOnWith 1 (f k) (U k))
    {Q : κ → Set (Fin 2 → ℝ)} (hQ : ∀ k, Q k ⊆ f k '' U k) :
    ∑ k, volume (Q k) ≤ μH[2] (univ : Set M) := by
  have hvol : (volume : Measure (Fin 2 → ℝ)) = μH[2] := by
    rw [← hausdorffMeasure_pi_real]
    norm_num
  calc ∑ k, volume (Q k) ≤ ∑ k, μH[2] (U k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hvol]
        refine (measure_mono (hQ k)).trans ?_
        simpa using (hf k).hausdorffMeasure_image_le (d := 2) (by norm_num)
    _ = μH[2] (⋃ k, U k) := by rw [measure_iUnion hd hU, tsum_fintype]
    _ ≤ μH[2] (univ : Set M) := measure_mono (subset_univ _)

end MetricStructures

end

end
