/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.TwistedSection
public import GromovFillingArea.BoxDegree

/-!
# The boundary of a compact surface is not a retract

`M` is a compact `C¹` surface with a continuous Riemannian metric whose boundary is an isometric
copy of the circle of length `2π`. It may be **non-orientable**. Then the boundary circle is not a
retract of `M` (`no_retraction`), so `M` is an `IsometricFilling` (`isometricFilling`).

## Proof

Suppose there is a retraction and approximate it by a Lipschitz map `(F, G)` to the unit circle.
Let `U` be a twisted function (`TwistedStokes.Twisted`) that is a positive multiple of the
boundary orientation on the boundary. With cut-off functions `cl` and `wt`, put
`f = cl (U / δ) wt F` and `g = cl ((G - c) / δ)`.

* By Stokes' theorem for twisted functions, the integral of the Jacobian of `(f, g)` over `M`
  is `∮ wt F dg = 2` (`circ_eq_two`).
* The Jacobian vanishes away from the set `Z` where `U = 0`, `G = c` and `0 < F`
  (`chartJac_fam_eq_zero`). For generic `U` and `c` almost every coordinate line misses `Z`, so `Z`
  is covered by boxes whose edges miss `Z`. For small `δ` the map `(f, g)` sends the edges to the
  boundary of the square `[-1, 1]²`. So the integral over each box is a multiple of `4`, and by
  inclusion-exclusion the integral over `M` is a multiple of `4` (`even_of_cover`).

But `2` is not a multiple of `4`. In topological terms: the zeros of `U` on the curve `r⁻¹ (c)` are
counted with signs that depend on charts, so only their parity is defined.
-/

@[expose] public section

namespace CompactSurface

open Set Filter Topology MeasureTheory TorusForm TorusCalib TorusAnchors BoundaryEdge ChartStokes
  RiemannArea RiemannGrad SurfaceOrientation ChartChange GluingTools GlobalStokes TwistedStokes
  TwistedSection BoxStokes BoxDegree Bundle Manifold
open scoped NNReal ENNReal

/-! ### Cut-off functions -/

/-- The projection to `[-1, 1]`. -/
noncomputable def cl (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- The weight: `1` on `[1/2, ∞)` and `0` on `(-∞, -1/2]`. -/
noncomputable def wt (x : ℝ) : ℝ := max 0 (min 1 (x + 1 / 2))

theorem abs_cl_le (x : ℝ) : |cl x| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem cl_of_one_le {x : ℝ} (h : 1 ≤ x) : cl x = 1 := by
  rw [cl, min_eq_left h, max_eq_right (by norm_num)]

theorem cl_of_le {x : ℝ} (h : x ≤ -1) : cl x = -1 := by
  rw [cl, min_eq_right (by linarith), max_eq_left h]

theorem cl_neg (x : ℝ) : cl (-x) = -cl x := by
  rcases le_total 1 x with h | h
  · rw [cl_of_one_le h, cl_of_le (by linarith)]
  rcases le_total x (-1) with h' | h'
  · rw [cl_of_le h', cl_of_one_le (by linarith), neg_neg]
  · rw [cl, cl, min_eq_right h, min_eq_right (by linarith), max_eq_right h',
      max_eq_right (by linarith)]

theorem cl_sign {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) : cl (s * x) = s * cl x := by
  rcases hs with rfl | rfl
  · simp
  · rw [neg_one_mul, neg_one_mul, cl_neg]

theorem abs_cl_of_le {x δ : ℝ} (hδ : 0 < δ) (h : δ ≤ |x|) : |cl (x / δ)| = 1 := by
  rcases le_abs'.1 h with h | h
  · rw [cl_of_le ((div_le_iff₀ hδ).2 (by linarith)), abs_neg, abs_one]
  · rw [cl_of_one_le ((le_div_iff₀ hδ).2 (by linarith)), abs_one]

/-- `cl (· / δ)` is locally constant outside `[-δ, δ]`. -/
theorem cl_eventually {x δ : ℝ} (hδ : 0 < δ) (h : δ < |x|) :
    ∀ᶠ v in 𝓝 x, cl (v / δ) = cl (x / δ) := by
  rcases lt_abs.1 h with h | h
  · filter_upwards [lt_mem_nhds h] with v hv
    rw [cl_of_one_le ((le_div_iff₀ hδ).2 (by linarith)),
      cl_of_one_le ((le_div_iff₀ hδ).2 (by linarith))]
  · have h' : x < -δ := by linarith
    filter_upwards [gt_mem_nhds h'] with v hv
    rw [cl_of_le ((div_le_iff₀ hδ).2 (by linarith)), cl_of_le ((div_le_iff₀ hδ).2 (by linarith))]

theorem wt_one {x : ℝ} (h : 1 / 2 ≤ x) : wt x = 1 := by
  rw [wt, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem wt_zero {x : ℝ} (h : x ≤ -(1 / 2)) : wt x = 0 := by
  rw [wt, max_eq_left ((min_le_right _ _).trans (by linarith))]

theorem half_lt_abs {F G c δ : ℝ} (hFG : F ^ 2 + G ^ 2 = 1) (hc : |c| ≤ 1 / 4) (hδ : δ ≤ 1 / 4)
    (h : |G - c| ≤ δ) : 1 / 2 < |F| := by
  have h1 := abs_le.1 hc
  have h2 := abs_le.1 h
  have h3 : G ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
  rw [sq_abs]
  linarith

section Lip

variable {M : Type*} [MetricSpace M] [CompactSpace M] {h : M → ℝ}

theorem lip_cl (hh : Lip h) (δ : ℝ) : Lip fun y => cl (h y / δ) := by
  obtain ⟨K, hK⟩ := hh.mul (lip_const δ⁻¹)
  exact ⟨K, (hK.const_min 1).const_max (-1)⟩

omit [CompactSpace M] in
theorem lip_wt (hh : Lip h) : Lip fun y => wt (h y) := by
  obtain ⟨K, hK⟩ := hh.add (lip_const (1 / 2))
  exact ⟨K, (hK.const_min 1).const_max 0⟩

end Lip

/-- **The boundary integral.** Along the unit circle the weight only sees the crossing of height
`c` on the right side. -/
theorem circ_eq_two {M : Type*} {ι : Circle2Pi → M} {F G : M → ℝ}
    (hF : ∀ t, F (bpt ι t) = Real.cos t) (hG : ∀ t, G (bpt ι t) = Real.sin t) {c δ : ℝ}
    (hc : |c| ≤ 1 / 4) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    circ ι (fun y => wt (F y)) (fun y => cl ((G y - c) / δ)) = 2 := by
  have hπ := Real.pi_pos
  set h : ℝ → ℝ := fun t => cl ((Real.sin t - c) / δ) with hh
  have hL : ∃ K : ℝ≥0, LipschitzWith K h := by
    have h1 : LipschitzWith (Real.toNNReal δ⁻¹) fun t => (Real.sin t - c) / δ := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), ← sub_div, sub_sub_sub_cancel_right,
        abs_div, abs_of_pos hδ, div_eq_inv_mul]
      have := Real.lipschitzWith_sin.dist_le_mul x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
      gcongr
    exact ⟨_, (h1.const_min 1).const_max (-1)⟩
  obtain ⟨K, hK⟩ := hL
  have hcase : ∀ t, deriv h t = 0 ∨ 1 / 2 < |Real.cos t| := by
    intro t
    by_cases hb : |Real.sin t - c| ≤ δ
    · exact Or.inr (half_lt_abs (Real.cos_sq_add_sin_sq t) hc hδ1 hb)
    · left
      have hcont : ContinuousAt (fun t => Real.sin t - c) t := by fun_prop
      have hev : h =ᶠ[𝓝 t] fun _ => h t := hcont.eventually (cl_eventually hδ (not_le.1 hb))
      rw [hev.deriv_eq, deriv_const]
  have hi : ∀ a b, a ≤ b → IntervalIntegrable (fun t => wt (Real.cos t) * deriv h t) volume a b :=
    fun a b hab => EdgeLimit.intervalIntegrable_mul_deriv hab hK
      (by unfold wt; fun_prop : Continuous fun t => wt (Real.cos t)).continuousOn
  rw [circ_eq _ _ (-(Real.pi / 2))]
  simp only [hF, hG]
  change ∫ t in (-(Real.pi / 2))..(-(Real.pi / 2) + 2 * Real.pi), wt (Real.cos t) * deriv h t = 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (Real.pi / 2) (by linarith))
    (hi _ _ (by linarith))]
  have h1 : ∫ t in (-(Real.pi / 2))..(Real.pi / 2), wt (Real.cos t) * deriv h t = 2 := by
    rw [intervalIntegral.integral_congr (g := deriv h) fun t ht => ?_]
    · rw [(EdgeLimit.ac_of_lipschitz hK).integral_deriv_eq_sub]
      have h2 := abs_le.1 hc
      simp only [hh, Real.sin_neg, Real.sin_pi_div_two]
      rw [cl_of_one_le ((le_div_iff₀ hδ).2 (by linarith)),
        cl_of_le ((div_le_iff₀ hδ).2 (by linarith))]
      norm_num
    · rw [uIcc_of_le (by linarith)] at ht
      rcases hcase t with h2 | h2
      · rw [h2, mul_zero]
      · rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ht)] at h2
        rw [wt_one h2.le, one_mul]
  have h2 : ∫ t in (Real.pi / 2)..(-(Real.pi / 2) + 2 * Real.pi),
      wt (Real.cos t) * deriv h t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    · rw [uIcc_of_le (by linarith)] at ht
      rcases hcase t with h2 | h2
      · rw [h2, mul_zero]
      · rw [abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le ht.1
          (by linarith [ht.2]))] at h2
        rw [wt_zero (by linarith), zero_mul]
  rw [h1, h2, add_zero]

section Surface

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The twisted function `cl (U / δ) wt F`. -/
noncomputable def fam (U : M → M → ℝ) (F : M → ℝ) (δ : ℝ) (z y : M) : ℝ :=
  cl (U z y / δ) * wt (F y)

/-- The height function `cl ((G - c) / δ)`. -/
noncomputable def hgt (G : M → ℝ) (c δ : ℝ) (y : M) : ℝ := cl ((G y - c) / δ)

/-- The points of the curve `{G = c, 0 < F}` where the twisted function vanishes. -/
def zeros (U : M → M → ℝ) (F G : M → ℝ) (c : ℝ) : Set M :=
  {y | |U y y| = 0 ∧ G y = c ∧ 0 < F y}

variable {U : M → M → ℝ} {F G : M → ℝ} {c δ : ℝ}

theorem abs_eq_diag (hU : Twisted U) {z y : M} (hy : y ∈ (extChartAt (𝓡∂ 2) z).source) :
    |U z y| = |U y y| := by
  rw [hU.change z y y hy (mem_extChartAt_source y), abs_mul]
  rcases sg_or z y y with h | h <;> rw [h] <;> simp

theorem continuous_diag (hU : Twisted U) : Continuous fun y => |U y y| := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨h, hL, he⟩ := hU.near y y (mem_extChartAt_source y)
  refine hL.continuous.abs.continuousAt.congr ?_
  filter_upwards [he, (isOpen_extChartAt_source (I := 𝓡∂ 2) y).mem_nhds
    (mem_extChartAt_source y)] with w hw hws
  rw [← hw, abs_eq_diag hU hws]

omit [MetricSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] in
theorem half_lt_of_mem_zeros (hFG : ∀ y, F y ^ 2 + G y ^ 2 = 1) (hc : |c| ≤ 1 / 4) {y : M}
    (hy : y ∈ zeros U F G c) : 1 / 2 < F y := by
  have h := half_lt_abs (hFG y) hc (δ := 1 / 4) le_rfl (by rw [hy.2.1]; norm_num)
  rwa [abs_of_pos hy.2.2] at h

/-- Away from the zeros one of the three conditions fails by a definite amount. -/
theorem exists_delta (hU : Twisted U) (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ y, F y ^ 2 + G y ^ 2 = 1) (hc : |c| ≤ 1 / 4) {K : Set M} (hK : IsCompact K)
    (hKZ : ∀ y ∈ K, y ∉ zeros U F G c) :
    ∃ δ > 0, ∀ y ∈ K, δ ≤ |U y y| ∨ δ ≤ |G y - c| ∨ F y < 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  have hcont : Continuous fun y => max |U y y| (max |G y - c| (-F y)) :=
    (continuous_diag hU).max ((hG.sub continuous_const).abs.max hF.neg)
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < max |U p p| (max |G p - c| (-F p)) := by
    by_contra h
    simp only [not_lt, max_le_iff] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h2' : G p = c := by linarith [abs_nonpos_iff.1 h2]
    refine hKZ p hp ⟨le_antisymm h1 (abs_nonneg _), h2', lt_of_le_of_ne (by linarith) ?_⟩
    intro h0
    have h4 := half_lt_abs (hFG p) hc (δ := 1 / 4) le_rfl (by rw [h2']; norm_num)
    rw [← h0, abs_zero] at h4
    linarith
  refine ⟨_, hpos, fun y hy => ?_⟩
  rcases le_max_iff.1 (hmin hy) with h | h
  · exact Or.inl h
  · rcases le_max_iff.1 h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by linarith))

theorem chartJac_zero_left (z : M) {f g : M → ℝ} {x : Pl} (hx : x ∈ dom z) {k : ℝ}
    (h : ∀ᶠ w in 𝓝 ((extChartAt (𝓡∂ 2) z).symm x), f w = k) : chartJac z f g x = 0 := by
  rw [chartJac_congr z g hx (f' := fun _ => k) h]
  simp [chartJac, grad, det2]

theorem chartJac_zero_right (z : M) {f g : M → ℝ} {x : Pl} (hx : x ∈ dom z) {k : ℝ}
    (h : ∀ᶠ w in 𝓝 ((extChartAt (𝓡∂ 2) z).symm x), g w = k) : chartJac z f g x = 0 := by
  have h1 := chartJac_zero_left z (g := f) hx h
  simp only [chartJac, det2] at h1 ⊢
  linarith

/-- **The Jacobian lives near the zeros.** -/
theorem chartJac_fam_eq_zero (hU : Twisted U) (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ y, F y ^ 2 + G y ^ 2 = 1) (hc : |c| ≤ 1 / 4) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (z : M)
    {x : Pl} (hx : x ∈ dom z) {y : M} (hy : (extChartAt (𝓡∂ 2) z).symm x = y)
    (h : δ < |U y y| ∨ δ < |G y - c| ∨ F y < 0) :
    chartJac z (fam U F δ z) (hgt G c δ) x = 0 := by
  have hys : y ∈ (extChartAt (𝓡∂ 2) z).source := hy ▸
    (extChartAt (𝓡∂ 2) z).map_target (interior_subset hx)
  by_cases hGc : δ < |G y - c|
  · refine chartJac_zero_right z hx (k := hgt G c δ y) ?_
    rw [hy]
    exact (hG.sub continuous_const).continuousAt.eventually (cl_eventually hδ hGc)
  have hFabs := half_lt_abs (hFG y) hc hδ1 (not_lt.1 hGc)
  by_cases hF0 : F y < 0
  · rw [abs_of_neg hF0] at hFabs
    refine chartJac_zero_left z hx (k := 0) ?_
    rw [hy]
    filter_upwards [hF.continuousAt.eventually_lt_const
      (show F y < -(1 / 2) by linarith)] with w hw
    rw [fam, wt_zero hw.le, mul_zero]
  · rw [abs_of_nonneg (not_lt.1 hF0)] at hFabs
    have hUy : δ < |U z y| := by
      rw [abs_eq_diag hU hys]
      tauto
    refine chartJac_zero_left z hx (k := cl (U z y / δ)) ?_
    rw [hy]
    obtain ⟨k, hL, he⟩ := hU.near z y hys
    have hUc : ContinuousAt (U z) y := hL.continuous.continuousAt.congr he.symm
    filter_upwards [hF.continuousAt.eventually_const_lt hFabs,
      hUc.eventually (cl_eventually hδ hUy)] with w hw hw2
    rw [fam, wt_one hw.le, mul_one, hw2]

/-- **Boxes around zeros.** If almost every coordinate line misses the zeros, then every zero has
arbitrarily small boxes whose edges miss the zeros. -/
theorem exists_box (hU : Twisted U) {z : M}
    (hline : ∀ j : Fin 2, ∀ᵐ t : ℝ, ∀ x ∈ dom z, U z ((extChartAt (𝓡∂ 2) z).symm x) = 0 →
      x j = t → G ((extChartAt (𝓡∂ 2) z).symm x) ≠ c)
    {p : M} (hps : p ∈ (extChartAt (𝓡∂ 2) z).source) (hpd : extChartAt (𝓡∂ 2) z p ∈ dom z)
    {O : Set M} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ a₁ a₂ b₁ b₂ : ℝ, extChartAt (𝓡∂ 2) z p ∈ obox a₁ a₂ b₁ b₂ ∧
      cbox a₁ a₂ b₁ b₂ ⊆ pull z O ∧
      ∀ x ∈ edges a₁ a₂ b₁ b₂, (extChartAt (𝓡∂ 2) z).symm x ∉ zeros U F G c := by
  set q := extChartAt (𝓡∂ 2) z p with hq
  have hpull : pull z O ∈ 𝓝 q := by
    have hc := continuousAt_extChartAt_symm'' (I := 𝓡∂ 2) (x := z) (interior_subset hpd)
    refine inter_mem (isOpen_interior.mem_nhds hpd) (hc (hO.mem_nhds ?_))
    rw [(extChartAt (𝓡∂ 2) z).left_inv hps]
    exact hpO
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hpull
  have hd := fun j => Measure.dense_of_ae (hline j)
  have hpick : ∀ (j : Fin 2) (u v : ℝ), u < v → ∃ t ∈ Ioo u v, ∀ x ∈ dom z,
      U z ((extChartAt (𝓡∂ 2) z).symm x) = 0 → x j = t →
        G ((extChartAt (𝓡∂ 2) z).symm x) ≠ c := fun j u v huv => by
    obtain ⟨t, ht, htm⟩ := (hd j).exists_between huv
    exact ⟨t, htm, ht⟩
  obtain ⟨a₁, ha₁, la₁⟩ := hpick 0 (q 0 - r / 3) (q 0) (by linarith)
  obtain ⟨b₁, hb₁, lb₁⟩ := hpick 0 (q 0) (q 0 + r / 3) (by linarith)
  obtain ⟨a₂, ha₂, la₂⟩ := hpick 1 (q 1 - r / 3) (q 1) (by linarith)
  obtain ⟨b₂, hb₂, lb₂⟩ := hpick 1 (q 1) (q 1 + r / 3) (by linarith)
  have hsub : cbox a₁ a₂ b₁ b₂ ⊆ pull z O := fun v hv => by
    refine hball (Metric.mem_ball.2 ((dist_le_of_mem_cbox (δ := r / 3) ?_ ?_).trans_lt
      (by linarith)))
    · exact abs_le.2 ⟨by linarith [hv.1.1, ha₁.1], by linarith [hv.1.2, hb₁.2]⟩
    · exact abs_le.2 ⟨by linarith [hv.2.1, ha₂.1], by linarith [hv.2.2, hb₂.2]⟩
  refine ⟨a₁, a₂, b₁, b₂, ⟨⟨ha₁.2, hb₁.1⟩, ⟨ha₂.2, hb₂.1⟩⟩, hsub, ?_⟩
  rintro x ⟨hx, he⟩ ⟨h1, h2, -⟩
  have hxd := (hsub hx).1
  have hU0 : U z ((extChartAt (𝓡∂ 2) z).symm x) = 0 := by
    rw [← abs_eq_diag hU ((extChartAt (𝓡∂ 2) z).map_target (interior_subset hxd))] at h1
    exact abs_eq_zero.1 h1
  rcases he with he | he | he | he
  exacts [la₁ x hxd hU0 he h2, lb₁ x hxd hU0 he h2, la₂ x hxd hU0 he h2, lb₂ x hxd hU0 he h2]

variable [CompactSpace M]

theorem twisted_fam (hU : Twisted U) (hF : Lip F) (δ : ℝ) : Twisted (fam U F δ) where
  change z z' y hz hz' := by
    unfold fam
    rw [hU.change z z' y hz hz', mul_div_assoc, cl_sign (sg_or z z' y), mul_assoc]
  near z y hy := by
    obtain ⟨k, hk, he⟩ := hU.near z y hy
    refine ⟨_, (lip_cl hk δ).mul (lip_wt hF), ?_⟩
    filter_upwards [he] with w hw
    rw [fam, hw]

omit [ChartedSpace (EuclideanHalfSpace 2) M] in
theorem lip_hgt (hG : Lip G) (c δ : ℝ) : Lip (hgt G c δ) := by
  have h := lip_cl (hG.add (lip_const (-c))) δ
  simp only [← sub_eq_add_neg] at h
  exact h

variable [IsManifold (𝓡∂ 2) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle Pl (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

omit [CompactSpace M] in
/-- Functions that are Lipschitz near every point of the chart are Lipschitz on compact subsets of
the chart. -/
theorem exists_lipOn (z : M) {h : M → ℝ}
    (hh : ∀ y ∈ (extChartAt (𝓡∂ 2) z).source, LipNear h y) {K : Set Pl} (hK : IsCompact K)
    (hKd : K ⊆ dom z) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun x => h ((extChartAt (𝓡∂ 2) z).symm x)) K := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK fun x hx => ?_
  have hxt := interior_subset (hKd hx)
  obtain ⟨k, ⟨A, hA⟩, he⟩ := hh _ ((extChartAt (𝓡∂ 2) z).map_target hxt)
  obtain ⟨ρ, hρ, C, -, hC⟩ := exists_lipschitzOnWith_symm z hxt
  have hc := continuousAt_extChartAt_symm'' (I := 𝓡∂ 2) (x := z) hxt
  refine ⟨A * C, {v | h ((extChartAt (𝓡∂ 2) z).symm v) = k ((extChartAt (𝓡∂ 2) z).symm v)} ∩
    Metric.ball x ρ ∩ K, inter_mem (mem_nhdsWithin_of_mem_nhds
      (inter_mem (hc.eventually he) (Metric.ball_mem_nhds x hρ))) self_mem_nhdsWithin, ?_⟩
  have h1 := hA.comp_lipschitzOnWith hC
  intro v hv w hw
  have hr : K ⊆ range (𝓡∂ 2) :=
    hKd.trans (interior_subset.trans (extChartAt_target_subset_range z))
  simp only
  rw [show h _ = k _ from hv.1.1, show h _ = k _ from hw.1.1]
  exact h1 ⟨hv.1.2, hr hv.2⟩ ⟨hw.1.2, hr hw.2⟩

/-- **The integral over a good box is a multiple of `4`.** -/
theorem exists_int_box (hU : Twisted U) (hF : Lip F) (hG : Lip G) (hδ : 0 < δ) (z : M)
    {a₁ a₂ b₁ b₂ : ℝ} (hd : cbox a₁ a₂ b₁ b₂ ⊆ dom z)
    (h1 : ∀ x ∈ cbox a₁ a₂ b₁ b₂, 1 / 2 < F ((extChartAt (𝓡∂ 2) z).symm x))
    (he : ∀ x ∈ edges a₁ a₂ b₁ b₂, δ ≤ |U z ((extChartAt (𝓡∂ 2) z).symm x)| ∨
      δ ≤ |G ((extChartAt (𝓡∂ 2) z).symm x) - c|) :
    IntegrableOn (chartJac z (fam U F δ z) (hgt G c δ)) (cbox a₁ a₂ b₁ b₂) ∧
      ∃ n : ℤ, ∫ x in cbox a₁ a₂ b₁ b₂, chartJac z (fam U F δ z) (hgt G c δ) x = 4 * n := by
  obtain ⟨A, hA⟩ := exists_lipOn z ((twisted_fam hU hF δ).near z) (isCompact_cbox _ _ _ _) hd
  obtain ⟨B, hB⟩ := exists_lipOn z (fun y _ => Lip.near (lip_hgt hG c δ) y)
    (isCompact_cbox _ _ _ _) hd
  have hval : ∀ x ∈ cbox a₁ a₂ b₁ b₂, fam U F δ z ((extChartAt (𝓡∂ 2) z).symm x) =
      cl (U z ((extChartAt (𝓡∂ 2) z).symm x) / δ) := fun x hx => by
    rw [fam, wt_one (h1 x hx).le, mul_one]
  refine exists_int_cbox hA hB (fun x hx => ?_) (fun x _ => abs_cl_le _) fun x hx => ?_
  · rw [hval x hx]
    exact abs_cl_le _
  · rw [hval x hx.1]
    exact (he x hx).imp (abs_cl_of_le hδ) (abs_cl_of_le hδ)

variable [MeasurableSpace M] [BorelSpace M] {ι : Circle2Pi → M} (D : StokesCover ι)

/-- The integral over some neighbourhood of `K` is a multiple of `4`, for all small `δ`. -/
def IsEven (U : M → M → ℝ) (F G : M → ℝ) (c : ℝ) (K : Set M) : Prop :=
  ∀ O : Set M, IsOpen O → K ⊆ O → ∃ P : Set M, MeasurableSet P ∧ P ⊆ O ∧ K ⊆ interior P ∧
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∃ n : ℤ, D.total (fam U F δ) (hgt G c δ) P = 4 * n

theorem isEven_union (hU : Twisted U) (hF : Lip F) (hG : Lip G) {K K' : Set M}
    (hK : IsCompact K) (hK' : IsCompact K') (hd : Disjoint K K') (h : IsEven D U F G c K)
    (h' : IsEven D U F G c K') : IsEven D U F G c (K ∪ K') := by
  intro O hO hKO
  obtain ⟨A, B, hA, hB, hKA, hKB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact hK hK' hd
  obtain ⟨P, hPm, hPO, hKP, δ₁, hδ₁, hP⟩ := h (A ∩ O) (hA.inter hO)
    (subset_inter hKA (subset_union_left.trans hKO))
  obtain ⟨P', hPm', hPO', hKP', δ₂, hδ₂, hP'⟩ := h' (B ∩ O) (hB.inter hO)
    (subset_inter hKB (subset_union_right.trans hKO))
  refine ⟨P ∪ P', hPm.union hPm', union_subset (hPO.trans inter_subset_right)
    (hPO'.trans inter_subset_right), union_subset
      (hKP.trans (interior_mono subset_union_left))
      (hKP'.trans (interior_mono subset_union_right)), min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun δ h0 h1 => ?_⟩
  obtain ⟨n, hn⟩ := hP δ h0 (h1.trans_le (min_le_left _ _))
  obtain ⟨m, hm⟩ := hP' δ h0 (h1.trans_le (min_le_right _ _))
  refine ⟨n + m, ?_⟩
  rw [D.total_union (twisted_fam hU hF δ) (lip_hgt hG c δ)
    (hAB.mono (hPO.trans inter_subset_left) (hPO'.trans inter_subset_left)) hPm', hn, hm]
  push_cast
  ring

/-- **One chart.** A compact set of zeros in one chart is even. -/
theorem isEven_chart (hU : Twisted U) (hF : Lip F) (hG : Lip G)
    (hFG : ∀ y, F y ^ 2 + G y ^ 2 = 1) (hc : |c| ≤ 1 / 4) {z : M}
    (hline : ∀ j : Fin 2, ∀ᵐ t : ℝ, ∀ x ∈ dom z, U z ((extChartAt (𝓡∂ 2) z).symm x) = 0 →
      x j = t → G ((extChartAt (𝓡∂ 2) z).symm x) ≠ c)
    {K : Set M} (hK : IsCompact K) (hKZ : K ⊆ zeros U F G c)
    (hKz : K ⊆ (extChartAt (𝓡∂ 2) z).source)
    (hKd : ∀ y ∈ K, extChartAt (𝓡∂ 2) z y ∈ dom z) : IsEven D U F G c K := by
  intro O hO hKO
  set φ := extChartAt (𝓡∂ 2) z with hφ
  have hO' : IsOpen (O ∩ {y | 1 / 2 < F y}) := hO.inter (isOpen_lt continuous_const hF.continuous)
  have hbox := fun p (hp : p ∈ K) => exists_box (F := F) hU hline (hKz hp) (hKd p hp) hO'
    ⟨hKO hp, half_lt_of_mem_zeros hFG hc (hKZ hp)⟩
  choose! a₁ a₂ b₁ b₂ hpb hsub hedge using hbox
  set C : M → Set Pl := fun p => cbox (a₁ p) (a₂ p) (b₁ p) (b₂ p) with hC
  have hCt : ∀ p ∈ K, C p ⊆ φ.target := fun p hp x hx => interior_subset (hsub p hp hx).1
  have hψc : ∀ {S : Set Pl}, S ⊆ φ.target → ContinuousOn φ.symm S := fun hS =>
    (continuousOn_extChartAt_symm z).mono hS
  have hWo : ∀ p, IsOpen (φ.source ∩ φ ⁻¹' obox (a₁ p) (a₂ p) (b₁ p) (b₂ p)) := fun p =>
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      (isOpen_obox _ _ _ _)
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover
    (fun p => φ.source ∩ φ ⁻¹' obox (a₁ p) (a₂ p) (b₁ p) (b₂ p))
    fun p hp => (hWo p).mem_nhds ⟨hKz hp, hpb p hp⟩
  set P : Set M := ⋃ p ∈ t, φ.symm '' C p with hP
  have hPs : P ⊆ φ.source := iUnion₂_subset fun p hp => by
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_target (hCt p (htK p hp) hx)
  have hPm : MeasurableSet P := t.measurableSet_biUnion fun p hp =>
    ((isCompact_cbox _ _ _ _).image_of_continuousOn
      (hψc (hCt p (htK p hp)))).isClosed.measurableSet
  -- the edges stay away from the zeros
  have hEc : IsCompact (⋃ p ∈ t, φ.symm '' edges (a₁ p) (a₂ p) (b₁ p) (b₂ p)) :=
    t.isCompact_biUnion fun p hp => (isCompact_edges _ _ _ _).image_of_continuousOn
      (hψc fun x hx => hCt p (htK p hp) hx.1)
  obtain ⟨δ₀, hδ₀, hδe⟩ := exists_delta hU hF.continuous hG.continuous hFG hc hEc (by
    intro y hy
    obtain ⟨p, hp, x, hx, rfl⟩ := mem_iUnion₂.1 hy
    exact hedge p (htK p hp) x hx)
  refine ⟨P, hPm, iUnion₂_subset fun p hp => ?_, ?_, δ₀, hδ₀, fun δ h0 h1 => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hsub p (htK p hp) hx).2.1
  · refine hcov.trans (interior_maximal (iUnion₂_subset fun p hp y hy => ?_)
      (isOpen_biUnion fun p _ => hWo p))
    refine mem_iUnion₂.2 ⟨p, hp, φ y, ⟨Ioo_subset_Icc_self hy.2.1, Ioo_subset_Icc_self hy.2.2⟩,
      φ.left_inv hy.1⟩
  · rw [D.total_chart (twisted_fam hU hF δ) (lip_hgt hG c δ) z hPm hPs]
    have hpull : pull z P = ⋃ k : Fin t.card, C (t.equivFin.symm k) := by
      ext x
      constructor
      · rintro ⟨hx, hxP⟩
        obtain ⟨p, hp, v, hv, hvx⟩ := mem_iUnion₂.1 hxP
        have hvx' : v = x := φ.symm.injOn (hCt p (htK p hp) hv) (interior_subset hx) hvx
        refine mem_iUnion.2 ⟨t.equivFin ⟨p, hp⟩, ?_⟩
        rw [Equiv.symm_apply_apply, ← hvx']
        exact hv
      · intro hx
        obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        have hp := (t.equivFin.symm k).2
        exact ⟨(hsub _ (htK _ hp) hk).1, mem_iUnion₂.2 ⟨_, hp, x, hk, rfl⟩⟩
    rw [hpull]
    -- the family of good boxes
    set 𝒬 : Set (Set Pl) := {Q | ∃ u₁ u₂ v₁ v₂ : ℝ, Q = cbox u₁ u₂ v₁ v₂ ∧ Q ⊆ dom z ∧
      (∀ x ∈ Q, 1 / 2 < F (φ.symm x)) ∧ ∀ x ∈ edges u₁ u₂ v₁ v₂,
        δ ≤ |U z (φ.symm x)| ∨ δ ≤ |G (φ.symm x) - c|} with h𝒬
    have hgood : ∀ Q ∈ 𝒬, IntegrableOn (chartJac z (fam U F δ z) (hgt G c δ)) Q ∧
        ∃ n : ℤ, ∫ x in Q, chartJac z (fam U F δ z) (hgt G c δ) x = 4 * n := by
      rintro Q ⟨u₁, u₂, v₁, v₂, rfl, q1, q2, q3⟩
      exact exists_int_box hU hF hG h0 z q1 q2 q3
    refine exists_int_iUnion (𝒬 := 𝒬) ?_ ?_ (fun Q hQ => (hgood Q hQ).1)
      (fun Q hQ => (hgood Q hQ).2) _ _ fun k => ?_
    · rintro Q ⟨u₁, u₂, v₁, v₂, rfl, q1, q2, q3⟩ Q' ⟨u₁', u₂', v₁', v₂', rfl, q1', q2', q3'⟩
      refine ⟨_, _, _, _, cbox_inter _ _ _ _ _ _ _ _, inter_subset_left.trans q1,
        fun x hx => q2 x hx.1, fun x hx => ?_⟩
      exact (edges_inter hx).elim (q3 x) (q3' x)
    · rintro Q ⟨u₁, u₂, v₁, v₂, rfl, -⟩
      exact (isClosed_cbox _ _ _ _).measurableSet
    · set p : M := (t.equivFin.symm k : M) with hpk
      have hp : p ∈ t := (t.equivFin.symm k).2
      have hs := hsub p (htK p hp)
      refine ⟨_, _, _, _, rfl, fun x hx => (hs hx).1, fun x hx => (hs hx).2.2, fun x hx => ?_⟩
      have hxs := φ.map_target (hCt p (htK p hp) hx.1)
      rcases hδe _ (mem_iUnion₂.2 ⟨p, hp, x, hx, rfl⟩) with h | h | h
      · left
        rw [abs_eq_diag hU hxs]
        linarith
      · exact Or.inr (by linarith)
      · have := (hs hx.1).2.2
        simp only [mem_ofPred_eq] at this
        linarith

/-- **All charts.** Compact sets of zeros are even. -/
theorem even_of_cover (hU : Twisted U) (hF : Lip F) (hG : Lip G)
    (hFG : ∀ y, F y ^ 2 + G y ^ 2 = 1) (hc : |c| ≤ 1 / 4) {T : Finset M}
    (hline : ∀ z ∈ T, ∀ j : Fin 2, ∀ᵐ t : ℝ, ∀ x ∈ dom z,
      U z ((extChartAt (𝓡∂ 2) z).symm x) = 0 → x j = t → G ((extChartAt (𝓡∂ 2) z).symm x) ≠ c)
    (hT : ∀ y ∈ zeros U F G c, ∃ z ∈ T, y ∈ (extChartAt (𝓡∂ 2) z).source ∧
      extChartAt (𝓡∂ 2) z y ∈ dom z) (hZ : IsCompact (zeros U F G c)) :
    IsEven D U F G c (zeros U F G c) := by
  classical
  choose! z hzT hzs hzd using hT
  have hbox := fun p (hp : p ∈ zeros U F G c) => exists_box (F := F) hU (hline (z p) (hzT p hp))
    (hzs p hp) (hzd p hp) isOpen_univ (mem_univ p)
  choose! a₁ a₂ b₁ b₂ hpb hsub hedge using hbox
  set φ : M → PartialEquiv M Pl := fun p => extChartAt (𝓡∂ 2) (z p) with hφ
  set W : M → Set M := fun p =>
    (φ p).source ∩ φ p ⁻¹' obox (a₁ p) (a₂ p) (b₁ p) (b₂ p) with hW
  set B : M → Set M := fun p => (φ p).symm '' cbox (a₁ p) (a₂ p) (b₁ p) (b₂ p) with hB
  have hWo : ∀ p, IsOpen (W p) := fun p =>
    (continuousOn_extChartAt (z p)).isOpen_inter_preimage (isOpen_extChartAt_source (z p))
      (isOpen_obox _ _ _ _)
  have hCt : ∀ p ∈ zeros U F G c, cbox (a₁ p) (a₂ p) (b₁ p) (b₂ p) ⊆ (φ p).target :=
    fun p hp x hx => interior_subset (hsub p hp hx).1
  have hBc : ∀ p ∈ zeros U F G c, IsCompact (B p) := fun p hp =>
    (isCompact_cbox _ _ _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm (z p)).mono (hCt p hp))
  have hBW : ∀ p ∈ zeros U F G c, ∀ y ∈ zeros U F G c, y ∈ B p → y ∈ W p := by
    rintro p hp _ hy ⟨x, hx, rfl⟩
    refine ⟨(φ p).map_target (hCt p hp hx), ?_⟩
    rw [mem_preimage, (φ p).right_inv (hCt p hp hx)]
    exact mem_obox_of_notMem_edges hx fun he => hedge p hp x he hy
  have hWB : ∀ p, W p ⊆ B p := fun p y hy =>
    ⟨φ p y, ⟨Ioo_subset_Icc_self hy.2.1, Ioo_subset_Icc_self hy.2.2⟩, (φ p).left_inv hy.1⟩
  -- induction over a finite cover
  have key : ∀ L : Finset M, (∀ p ∈ L, p ∈ zeros U F G c) → ∀ K : Set M, IsCompact K →
      K ⊆ zeros U F G c → K ⊆ ⋃ p ∈ L, W p → IsEven D U F G c K := by
    intro L
    induction L using Finset.induction_on with
    | empty =>
      intro _ K _ _ hKW O _ _
      have hK0 : K = ∅ := by simpa using hKW
      refine ⟨∅, MeasurableSet.empty, empty_subset _, by simp [hK0], 1, one_pos, fun δ _ _ =>
        ⟨0, ?_⟩⟩
      simp [StokesCover.total, pull]
    | insert p L _ ih =>
      intro hL K hK hKZ hKW
      have hp := hL p (Finset.mem_insert_self _ _)
      have hsplit : K = (K ∩ B p) ∪ (K \ W p) := by
        ext y
        constructor
        · intro hy
          by_cases h : y ∈ W p
          · exact Or.inl ⟨hy, hWB p h⟩
          · exact Or.inr ⟨hy, h⟩
        · rintro (h | h)
          exacts [h.1, h.1]
      have hK1 : IsCompact (K ∩ B p) := hK.inter_right (hBc p hp).isClosed
      have hK2 : IsCompact (K \ W p) := hK.diff (hWo p)
      rw [hsplit]
      refine isEven_union D hU hF hG hK1 hK2 ?_ ?_ ?_
      · refine Set.disjoint_left.2 fun y hy hy2 => hy2.2 ?_
        exact hBW p hp y (hKZ hy.1) hy.2
      · refine isEven_chart D hU hF hG hFG hc (hline (z p) (hzT p hp)) hK1
          (inter_subset_left.trans hKZ) ?_ ?_
        · exact fun y hy => (hBW p hp y (hKZ hy.1) hy.2).1
        · rintro _ ⟨-, x, hx, rfl⟩
          change φ p ((φ p).symm x) ∈ dom (z p)
          rw [(φ p).right_inv (hCt p hp hx)]
          exact (hsub p hp hx).1
      · refine ih (fun q hq => hL q (Finset.mem_insert_of_mem hq)) _ hK2
          (sdiff_subset.trans hKZ) fun y hy => ?_
        have h1 := hKW hy.1
        rw [Finset.set_biUnion_insert] at h1
        exact h1.resolve_left hy.2
  obtain ⟨L, hL, hcov⟩ := hZ.elim_nhds_subcover W fun p hp =>
    (hWo p).mem_nhds ⟨hzs p hp, hpb p hp⟩
  exact key L hL _ hZ Subset.rfl hcov

/-- The integral over a set where the Jacobian vanishes is zero. -/
theorem total_eq_zero {f : M → M → ℝ} {g : M → ℝ} (hf : Twisted f) (hg : Lip g) {A : Set M}
    (hA : MeasurableSet A)
    (h0 : ∀ z, ∀ x ∈ pull z A, chartJac z (f z) g x = 0) : D.total f g A = 0 := by
  classical
  have key : ∀ (T : Finset M) (A : Set M), MeasurableSet A →
      (∀ z, ∀ x ∈ pull z A, chartJac z (f z) g x = 0) →
      A ⊆ ⋃ z ∈ T, (extChartAt (𝓡∂ 2) z).source → D.total f g A = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro A _ _ hAT
      have hA0 : A = ∅ := by simpa using hAT
      simp [hA0, StokesCover.total, pull]
    | insert z T _ ih =>
      intro A hA h0 hAT
      have hs : MeasurableSet (extChartAt (𝓡∂ 2) z).source :=
        (isOpen_extChartAt_source (I := 𝓡∂ 2) z).measurableSet
      rw [← inter_union_sdiff A (extChartAt (𝓡∂ 2) z).source,
        D.total_union hf hg (disjoint_sdiff_right.mono_left inter_subset_right) (hA.diff hs),
        D.total_chart hf hg z (hA.inter hs) inter_subset_right,
        ih _ (hA.diff hs) (fun w x hx => h0 w x ⟨hx.1, hx.2.1⟩) fun y hy => ?_, add_zero]
      · refine (setIntegral_congr_fun (measurableSet_pull z (hA.inter hs))
          fun x hx => h0 z x ⟨hx.1, hx.2.1⟩).trans (by simp)
      · have h1 := hAT hy.1
        rw [Finset.set_biUnion_insert] at h1
        exact h1.resolve_left hy.2
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover
    (fun z : M => (extChartAt (𝓡∂ 2) z).source) fun z _ => extChartAt_source_mem_nhds z
  exact key T A hA h0 ((subset_univ A).trans hT)

/-- **The boundary of a compact surface is not a retract.** The surface may be non-orientable and
may have any genus. It carries a continuous Riemannian metric, and its boundary is a
bi-Lipschitz copy of the circle of length `2π`. -/
theorem no_retraction {ι : Circle2Pi → M} (hι : RimBiLip ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) :
    ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ := by
  rintro ⟨r, hr, hrι⟩
  obtain ⟨D⟩ := exists_stokesCover hι hbd
  obtain ⟨K, hK⟩ := hι.anti
  have hs : LipschitzOnWith K r (range ι) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨θ, rfl⟩ _ ⟨φ, rfl⟩
    rw [hrι, hrι]
    exact hK θ φ
  obtain ⟨F, G, hF, hG, hFG, hFs, hGs⟩ := OrientableSurface.exists_lip_circle_map hr hs
  have hFι : ∀ t : ℝ, F (bpt ι t) = Real.cos t := fun t => by
    rw [bpt, hFs _ ⟨_, rfl⟩, hrι]
    rfl
  have hGι : ∀ t : ℝ, G (bpt ι t) = Real.sin t := fun t => by
    rw [bpt, hGs _ ⟨_, rfl⟩, hrι]
    rfl
  obtain ⟨i, hi⟩ := Set.countable_iff_exists_injOn.1 D.t.countable_toSet
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover
    (fun z : M => (extChartAt (𝓡∂ 2) z).source) fun z _ => extChartAt_source_mem_nhds z
  -- a generic twisted function
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ ∀ z ∈ T, ∀ᵐ x : Pl,
      ¬ (x ∈ dom z ∧ sect D i a z ((extChartAt (𝓡∂ 2) z).symm x) = 0) := by
    have h := Measure.dense_of_ae
      ((Finset.eventually_all T).2 fun z _ => ae_null_zeros D hi z)
    obtain ⟨a, h1, h2⟩ := h.exists_between zero_lt_one
    exact ⟨a, h2.1, h1⟩
  set U := sect D i a with hUdef
  have hU : Twisted U := twisted_sect D a
  -- a generic height
  obtain ⟨c, hc, hline⟩ : ∃ c : ℝ, |c| ≤ 1 / 4 ∧ ∀ z ∈ T, ∀ j : Fin 2, ∀ᵐ t : ℝ, ∀ x ∈ dom z,
      U z ((extChartAt (𝓡∂ 2) z).symm x) = 0 → x j = t →
        G ((extChartAt (𝓡∂ 2) z).symm x) ≠ c := by
    have h := Measure.dense_of_ae ((Finset.eventually_all T).2 fun z hz =>
      eventually_all.2 fun j => ae_lines z hG
        (E := {x | x ∈ dom z ∧ U z ((extChartAt (𝓡∂ 2) z).symm x) = 0}) (fun x hx => hx.1)
        (measure_eq_zero_iff_ae_notMem.2 (ha z hz)) j)
    obtain ⟨c, h1, h2⟩ := h.exists_between (show (-(1 / 4) : ℝ) < 1 / 4 by norm_num)
    refine ⟨c, abs_le.2 ⟨h2.1.le, h2.2.le⟩, fun z hz j => ?_⟩
    filter_upwards [h1 z hz j] with t ht x hx hx0 hxt using ht x ⟨hx, hx0⟩ hxt
  -- the twisted function on the boundary
  have hbpt : ∀ θ, ∃ u, ι θ = bpt ι u := fun θ => by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨u, rfl⟩
  have hbV : ∀ u, ∃ z, bpt ι u ∈ D.V z := fun u => by
    by_contra h
    push Not at h
    have h1 := D.sum_eq (bpt ι u)
    rw [Finset.sum_eq_zero fun z _ => (D.eventually_zero (h z)).self_of_nhds] at h1
    exact zero_ne_one h1
  have hbS : ∀ z u, bpt ι u ∈ D.V z →
      D.s z * U z (bpt ι u) = |U (bpt ι u) (bpt ι u)| := fun z u hz => by
    have h1 := sign_mul_sect D (i := i) hι ha0 z hz
    rw [← hUdef] at h1
    rw [← abs_eq_diag hU (D.sub z hz), ← abs_of_pos h1, abs_mul]
    rcases D.sign z with h | h <;> rw [h] <;> simp
  have hbpos : ∀ u, 0 < |U (bpt ι u) (bpt ι u)| := fun u => by
    obtain ⟨z, hz⟩ := hbV u
    rw [← hbS z u hz]
    exact sign_mul_sect D hι ha0 z hz
  obtain ⟨δ₁, hδ₁, hbδ⟩ : ∃ δ₁ > 0, ∀ u, δ₁ ≤ |U (bpt ι u) (bpt ι u)| := by
    have hKc : IsCompact (range ι) := isCompact_range hι.lipschitz.continuous
    obtain ⟨p, ⟨θ, hθ⟩, hmin⟩ := hKc.exists_isMinOn (range_nonempty ι)
      (continuous_diag hU).continuousOn
    obtain ⟨v, hv⟩ := hbpt θ
    refine ⟨_, ?_, fun u => hmin ⟨_, rfl⟩⟩
    rw [← hθ, hv]
    exact hbpos v
  -- the zeros
  have hZc : IsCompact (zeros U F G c) := by
    have h1 : zeros U F G c = {y | |U y y| = 0} ∩ ({y | G y = c} ∩ {y | 0 ≤ F y}) := by
      ext y
      refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.le⟩, fun h => ⟨h.1, h.2.1, lt_of_le_of_ne h.2.2 ?_⟩⟩
      intro h0
      have h4 := half_lt_abs (hFG y) hc (δ := 1 / 4) le_rfl
        (by rw [show G y = c from h.2.1]; norm_num)
      rw [← h0, abs_zero] at h4
      linarith
    rw [h1]
    exact ((isClosed_eq (continuous_diag hU) continuous_const).inter
      ((isClosed_eq hG.continuous continuous_const).inter
        (isClosed_le continuous_const hF.continuous))).isCompact
  have hTz : ∀ y ∈ zeros U F G c, ∃ z ∈ T, y ∈ (extChartAt (𝓡∂ 2) z).source ∧
      extChartAt (𝓡∂ 2) z y ∈ dom z := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hT (mem_univ y))
    refine ⟨z, hz, hyz, ?_⟩
    have hyt := (extChartAt (𝓡∂ 2) z).map_source hyz
    refine (mem_dom_iff z).2 ⟨hyt, ?_⟩
    have h0 := extChartAt_target_subset_range z hyt
    rw [range_modelWithCornersEuclideanHalfSpace] at h0
    refine lt_of_le_of_ne h0 fun h => ?_
    have hb := (mem_boundary_iff z hyz).2 h.symm
    rw [hbd] at hb
    obtain ⟨θ, rfl⟩ := hb
    obtain ⟨v, hv⟩ := hbpt θ
    have h2 := hy.1
    rw [hv] at h2
    exact (hbpos v).ne' h2
  obtain ⟨P, hPm, -, hZP, δ₂, hδ₂, hP⟩ :=
    even_of_cover D hU hF hG hFG hc hline hTz hZc univ isOpen_univ (subset_univ _)
  obtain ⟨δ₃, hδ₃, hrest⟩ := exists_delta hU hF.continuous hG.continuous hFG hc
    (isOpen_interior (s := P)).isClosed_compl.isCompact fun y hy hyZ => hy (hZP hyZ)
  -- the final choice of `δ`
  obtain ⟨δ, h0, h1⟩ := exists_between
    (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ (show (0 : ℝ) < 1 / 4 by norm_num)))
  have d1 : δ < δ₁ := h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : δ < δ₂ := h1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : δ < δ₃ := h1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : δ < 1 / 4 := h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hft := twisted_fam hU hF δ
  have hgL := lip_hgt hG c δ
  obtain ⟨n, hn⟩ := hP δ h0 d2
  have hzero : D.total (fam U F δ) (hgt G c δ) Pᶜ = 0 := by
    refine total_eq_zero D hft hgL hPm.compl fun z x hx => ?_
    refine chartJac_fam_eq_zero hU hF.continuous hG.continuous hFG hc h0 d4.le z hx.1 rfl ?_
    rcases hrest _ fun h => hx.2 (interior_subset h) with h | h | h
    exacts [Or.inl (d3.trans_le h), Or.inr (Or.inl (d3.trans_le h)), Or.inr (Or.inr h)]
  have htot : D.total (fam U F δ) (hgt G c δ) univ = 2 := by
    rw [D.total_univ hι hft hgL (w := fun y => wt (F y)) fun z u hz => ?_]
    · exact circ_eq_two hFι hGι hc h0 d4.le
    · unfold fam
      rw [← mul_assoc, ← cl_sign (D.sign z), ← mul_div_assoc, hbS z u hz,
        cl_of_one_le ((le_div_iff₀ h0).2 (by linarith [hbδ u])), one_mul]
  rw [← union_compl_self P, D.total_union hft hgL disjoint_compl_right hPm.compl, hn, hzero,
    add_zero] at htot
  have h5 : (4 * n : ℤ) = 2 := by exact_mod_cast htot
  omega

/-- **Every compact surface with an isometric boundary circle is an isometric filling**,
orientable or not. So every bound for `IsometricFilling` holds for it. -/
def isometricFilling {ι : Circle2Pi → M} (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι) :
    IsometricFilling M where
  ι := ι
  isometry_ι := hι
  is_orientable_surface := True
  valid_topology := trivial
  no_boundary_retraction := no_retraction hι.rimBiLip hbd

end Surface

end CompactSurface

end
