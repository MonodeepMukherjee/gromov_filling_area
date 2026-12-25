/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovCyclicAE
public import GromovFillingArea.IvanovFrameGradient
public import GromovFillingArea.PlanarMobiusRim
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The gradient hypothesis `hgrad` from shortest paths

`IvanovCyclicAE.two_pi_le_area_of_frames` assumes, at a.e. point, the ordered frame-gradient
form of the distance functions (`hgrad`). Here it is derived from a *fan of shortest paths*.

At a point `z` of the open unit disk, a `GeodesicFan n A f z` is the data of curves `γᵢ` from
`z` to the boundary points `pᵢ = e^{2πi·i/n}`, `i < n`, with:
* `fᵢ (γᵢ t) = fᵢ z - t` on `[0, Tᵢ]`, i.e. `γᵢ` is a unit-speed shortest path towards `pᵢ`
  for `fᵢ = d(pᵢ, ·)`;
* a right derivative `vᵢ` at `0` of `g`-length one, `‖A vᵢ‖ = 1`;
* `γᵢ` stays in the closed disk, so it may run along the circle, and reaches `pᵢ` at time `Tᵢ`;
* if `vᵢ ≠ vⱼ`, then `γᵢ` and `γⱼ` are disjoint after the start; paths with the same initial
  velocity may share a segment;
* `fᵢ` has dual `g`-norm at most one at `z` (it is `1`-Lipschitz for the metric).

* `disjoint_of_rate`: the disjointness follows from the other conditions if the `fᵢ` are
  differentiable at `z` and change at most at unit rate along every `γⱼ`, as distance functions
  do (`IvanovSplice.meet_only_at_start` is the same argument in a metric space).
* `exists_velocity`: the initial velocity need not be assumed. If `f` is differentiable at `z`
  with dual norm at most one and drops at unit rate along a curve that leaves `z` at most at unit
  speed, the curve has a right derivative at its start, of `g`-length one.
  `exists_velocity_of_continuousAt` is the version for a metric that is continuous at `z` and a
  Lipschitz curve of speed at most one a.e. (`speed_of_continuousAt` gives the speed bound).
* `fan_of_speed`: hence a fan from paths without velocities or disjointness.
* `dual_of_continuousAt`: the dual-norm condition need not be assumed either. It holds if `f` is
  differentiable and the metric continuous at `z`, and `f` changes along short segments from `z`
  at most by their length (`dual_of_lip` is the first-order version).
* `fan_of_shortest`: hence a fan from shortest paths alone, at a point where the metric is
  continuous and the distance functions are differentiable.
* `tendsto_dir`: a curve with right derivative `v ≠ 0` leaves its start in direction
  `e^{i arg v}`.
* `hgrad_of_fan`: a fan gives the `hgrad` conclusion at `z`. The arcs `t ↦ γᵢ (Tᵢ t)` feed
  `PlanarMobius.dir_order_at_closed`, which orders the directions.
  `IvanovCyclicAssembly.frame_unit` gives `A vᵢ = e^{iΦ(ψᵢ)}`, and
  `IvanovFrameGradient.fderiv_eq_frame` gives the gradient.
* `two_pi_le_area_of_geodesics`: **Ivanov's sharp bound for disk models from shortest
  paths.**
-/

open Set Filter Topology Complex Real MeasureTheory IvanovPolarDisk IvanovPolarChart
  IvanovFrameOrder IvanovCyclicAssembly IvanovCyclicAE Asymptotics

@[expose] public section

noncomputable section

namespace IvanovGeodesicFan

/-- A fan of shortest paths from `z` to the boundary points `e^{2πi·i/n}`. -/
structure GeodesicFan (n : ℕ) (A : ℂ ≃L[ℝ] ℂ) (f : ℕ → ℂ → ℝ) (z : ℂ) where
  /-- Lengths of the shortest paths. -/
  T : ℕ → ℝ
  /-- The shortest paths. -/
  γ : ℕ → ℝ → ℂ
  /-- Their initial velocities. -/
  v : ℕ → ℂ
  T_pos : ∀ i < n, 0 < T i
  start : ∀ i < n, γ i 0 = z
  hasDeriv : ∀ i < n, HasDerivWithinAt (γ i) (v i) (Ici 0) 0
  unit : ∀ i < n, ‖A (v i)‖ = 1
  dec : ∀ i < n, ∀ t ∈ Icc 0 (T i), f i (γ i t) = f i z - t
  cont : ∀ i < n, ContinuousOn (γ i) (Icc 0 (T i))
  /-- The fan is based at a point of the open disk. -/
  mem_ball : ‖z‖ < 1
  /-- The paths stay in the closed disk: they may run along the circle. -/
  inside : ∀ i < n, ∀ t ∈ Ico 0 (T i), ‖γ i t‖ ≤ 1
  finish : ∀ i < n, γ i (T i) = exp ((((i : ℝ) * (2 * π / n) : ℝ) : ℂ) * I)
  /-- Paths with different initial velocities meet only at `z`. Paths with the same initial
  velocity may share a segment. -/
  disjoint : ∀ i < n, ∀ j < n, v i ≠ v j →
    ∀ s ∈ Ioc 0 (T i), ∀ t ∈ Ioc 0 (T j), γ i s ≠ γ j t
  dual : ∀ i < n, ‖(fderiv ℝ (f i) z).comp (A.symm : ℂ →L[ℝ] ℂ)‖ ≤ 1

/-- Two curves from `z` along which `f` drops at unit rate have the same initial velocity. -/
theorem velocity_unique {A : ℂ ≃L[ℝ] ℂ} {f : ℂ → ℝ} {z v w : ℂ} {γ η : ℝ → ℂ}
    (hf : DifferentiableAt ℝ f z) (hdual : ‖(fderiv ℝ f z).comp (A.symm : ℂ →L[ℝ] ℂ)‖ ≤ 1)
    (hv : ‖A v‖ = 1) (hw : ‖A w‖ = 1) (hγ0 : γ 0 = z) (hη0 : η 0 = z)
    (hγ : HasDerivWithinAt γ v (Ici 0) 0) (hη : HasDerivWithinAt η w (Ici 0) 0)
    (hγf : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), f (γ t) = f z - t)
    (hηf : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), f (η t) = f z - t) : v = w := by
  have e : ∀ u, inner ℝ (A v) (A u) = inner ℝ (A w) (A u) := fun u => by
    have h1 := IvanovFrameGradient.fderiv_eq_frame A hf hdual hv hγ0 hγ hγf u
    have h2 := IvanovFrameGradient.fderiv_eq_frame A hf hdual hw hη0 hη hηf u
    linarith
  refine A.injective (ext_inner_right ℝ fun y => ?_)
  simpa using e (A.symm y)

/-- **Shortest paths with different directions do not cross.** The `disjoint` field of a
`GeodesicFan` follows from the other fields if the `f i` are differentiable at `z` and change at
most at unit rate along every path, as distance functions do along unit-speed paths.

A common point has the same parameter on both paths. Hence `f i` drops at unit rate along `γ j`
up to that point, and `velocity_unique` gives `v i = v j`. -/
theorem disjoint_of_rate {n : ℕ} {A : ℂ ≃L[ℝ] ℂ} {f : ℕ → ℂ → ℝ} {z : ℂ} {T : ℕ → ℝ}
    {γ : ℕ → ℝ → ℂ} {v : ℕ → ℂ} (hf : ∀ i < n, DifferentiableAt ℝ (f i) z)
    (start : ∀ i < n, γ i 0 = z)
    (hasDeriv : ∀ i < n, HasDerivWithinAt (γ i) (v i) (Ici 0) 0)
    (unit : ∀ i < n, ‖A (v i)‖ = 1)
    (dec : ∀ i < n, ∀ t ∈ Icc 0 (T i), f i (γ i t) = f i z - t)
    (dual : ∀ i < n, ‖(fderiv ℝ (f i) z).comp (A.symm : ℂ →L[ℝ] ℂ)‖ ≤ 1)
    (rate : ∀ i < n, ∀ j < n, ∀ a ∈ Icc 0 (T j), ∀ b ∈ Icc 0 (T j),
      |f i (γ j a) - f i (γ j b)| ≤ |a - b|) :
    ∀ i < n, ∀ j < n, v i ≠ v j →
      ∀ s ∈ Ioc 0 (T i), ∀ t ∈ Ioc 0 (T j), γ i s ≠ γ j t := by
  intro i hi j hj hv s hs t ht h
  have s0 : (0 : ℝ) ∈ Icc 0 (T i) := ⟨le_rfl, hs.1.le.trans hs.2⟩
  have t0 : (0 : ℝ) ∈ Icc 0 (T j) := ⟨le_rfl, ht.1.le.trans ht.2⟩
  have di := dec i hi s ⟨hs.1.le, hs.2⟩
  have dj := dec j hj t ⟨ht.1.le, ht.2⟩
  -- the common point has the same parameter on both paths
  have hst : s = t := by
    have ri := rate i hi j hj 0 t0 t ⟨ht.1.le, ht.2⟩
    have rj := rate j hj i hi 0 s0 s ⟨hs.1.le, hs.2⟩
    rw [start j hj, ← h, di, zero_sub, abs_neg, abs_of_pos ht.1] at ri
    rw [start i hi, h, dj, zero_sub, abs_neg, abs_of_pos hs.1] at rj
    linarith [(abs_le.1 ri).2, (abs_le.1 rj).2]
  subst hst
  -- so `f i` drops at unit rate along `γ j` up to that point
  have near : ∀ᶠ r in 𝓝[Ici 0] (0 : ℝ), 0 ≤ r ∧ r < s := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hs.1)] with r h0 h1 using ⟨h0, h1⟩
  refine hv (velocity_unique (hf i hi) (dual i hi) (unit i hi) (unit j hj) (start i hi)
    (start j hj) (hasDeriv i hi) (hasDeriv j hj) ?_ ?_)
  · filter_upwards [near] with r hr
    exact dec i hi r ⟨hr.1, hr.2.le.trans hs.2⟩
  · filter_upwards [near] with r hr
    have hr' : r ∈ Icc 0 (T j) := ⟨hr.1, hr.2.le.trans ht.2⟩
    have r1 := rate i hi j hj 0 t0 r hr'
    have r2 := rate i hi j hj r hr' s ⟨ht.1.le, ht.2⟩
    rw [start j hj, zero_sub, abs_neg, abs_of_nonneg hr.1] at r1
    rw [← h, di, abs_sub_comm r s, abs_of_pos (sub_pos.2 hr.2)] at r2
    linarith [(abs_le.1 r1).2, (abs_le.1 r2).2]

theorem Ici_diff_zero : Ici (0 : ℝ) \ {0} = Ioi 0 := by
  ext t
  simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
  exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩

/-! ### The initial velocity of a shortest path -/

/-- **Strict convexity.** If `‖g‖ ≤ 1`, vectors of norm at most `1 + o(1)` on which `⟪g, ·⟫`
tends to `1` converge to `g`. -/
theorem tendsto_of_inner {ι : Type*} {l : Filter ι} {w : ι → ℂ} {g : ℂ} (hg : ‖g‖ ≤ 1)
    (hw : ∀ ε > 0, ∀ᶠ t in l, ‖w t‖ ≤ 1 + ε)
    (h : Tendsto (fun t => inner ℝ g (w t)) l (𝓝 1)) : Tendsto w l (𝓝 g) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hε : 0 < min 1 (η ^ 2 / 6) := lt_min one_pos (by positivity)
  filter_upwards [hw _ hε, h.eventually (lt_mem_nhds (sub_lt_self 1 hε))] with t h1 h2
  have e1 : min 1 (η ^ 2 / 6) ≤ 1 := min_le_left _ _
  have e2 : min 1 (η ^ 2 / 6) ≤ η ^ 2 / 6 := min_le_right _ _
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hη.le ?_
  rw [norm_sub_sq_real, real_inner_comm]
  set ε := min 1 (η ^ 2 / 6)
  have h3 : ‖w t‖ ^ 2 ≤ (1 + ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 : ‖g‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hg
  nlinarith

/-- If `f` drops at unit rate along a curve that leaves `z` at finite speed, then `d_z f` tends to
`-1` on the difference quotients of the curve. -/
theorem tendsto_fderiv_slope {f : ℂ → ℝ} {z : ℂ} {γ : ℝ → ℂ} (hf : DifferentiableAt ℝ f z)
    (hO : (fun t => γ t - z) =O[𝓝[>] 0] fun t : ℝ => t)
    (hdec : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (γ t) = f z - t) :
    Tendsto (fun t => t⁻¹ * fderiv ℝ f z (γ t - z)) (𝓝[>] 0) (𝓝 (-1)) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 z) := by
    simpa using (hO.trans_tendsto hid).add_const z
  have ho := (hf.hasFDerivAt.isLittleO.comp_tendsto hγ).trans_isBigO hO
  have h1 := ho.tendsto_div_nhds_zero.const_sub (-1)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hdec, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  simp only [Function.comp_apply, ht]
  field_simp
  ring

/-- **A shortest path has an initial velocity.** Let `f` be differentiable at `z`, with dual norm
at most one for the frame `A`. If a curve leaves `z` at most at unit speed for `A`, to first
order, and `f` drops at unit rate along it, then the curve has a right derivative `v` at its
start, and `‖A v‖ = 1`.

In the frame, the difference quotients of the curve have norm at most `1 + o(1)`, and a
functional of norm at most one tends to its extreme value on them. So they converge. -/
theorem exists_velocity {A : ℂ ≃L[ℝ] ℂ} {f : ℂ → ℝ} {z : ℂ} {γ : ℝ → ℂ}
    (hf : DifferentiableAt ℝ f z)
    (hdual : ‖(fderiv ℝ f z).comp (A.symm : ℂ →L[ℝ] ℂ)‖ ≤ 1) (hγ0 : γ 0 = z)
    (hspeed : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖A (γ t - z)‖ ≤ (1 + ε) * t)
    (hdec : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (γ t) = f z - t) :
    ∃ v, HasDerivWithinAt γ v (Ici 0) 0 ∧ ‖A v‖ = 1 := by
  set L : ℂ →L[ℝ] ℝ := (fderiv ℝ f z).comp (A.symm : ℂ →L[ℝ] ℂ) with hL
  set g : ℂ := -(InnerProductSpace.toDual ℝ ℂ).symm L with hg
  have hgL : ∀ x, inner ℝ g x = -L x := fun x => by
    rw [hg, inner_neg_left, InnerProductSpace.toDual_symm_apply]
  have hgn : ‖g‖ ≤ 1 := by
    rw [hg, norm_neg, LinearIsometryEquiv.norm_map]
    exact hdual
  have hO : (fun t => γ t - z) =O[𝓝[>] 0] fun t : ℝ => t := by
    refine IsBigO.of_bound (‖(A.symm : ℂ →L[ℝ] ℂ)‖ * 2) ?_
    filter_upwards [hspeed 1 one_pos, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    have h1 := (A.symm : ℂ →L[ℝ] ℂ).le_opNorm (A (γ t - z))
    rw [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] at h1
    rw [Real.norm_of_nonneg ht0.le, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  set w : ℝ → ℂ := fun t => t⁻¹ • A (γ t - z) with hw
  have hAw : ∀ t, A.symm (w t) = t⁻¹ • (γ t - z) := fun t => by
    rw [hw, map_smul, A.symm_apply_apply]
  have h1 : Tendsto (fun t => inner ℝ g (w t)) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_fderiv_slope hf hO hdec).neg
    rw [neg_neg] at h
    refine h.congr fun t => ?_
    rw [hgL, hL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hAw, map_smul,
      smul_eq_mul]
  have hwg : Tendsto w (𝓝[>] 0) (𝓝 g) := by
    refine tendsto_of_inner hgn (fun ε hε => ?_) h1
    filter_upwards [hspeed ε hε, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    rw [hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), inv_mul_le_iff₀ ht0, mul_comm t]
    exact ht
  have hg1 : ‖g‖ = 1 := by
    have h2 : Tendsto (fun t => inner ℝ g (w t)) (𝓝[>] 0) (𝓝 (inner ℝ g g)) :=
      tendsto_const_nhds.inner hwg
    have h3 := tendsto_nhds_unique h2 h1
    rw [real_inner_self_eq_norm_sq] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  refine ⟨A.symm g, ?_, by rw [A.apply_symm_apply, hg1]⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_diff_zero]
  refine ((A.symm.continuous.tendsto g).comp hwg).congr fun t => ?_
  rw [Function.comp_apply, hAw, slope_def_module, sub_zero, hγ0]

/-- Along a Lipschitz curve, a linear functional grows at most at the a.e. rate of its
derivative. -/
theorem clm_sub_le {γ : ℝ → ℂ} {C : NNReal} {t M : ℝ} (ht : 0 ≤ t)
    (hγ : LipschitzOnWith C γ (Icc 0 t)) (L : ℂ →L[ℝ] ℝ)
    (h : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), L (deriv γ s) ≤ M) : L (γ t - γ 0) ≤ M * t := by
  have hφ : LipschitzOnWith (‖L‖₊ * C) (fun s => L (γ s)) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact L.lipschitzWith.comp_lipschitzOnWith hγ
  have hac := hφ.absolutelyContinuousOnInterval
  have hd : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), deriv (fun s => L (γ s)) s ≤ M := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
    have hdiff := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (hγ.ae_differentiableWithinAt_real measurableSet_Icc)
    filter_upwards [h, hdiff, ae_restrict_mem measurableSet_Ioo] with s hs hsd hsm
    have hs' := (hsd.differentiableAt (Icc_mem_nhds hsm.1 hsm.2)).hasDerivAt
    exact (L.hasFDerivAt.comp_hasDerivAt s hs').deriv.trans_le hs
  calc L (γ t - γ 0) = ∫ s in (0 : ℝ)..t, deriv (fun s => L (γ s)) s := by
        rw [hac.integral_deriv_eq_sub, map_sub]
    _ ≤ ∫ _ in (0 : ℝ)..t, M := intervalIntegral.integral_mono_ae_restrict ht
        hac.intervalIntegrable_deriv intervalIntegrable_const hd
    _ = M * t := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- **Speed at the start.** If the metric `‖B(w) ·‖` is continuous at `z`, a Lipschitz curve from
`z` whose speed is at most one a.e. leaves `z` at most at unit speed for `B z`, to first order. -/
theorem speed_of_continuousAt {B : ℂ → ℂ →L[ℝ] ℂ} {z : ℂ} {γ : ℝ → ℂ} {C : NNReal} {T : ℝ}
    (hB : ContinuousAt B z) (hT : 0 < T) (hγ0 : γ 0 = z) (hγ : LipschitzOnWith C γ (Icc 0 T))
    (hunit : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖B (γ t) (deriv γ t)‖ ≤ 1) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖B z (γ t - z)‖ ≤ (1 + ε) * t := by
  intro ε hε
  have hC : 0 < (C : ℝ) + 1 := by positivity
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hc : ContinuousWithinAt (fun s => B (γ s)) (Icc 0 T) 0 :=
    ContinuousAt.comp_continuousWithinAt (by rwa [hγ0]) (hγ.continuousOn 0 h0)
  obtain ⟨r, hr, hnear⟩ := Metric.continuousWithinAt_iff.1 hc (ε / (C + 1)) (div_pos hε hC)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (lt_min hr hT))] with t (ht0 : 0 < t) ht
  have htr := ht.trans_le (min_le_left _ _)
  have htT := ht.trans_le (min_le_right _ _)
  set u := B z (γ t - z) with hu
  have key : ((innerSL ℝ u).comp (B z)) (γ t - γ 0) ≤ ‖u‖ * (1 + ε) * t := by
    refine clm_sub_le ht0.le (hγ.mono (Icc_subset_Icc_right htT.le)) _ ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT.le) hunit,
      ae_restrict_mem measurableSet_Ioo] with s hs hsm
    have hsT := hsm.2.trans htT
    have h1 : ‖B (γ s) - B z‖ ≤ ε / (C + 1) := by
      have := hnear ⟨hsm.1.le, hsT.le⟩ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hsm.1]; exact hsm.2.trans htr)
      rw [dist_eq_norm, hγ0] at this
      exact this.le
    have h2 : ‖deriv γ s‖ ≤ C := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hsm.1 hsT) hγ
    have h3 : ‖B z (deriv γ s)‖ ≤ 1 + ε :=
      calc ‖B z (deriv γ s)‖ = ‖B (γ s) (deriv γ s) - (B (γ s) - B z) (deriv γ s)‖ := by simp
        _ ≤ ‖B (γ s) (deriv γ s)‖ + ‖(B (γ s) - B z) (deriv γ s)‖ := norm_sub_le _ _
        _ ≤ 1 + ε / (C + 1) * C := add_le_add hs ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)))
        _ ≤ 1 + ε / (C + 1) * (C + 1) := by gcongr; linarith
        _ = 1 + ε := by rw [div_mul_cancel₀ _ hC.ne']
    exact (real_inner_le_norm u _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
  have h4 : ((innerSL ℝ u).comp (B z)) (γ t - γ 0) = ‖u‖ * ‖u‖ := by
    rw [hγ0, ContinuousLinearMap.comp_apply, ← hu, innerSL_apply_apply,
      real_inner_self_eq_norm_mul_norm]
  rcases (norm_nonneg u).eq_or_lt with h | h
  · rw [← h]; positivity
  · rw [h4, mul_assoc] at key
    exact le_of_mul_le_mul_left key h

/-- **Initial velocity in a continuous metric.** `exists_velocity` for a metric `‖A(w) ·‖` that is
continuous at the starting point, and a Lipschitz curve whose speed is at most one a.e. -/
theorem exists_velocity_of_continuousAt {A : ℂ → (ℂ ≃L[ℝ] ℂ)} {f : ℂ → ℝ} {z : ℂ}
    {γ : ℝ → ℂ} {C : NNReal} {T : ℝ}
    (hA : ContinuousAt (fun w => (A w : ℂ →L[ℝ] ℂ)) z) (hf : DifferentiableAt ℝ f z)
    (hdual : ‖(fderiv ℝ f z).comp ((A z).symm : ℂ →L[ℝ] ℂ)‖ ≤ 1)
    (hT : 0 < T) (hγ0 : γ 0 = z) (hγ : LipschitzOnWith C γ (Icc 0 T))
    (hunit : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖A (γ t) (deriv γ t)‖ ≤ 1)
    (hdec : ∀ t ∈ Icc 0 T, f (γ t) = f z - t) :
    ∃ v, HasDerivWithinAt γ v (Ici 0) 0 ∧ ‖A z v‖ = 1 :=
  exists_velocity hf hdual hγ0 (speed_of_continuousAt hA hT hγ0 hγ hunit) (by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht using hdec t ⟨ht.1.le, ht.2.le⟩)

/-- **A fan from paths without assumed velocities.** The fields `v`, `hasDeriv`, `unit` and
`disjoint` of a `GeodesicFan` follow from the others if the `f i` are differentiable at `z`, the
paths leave `z` at most at unit speed to first order (see `speed_of_continuousAt`), and every
`f i` changes at most at unit rate along every path. -/
theorem fan_of_speed {n : ℕ} {A : ℂ ≃L[ℝ] ℂ} {f : ℕ → ℂ → ℝ} {z : ℂ} {T : ℕ → ℝ}
    {γ : ℕ → ℝ → ℂ} (hf : ∀ i < n, DifferentiableAt ℝ (f i) z)
    (T_pos : ∀ i < n, 0 < T i) (start : ∀ i < n, γ i 0 = z)
    (speed : ∀ i < n, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖A (γ i t - z)‖ ≤ (1 + ε) * t)
    (dec : ∀ i < n, ∀ t ∈ Icc 0 (T i), f i (γ i t) = f i z - t)
    (rate : ∀ i < n, ∀ j < n, ∀ a ∈ Icc 0 (T j), ∀ b ∈ Icc 0 (T j),
      |f i (γ j a) - f i (γ j b)| ≤ |a - b|)
    (cont : ∀ i < n, ContinuousOn (γ i) (Icc 0 (T i))) (mem_ball : ‖z‖ < 1)
    (inside : ∀ i < n, ∀ t ∈ Ico 0 (T i), ‖γ i t‖ ≤ 1)
    (finish : ∀ i < n, γ i (T i) = exp ((((i : ℝ) * (2 * π / n) : ℝ) : ℂ) * I))
    (dual : ∀ i < n, ‖(fderiv ℝ (f i) z).comp (A.symm : ℂ →L[ℝ] ℂ)‖ ≤ 1) :
    Nonempty (GeodesicFan n A f z) := by
  choose! v hv using fun i (hi : i < n) => exists_velocity (hf i hi) (dual i hi) (start i hi)
    (speed i hi) (by
      filter_upwards [Ioo_mem_nhdsGT (T_pos i hi)] with t ht using
        dec i hi t ⟨ht.1.le, ht.2.le⟩)
  exact ⟨{ T, γ, v, T_pos, start, dec, cont, mem_ball, inside, finish, dual
           hasDeriv := fun i hi => (hv i hi).1
           unit := fun i hi => (hv i hi).2
           disjoint := disjoint_of_rate hf start (fun i hi => (hv i hi).1)
             (fun i hi => (hv i hi).2) dec dual rate }⟩

/-! ### The dual norm of a distance function -/

/-- **Dual norm of a distance function.** If `f` is differentiable at `z` and changes there at most
at unit rate for the frame `A`, to first order, then `d_z f` has dual norm at most one. -/
theorem dual_of_lip {A : ℂ ≃L[ℝ] ℂ} {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hlip : ∀ ε > 0, ∀ᶠ w in 𝓝 z, |f w - f z| ≤ (1 + ε) * ‖A (w - z)‖) :
    ‖(fderiv ℝ f z).comp (A.symm : ℂ →L[ℝ] ℂ)‖ ≤ 1 := by
  have hz : A.symm (A z) = z := A.symm_apply_apply z
  have hf' : HasFDerivAt f (fderiv ℝ f z) (A.symm (A z)) := by rw [hz]; exact hf.hasFDerivAt
  have hc : Tendsto A.symm (𝓝 (A z)) (𝓝 z) := by
    have := A.symm.continuous.tendsto (A z)
    rwa [hz] at this
  refine le_of_forall_pos_le_add fun ε hε =>
    (hf'.comp (A z) A.symm.hasFDerivAt).le_of_lip' (by positivity) ?_
  filter_upwards [hc.eventually (hlip ε hε)] with y hy
  rw [map_sub, A.apply_symm_apply] at hy
  rw [Function.comp_apply, Function.comp_apply, hz]
  exact hy

/-- **Unit rate at a point of continuity.** If the metric `‖A(w) ·‖` is continuous at `z`, and `f`
changes along short segments from `z` at most by their length, then `f` changes at `z` at most at
unit rate for `A z`, to first order. -/
theorem lip_of_continuousAt {A : ℂ → (ℂ ≃L[ℝ] ℂ)} {f : ℂ → ℝ} {z : ℂ}
    (hA : ContinuousAt (fun w => (A w : ℂ →L[ℝ] ℂ)) z)
    (hseg : ∀ᶠ w in 𝓝 z, |f w - f z| ≤ ∫ s in (0 : ℝ)..1, ‖A (z + s • (w - z)) (w - z)‖) :
    ∀ ε > 0, ∀ᶠ w in 𝓝 z, |f w - f z| ≤ (1 + ε) * ‖A z (w - z)‖ := by
  intro ε hε
  set N := ‖((A z).symm : ℂ →L[ℝ] ℂ)‖
  have hN : 0 < N + 1 := by positivity
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.1 hA (ε / (N + 1)) (div_pos hε hN)
  filter_upwards [hseg, Metric.ball_mem_nhds z hr] with w hw hwr
  rw [Metric.mem_ball, dist_eq_norm] at hwr
  have hu : ‖w - z‖ ≤ N * ‖A z (w - z)‖ := by
    simpa using ((A z).symm : ℂ →L[ℝ] ℂ).le_opNorm (A z (w - z))
  have key : ∀ s ∈ uIoc (0 : ℝ) 1,
      ‖‖A (z + s • (w - z)) (w - z)‖‖ ≤ (1 + ε) * ‖A z (w - z)‖ := fun s hs => by
    rw [uIoc_of_le zero_le_one] at hs
    have hd : dist (z + s • (w - z)) z < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hwr
    have h1 : ‖(A (z + s • (w - z)) : ℂ →L[ℝ] ℂ) - A z‖ ≤ ε / (N + 1) := by
      rw [← dist_eq_norm]
      exact (hnear hd).le
    rw [norm_norm]
    calc ‖A (z + s • (w - z)) (w - z)‖
        = ‖A z (w - z) + ((A (z + s • (w - z)) : ℂ →L[ℝ] ℂ) - A z) (w - z)‖ := by simp
      _ ≤ ‖A z (w - z)‖ + ‖((A (z + s • (w - z)) : ℂ →L[ℝ] ℂ) - A z) (w - z)‖ := norm_add_le _ _
      _ ≤ ‖A z (w - z)‖ + ε / (N + 1) * (N * ‖A z (w - z)‖) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul h1 hu (norm_nonneg _) (by positivity))
      _ ≤ ‖A z (w - z)‖ + ε / (N + 1) * ((N + 1) * ‖A z (w - z)‖) := by gcongr; linarith
      _ = (1 + ε) * ‖A z (w - z)‖ := by field_simp
  have h := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [sub_zero, abs_one, mul_one] at h
  exact hw.trans ((le_abs_self _).trans h)

/-- **Dual norm in a continuous metric.** The `dual` field of a `GeodesicFan` for a metric
`‖A(w) ·‖` that varies: it is enough that the metric is continuous at `z`, and that `f` changes
along short segments from `z` at most by their length, as the distance to a point does. -/
theorem dual_of_continuousAt {A : ℂ → (ℂ ≃L[ℝ] ℂ)} {f : ℂ → ℝ} {z : ℂ}
    (hA : ContinuousAt (fun w => (A w : ℂ →L[ℝ] ℂ)) z) (hf : DifferentiableAt ℝ f z)
    (hseg : ∀ᶠ w in 𝓝 z, |f w - f z| ≤ ∫ s in (0 : ℝ)..1, ‖A (z + s • (w - z)) (w - z)‖) :
    ‖(fderiv ℝ f z).comp ((A z).symm : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
  dual_of_lip hf (lip_of_continuousAt hA hseg)

/-- **A fan from shortest paths.** Let the metric `‖A(w) ·‖` be continuous at a point `z` of the
open disk. Let every `f i` be differentiable at `z`, vanish at `pᵢ`, and change along every
Lipschitz curve in the closed disk at most by the length of the curve, as the distance to `pᵢ`
does. If for every `i < n` a curve of speed at most one runs from `z` to `pᵢ` in the closed disk in
time `f i z`, then these curves form a fan at `z`.

`hlen` writes the length as a Bochner integral, which is `0` if the speed is not integrable. So it
says what is meant if the speed is integrable along Lipschitz curves, for example if the metric is
continuous on the closed disk. -/
theorem fan_of_shortest {n : ℕ} {A : ℂ → (ℂ ≃L[ℝ] ℂ)} {f : ℕ → ℂ → ℝ} {z : ℂ}
    {γ : ℕ → ℝ → ℂ} {C : NNReal} (hz : ‖z‖ < 1)
    (hA : ContinuousAt (fun w => (A w : ℂ →L[ℝ] ℂ)) z)
    (hf : ∀ i < n, DifferentiableAt ℝ (f i) z) (hpos : ∀ i < n, 0 < f i z)
    (hlen : ∀ i < n, ∀ (η : ℝ → ℂ) (K : NNReal) (a b : ℝ), a ≤ b →
      LipschitzOnWith K η (Icc a b) → (∀ t ∈ Icc a b, ‖η t‖ ≤ 1) →
        |f i (η b) - f i (η a)| ≤ ∫ t in a..b, ‖A (η t) (deriv η t)‖)
    (hzero : ∀ i < n, f i (exp ((((i : ℝ) * (2 * π / n) : ℝ) : ℂ) * I)) = 0)
    (hγ : ∀ i < n, LipschitzOnWith C (γ i) (Icc 0 (f i z)))
    (start : ∀ i < n, γ i 0 = z)
    (finish : ∀ i < n, γ i (f i z) = exp ((((i : ℝ) * (2 * π / n) : ℝ) : ℂ) * I))
    (inside : ∀ i < n, ∀ t ∈ Icc 0 (f i z), ‖γ i t‖ ≤ 1)
    (speed : ∀ i < n, ∀ᵐ t ∂(volume.restrict (Ioo 0 (f i z))),
      ‖A (γ i t) (deriv (γ i) t)‖ ≤ 1) :
    Nonempty (GeodesicFan n (A z) f z) := by
  -- along a path of speed at most one, every `f i` changes at most at unit rate
  have rate' : ∀ i < n, ∀ j < n, ∀ a ∈ Icc 0 (f j z), ∀ b ∈ Icc 0 (f j z), a ≤ b →
      |f i (γ j b) - f i (γ j a)| ≤ b - a := fun i hi j hj a ha b hb hab => by
    have hsub : Icc a b ⊆ Icc 0 (f j z) := Icc_subset_Icc ha.1 hb.2
    refine (hlen i hi (γ j) C a b hab ((hγ j hj).mono hsub) fun t ht =>
      inside j hj t (hsub ht)).trans ((le_abs_self _).trans ?_)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a) (b := b) (C := 1)
      (f := fun t => ‖A (γ j t) (deriv (γ j) t)‖) (by
        have h1 := (ae_restrict_iff' measurableSet_Ioo).1 (speed j hj)
        filter_upwards [h1, Measure.ae_ne volume (f j z)] with t ht htne htm
        rw [uIoc_of_le hab] at htm
        rw [norm_norm]
        exact ht ⟨ha.1.trans_lt htm.1, lt_of_le_of_ne (htm.2.trans hb.2) htne⟩)
    rwa [one_mul, abs_of_nonneg (sub_nonneg.2 hab)] at h
  have rate : ∀ i < n, ∀ j < n, ∀ a ∈ Icc 0 (f j z), ∀ b ∈ Icc 0 (f j z),
      |f i (γ j a) - f i (γ j b)| ≤ |a - b| := fun i hi j hj a ha b hb => by
    rcases le_total a b with h | h
    · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 h)]
      exact rate' i hi j hj a ha b hb h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact rate' i hi j hj b hb a ha h
  refine fan_of_speed (T := fun i => f i z) (γ := γ) hf hpos start
    (fun i hi => speed_of_continuousAt hA (hpos i hi) (start i hi) (hγ i hi) (speed i hi))
    (fun i hi t ht => ?_) rate (fun i hi => (hγ i hi).continuousOn) hz
    (fun i hi t ht => inside i hi t ⟨ht.1, ht.2.le⟩) finish
    (fun i hi => dual_of_continuousAt hA (hf i hi) ?_)
  · -- `f i` runs from `f i z` to `0` in time `f i z`, so it drops at unit rate
    have h1 := rate' i hi i hi 0 ⟨le_rfl, (hpos i hi).le⟩ t ht ht.1
    have h2 := rate' i hi i hi t ht (f i z) ⟨(hpos i hi).le, le_rfl⟩ ht.2
    rw [start i hi] at h1
    rw [finish i hi, hzero i hi] at h2
    linarith [(abs_le.1 h1).1, (abs_le.1 h2).1]
  · -- short segments from `z` stay in the disk
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
    have hη : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z + s • (w - z)) (w - z) s := fun s => by
      simpa using ((hasDerivAt_id' s).smul_const (w - z)).const_add z
    have hl : LipschitzOnWith ‖w - z‖₊ (fun s : ℝ => z + s • (w - z)) (Icc 0 1) :=
      (LipschitzWith.of_dist_le_mul fun a b => by
        rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, mul_comm, Real.dist_eq]
        rfl).lipschitzOnWith
    have h := hlen i hi _ _ 0 1 zero_le_one hl fun t ht => by
      have := (convex_ball (0 : ℂ) 1).add_smul_sub_mem (mem_ball_zero_iff.2 hz) hw ht
      exact (mem_ball_zero_iff.1 this).le
    have hd : deriv (fun s : ℝ => z + s • (w - z)) = fun _ => w - z :=
      funext fun s => (hη s).deriv
    rw [hd] at h
    simpa only [one_smul, zero_smul, add_zero, add_sub_cancel] using h

/-! ### From a fan to the gradients -/

/-- **Initial direction.** A curve with right derivative `v ≠ 0` at its start `z` leaves `z`
in the direction `e^{i arg v}`. -/
theorem tendsto_dir {γ : ℝ → ℂ} {v z : ℂ} (hv : v ≠ 0) (hγ0 : γ 0 = z)
    (hγ : HasDerivWithinAt γ v (Ici 0) 0) :
    Tendsto (fun t => (γ t - z) / (‖γ t - z‖ : ℂ)) (𝓝[>] 0) (𝓝 (exp (arg v * I))) := by
  have hs := hasDerivWithinAt_iff_tendsto_slope.1 hγ
  rw [Ici_diff_zero] at hs
  have hnv : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
  have hcont : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) v :=
    continuousAt_id.div (continuous_ofReal.comp continuous_norm).continuousAt hnv
  have h1 := hcont.tendsto.comp hs
  have hval : v / (‖v‖ : ℂ) = exp (arg v * I) := by
    rw [div_eq_iff hnv, mul_comm]; exact (norm_mul_exp_arg_mul_I v).symm
  rw [hval] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hti : (t⁻¹ : ℝ) ≠ 0 := inv_ne_zero ht.ne'
  simp only [Function.comp_apply, slope_def_module, sub_zero, hγ0]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht), Complex.real_smul]
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast hti)]

theorem tendsto_mul_nhdsGT {T : ℝ} (hT : 0 < T) :
    Tendsto (fun t : ℝ => T * t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht => mul_pos hT ht⟩
  have : Tendsto (fun t : ℝ => T * t) (𝓝 0) (𝓝 (T * 0)) :=
    (continuous_const.mul continuous_id).tendsto 0
  rw [mul_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **`hgrad` at one point.** A fan of shortest paths gives the ordered frame-gradient form
of the distance functions at `z`. -/
theorem hgrad_of_fan {n : ℕ} (hn : 0 < n) {A : ℂ ≃L[ℝ] ℂ} {f : ℕ → ℂ → ℝ} {z : ℂ}
    (F : GeodesicFan n A f z) (hf : ∀ i < n, DifferentiableAt ℝ (f i) z) :
    ∃ ψ : ℕ → ℝ, (∀ i j, i < j → j < n → ψ i ≤ ψ j) ∧ (∀ i < n, ψ i ≤ ψ 0 + 2 * π) ∧
      ∀ i < n, ∀ u, fderiv ℝ (f i) z u =
        -((exp (frameAngle (A : ℂ →L[ℝ] ℂ) (ψ i) * I)).re * ((A : ℂ →L[ℝ] ℂ) u).re +
          (exp (frameAngle (A : ℂ →L[ℝ] ℂ) (ψ i) * I)).im * ((A : ℂ →L[ℝ] ℂ) u).im) := by
  set α : ℕ → ℝ → ℂ := fun i t => F.γ i (F.T i * t) with hα
  set θ : ℕ → ℝ := fun i => (i : ℝ) * (2 * π / n) with hθdef
  have hv0 : ∀ i < n, F.v i ≠ 0 := fun i hi h => by
    have := F.unit i hi
    rw [h, map_zero, norm_zero] at this
    exact zero_ne_one this
  -- the reparametrized times stay in `(0, Tᵢ]`
  have hmem : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, F.T i * t ∈ Ioc 0 (F.T i) := by
    intro i hi t ht
    have hT := F.T_pos i hi
    exact ⟨mul_pos hT ht.1, by nlinarith [ht.2]⟩
  have hmemo : ∀ i < n, ∀ t ∈ Ioo (0 : ℝ) 1, F.T i * t ∈ Ico 0 (F.T i) := by
    intro i hi t ht
    have hT := F.T_pos i hi
    exact ⟨(mul_pos hT ht.1).le, by nlinarith [ht.2]⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hstep : 0 < 2 * π / n := div_pos Real.two_pi_pos hn'
  obtain ⟨ψ, hψeq, hmono, hwrap⟩ := PlanarMobius.dir_order_at_closed F.mem_ball α θ
    (fun i => arg (F.v i))
    (fun i hi => (F.cont i hi).comp (continuous_const.mul continuous_id).continuousOn
      fun t ht => Ioc_subset_Icc_self (hmem i hi t ht))
    (fun i hi t ht => by
      rcases lt_or_eq_of_le ht.2 with h | h
      · exact F.inside i hi _ (hmemo i hi t ⟨ht.1, h⟩)
      · simp only [α, h, mul_one, F.finish i hi, norm_exp_ofReal_mul_I, le_refl])
    (fun i hi t ht h => by
      have hd := F.dec i hi _ (Ioc_subset_Icc_self (hmem i hi t ht))
      simp only [α] at h
      rw [h] at hd
      have := (hmem i hi t ht).1
      linarith)
    (fun i hi => (tendsto_dir (hv0 i hi) (F.start i hi) (F.hasDeriv i hi)).comp
      (tendsto_mul_nhdsGT (F.T_pos i hi)))
    (fun i hi => by
      have hc := (F.hasDeriv i hi).continuousWithinAt
      rw [ContinuousWithinAt, F.start i hi] at hc
      exact hc.comp ((tendsto_mul_nhdsGT (F.T_pos i hi)).mono_right
        (nhdsWithin_mono _ Ioi_subset_Ici_self)))
    (fun i hi => by simp only [α, mul_one, θ]; exact F.finish i hi)
    (fun i hi j hj hij s hs t ht =>
      F.disjoint i hi j hj (fun h => hij (congrArg (fun w => exp (arg w * I)) h))
        _ (hmem i hi s hs) _ (hmem j hj t ht))
    (fun i j hij _ => by
      simp only [θ]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) hstep)
    (fun i hi => by
      simp only [θ, Nat.cast_zero, zero_mul, zero_add]
      have : (i : ℝ) < n := by exact_mod_cast hi
      calc (i : ℝ) * (2 * π / n) < n * (2 * π / n) := mul_lt_mul_of_pos_right this hstep
        _ = 2 * π := by field_simp)
  refine ⟨ψ, hmono, hwrap, fun i hi u => ?_⟩
  have hAv : (A : ℂ →L[ℝ] ℂ) (F.v i) = exp (frameAngle (A : ℂ →L[ℝ] ℂ) (ψ i) * I) := by
    refine frame_unit (s := ‖F.v i‖) (norm_pos_iff.2 (hv0 i hi)) ?_ ?_
    · rw [hψeq i hi]; exact (norm_mul_exp_arg_mul_I (F.v i)).symm
    · simpa using F.unit i hi
  have hlin : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), f i (F.γ i t) = f i z - t := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (F.T_pos i hi))] with t ht0 htT
    exact F.dec i hi t ⟨ht0, htT.le⟩
  have key := IvanovFrameGradient.fderiv_eq_frame A (hf i hi) (F.dual i hi) (F.unit i hi)
    (F.start i hi) (F.hasDeriv i hi) hlin u
  have hAv' : A (F.v i) = exp (frameAngle (A : ℂ →L[ℝ] ℂ) (ψ i) * I) := by simpa using hAv
  rw [key, hAv', Complex.inner]
  simp only [ContinuousLinearEquiv.coe_coe, mul_re, conj_re, conj_im]
  ring

/-- **Ivanov's sharp filling bound for disk models, from shortest paths.** If at a.e. point of
the disk there are fans of shortest paths to the boundary points (for every `n ≥ 2`), the
Riemannian area `∫_box det A(chart x)·(1 - r)` is at least `2π`. -/
theorem two_pi_le_area_of_geodesics (A : ℂ → (ℂ ≃L[ℝ] ℂ))
    (hA : ∀ᵐ x ∂(volume.restrict IvanovPolar.box),
      IsPositive ((A (chart x) : ℂ →L[ℝ] ℂ)))
    {K : NNReal} (f : ℕ → ℕ → ℂ → ℝ)
    (hL : ∀ n, 2 ≤ n → ∀ i ≤ n, LipschitzWith K (f n i))
    (hb : ∀ n, 2 ≤ n → ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * π),
      f n i (exp (θ * I)) = IvanovPeriodic.cdist (θ - i * (2 * π / n)))
    (hfn : ∀ n, 2 ≤ n → f n n = f n 0)
    (hfan : ∀ n, 2 ≤ n → ∀ᵐ x ∂(volume.restrict IvanovPolar.box), x.2 ∈ Ioo (0 : ℝ) 1 →
      Nonempty (GeodesicFan n (A (chart x)) (f n) (chart x)))
    (hρ : IntegrableOn (fun x : ℝ × ℝ => detC ((A (chart x) : ℂ →L[ℝ] ℂ)) * (1 - x.2))
      IvanovPolar.box) :
    2 * π ≤ ∫ x in IvanovPolar.box, detC ((A (chart x) : ℂ →L[ℝ] ℂ)) * (1 - x.2) :=
  two_pi_le_area_of_frames (fun z => (A z : ℂ →L[ℝ] ℂ)) hA f hL hb hfn
    (fun n hn => (hfan n hn).mono fun x hx hr hd =>
      (hx hr).elim fun F => hgrad_of_fan (by omega) F hd) hρ

end IvanovGeodesicFan
