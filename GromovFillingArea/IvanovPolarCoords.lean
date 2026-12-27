/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovDiskModel
public import GromovFillingArea.IvanovFrameGradient
public import GromovFillingArea.IvanovRademacher

/-!
# Coordinates, distance functions and directions on a Riemannian disk

For `D : RiemannianDisk M`:

* `coord_mem`, `Φ_coord`, `coord_Φ`, `continuousOn_coord`: the chart is a homeomorphism.
* `lipschitz_retr`, `exists_lipschitz`, `fam_boundary`, `fam_self`: the distance functions
  read in the chart are uniformly Lipschitz with the circle distance as boundary values.
* `exists_hasDir`: at an interior point `z` where `d(p, ·)` is differentiable, all shortest
  paths to `p` leave `z` in one direction, minus the gradient of `d(p, ·)`.
* `integrable_det`: the area density is integrable on the polar box.
-/

open Set Filter Topology Complex Real MeasureTheory Metric IvanovFrameOrder
open IvanovCyclicAssembly IvanovPolarChart Asymptotics

@[expose] public section

noncomputable section

namespace IvanovDisk

namespace RiemannianDisk

/-! ### The radial retraction -/

theorem retr_mem (z : ℂ) : retr z ∈ closedBall (0 : ℂ) 1 := by
  have h : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mem_closedBall_zero_iff, retr, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h,
    inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _

theorem retr_eq {z : ℂ} (hz : ‖z‖ ≤ 1) : retr z = z := by
  simp [retr, max_eq_left hz]

theorem lipschitz_retr : LipschitzWith 2 retr := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [dist_eq_norm, dist_eq_norm]
  set m := max 1 ‖z‖ with hm
  set k := max 1 ‖w‖ with hk
  have hm1 : 1 ≤ m := le_max_left _ _
  have hk1 : 1 ≤ k := le_max_left _ _
  have hwk : ‖w‖ ≤ k := le_max_right _ _
  have hmk : |k - m| ≤ ‖z - w‖ := by
    have h1 : |‖w‖ - ‖z‖| ≤ ‖z - w‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le z w
    have h2 := abs_le.1 h1
    have h3 := norm_nonneg (z - w)
    rw [abs_le]
    constructor
    · have : m ≤ k + ‖z - w‖ :=
        max_le (by linarith) (by linarith)
      linarith
    · have : k ≤ m + ‖z - w‖ :=
        max_le (by linarith) (by linarith [le_max_right 1 ‖z‖])
      linarith
  have hsplit : retr z - retr w = (m⁻¹ : ℝ) • (z - w) + (m⁻¹ - k⁻¹ : ℝ) • w := by
    simp only [retr, ← hm, ← hk, smul_sub, sub_smul]; abel
  have hinv : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  have hinv0 : 0 ≤ m⁻¹ := by positivity
  have h2 : |m⁻¹ - k⁻¹| * ‖w‖ ≤ ‖z - w‖ := by
    have e : m⁻¹ - k⁻¹ = m⁻¹ * k⁻¹ * (k - m) := by field_simp
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    have h3 : k⁻¹ * ‖w‖ ≤ 1 := by
      rw [inv_mul_le_iff₀ (by linarith)]; linarith
    calc m⁻¹ * k⁻¹ * |k - m| * ‖w‖ = m⁻¹ * (k⁻¹ * ‖w‖) * |k - m| := by ring
      _ ≤ 1 * 1 * |k - m| := by gcongr
      _ ≤ _ := by linarith
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hinv0]
  have : m⁻¹ * ‖z - w‖ ≤ 1 * ‖z - w‖ := by gcongr
  push_cast
  linarith

variable {M : Type*} [MetricSpace M] (D : RiemannianDisk M)

/-! ### The chart as a homeomorphism -/

theorem coord_mem (x : M) : D.coord x ∈ closedBall (0 : ℂ) 1 :=
  Function.invFunOn_mem (D.surj (mem_univ x))

theorem Φ_coord (x : M) : D.Φ (D.coord x) = x :=
  Function.invFunOn_eq (D.surj (mem_univ x))

theorem coord_Φ {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : D.coord (D.Φ z) = z :=
  D.inj (D.coord_mem _) hz (D.Φ_coord _)

theorem continuousOn_coord : Continuous D.coord := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  set g : closedBall (0 : ℂ) 1 → M := fun z => D.Φ z
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.1 D.lip.continuousOn
  have hs : Function.Surjective g := fun x => ⟨⟨D.coord x, D.coord_mem x⟩, D.Φ_coord x⟩
  refine (hg.isClosedMap.isQuotientMap hg hs).continuous_iff.2 ?_
  exact continuous_subtype_val.congr fun z => (D.coord_Φ z.2).symm

/-! ### The distance functions -/

theorem exists_lipschitz : ∃ K' : NNReal, ∀ p, LipschitzWith K' (D.distTo p) := by
  refine ⟨D.K * 2, fun p => LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  have h1 := D.lip.dist_le_mul _ (retr_mem z) _ (retr_mem w)
  have h2 := lipschitz_retr.dist_le_mul z w
  calc dist (D.distTo p z) (D.distTo p w) ≤ dist (D.Φ (retr z)) (D.Φ (retr w)) := by
        rw [Real.dist_eq]; exact abs_dist_sub_le _ _ _
    _ ≤ D.K * dist (retr z) (retr w) := h1
    _ ≤ D.K * ((2 : NNReal) * dist z w) := by gcongr
    _ = _ := by push_cast; ring

theorem distTo_eq (p : M) {z : ℂ} (hz : ‖z‖ ≤ 1) : D.distTo p z = dist (D.Φ z) p := by
  rw [distTo, retr_eq hz]

theorem fam_boundary (n i : ℕ) (θ : ℝ) :
    D.fam n i (exp (θ * I)) = IvanovPeriodic.cdist (θ - i * (2 * π / n)) := by
  rw [fam, D.distTo_eq _ (norm_exp_ofReal_mul_I θ).le, bpt, D.boundary]

theorem fam_self {n : ℕ} (hn : 1 ≤ n) : D.fam n n = D.fam n 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h : D.bpt (n * (2 * π / n)) = D.bpt ((0 : ℕ) * (2 * π / n)) := by
    rw [mul_div_cancel₀ _ hn0]
    simp [bpt, exp_two_pi_mul_I]
  rw [fam, fam, h]

/-! ### The infinitesimal metric -/

theorem isLittleO_dist {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (fun w => dist (D.Φ w) (D.Φ z) - ‖D.A z (w - z)‖) =o[𝓝 z] fun w => w - z := by
  refine isLittleO_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := D.infinitesimal z hz ε hε
  filter_upwards [ball_mem_nhds z hδ] with w hw
  rw [Real.norm_eq_abs]
  exact h w hw z (mem_ball_self hδ)

/-- The metric derivative along a line is the norm `‖A z ·‖`. -/
theorem tendsto_dist_line {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (u : ℂ) :
    Tendsto (fun t : ℝ => dist (D.Φ (z + t • u)) (D.Φ z) / t) (𝓝[>] 0) (𝓝 ‖D.A z u‖) := by
  have hg : Tendsto (fun t : ℝ => z + t • u) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun t : ℝ => z + t • u := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hO : (fun t : ℝ => z + t • u - z) =O[𝓝[>] 0] fun t : ℝ => t :=
    IsBigO.of_bound ‖u‖ (Eventually.of_forall fun t => by
      rw [add_sub_cancel_left, norm_smul, mul_comm])
  have h := (((D.isLittleO_dist hz).comp_tendsto hg).trans_isBigO hO).tendsto_div_nhds_zero
  have h' := h.add_const ‖D.A z u‖
  rw [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  simp only [Function.comp, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht]
  field_simp
  ring

theorem eventually_line_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (u : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • u ∈ ball (0 : ℂ) 1 := by
  have hc : Continuous fun t : ℝ => z + t • u := by fun_prop
  have : Tendsto (fun t : ℝ => z + t • u) (𝓝[>] 0) (𝓝 z) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact this.eventually (isOpen_ball.mem_nhds hz)

theorem norm_A_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (u : ℂ) : ‖D.A z u‖ ≤ D.K * ‖u‖ := by
  refine le_of_tendsto (D.tendsto_dist_line hz u) ?_
  filter_upwards [eventually_line_mem hz u, self_mem_nhdsWithin] with t hm ht
  have ht : 0 < t := ht
  have := D.lip.dist_le_mul _ (ball_subset_closedBall hm) _ (ball_subset_closedBall hz)
  rw [dist_eq_norm (z + t • u), add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht] at this
  rw [div_le_iff₀ ht]
  linarith

/-- The dual norm of `d(d(p, ·))` is at most one. -/
theorem abs_fderiv_distTo_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {p : M}
    (hf : DifferentiableAt ℝ (D.distTo p) z) (u : ℂ) :
    |fderiv ℝ (D.distTo p) z u| ≤ ‖D.A z u‖ := by
  have hl : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
  have hf' : HasFDerivAt (D.distTo p) (fderiv ℝ (D.distTo p) z) (z + (0 : ℝ) • u) := by
    simpa using hf.hasFDerivAt
  have hs := (hf'.comp_hasDerivAt (0 : ℝ) hl).tendsto_slope_zero_right
  refine le_of_tendsto_of_tendsto hs.abs (D.tendsto_dist_line hz u) ?_
  filter_upwards [eventually_line_mem hz u, self_mem_nhdsWithin] with t hm ht
  have ht : 0 < t := ht
  simp only [Function.comp, zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [D.distTo_eq p (mem_ball_zero_iff.1 hm).le, D.distTo_eq p (mem_ball_zero_iff.1 hz).le,
    abs_mul, abs_of_pos (inv_pos.2 ht), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) (inv_pos.2 ht).le

/-- The frame as a linear equivalence. -/
theorem exists_equiv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ e : ℂ ≃L[ℝ] ℂ, ∀ u, e u = D.A z u := by
  have hinj : Function.Injective (D.A z : ℂ →ₗ[ℝ] ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    by_contra h
    have h1 := D.posA z hz u h
    have hu' : D.A z u = 0 := hu
    simp [hu'] at h1
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, fun u => rfl⟩

theorem exists_antilipschitz {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ C > 0, ∀ u, ‖u‖ ≤ C * ‖D.A z u‖ := by
  obtain ⟨e, he⟩ := D.exists_equiv hz
  refine ⟨‖(e.symm : ℂ →L[ℝ] ℂ)‖ + 1, by positivity, fun u => ?_⟩
  have h := (e.symm : ℂ →L[ℝ] ℂ).le_opNorm (e u)
  have h2 : (e.symm : ℂ →L[ℝ] ℂ) (e u) = u := e.symm_apply_apply u
  rw [h2, he] at h
  nlinarith [norm_nonneg (D.A z u)]

/-! ### Directions of shortest paths -/

/-- If `d(d(p, ·)) = -⟪A v, A ·⟫` with `‖A v‖ ≤ 1`, then every shortest path to `p` leaves
`z` with frame velocity `A v`, at unit speed. -/
theorem path_tendsto {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {p : M} (hp : p ≠ D.Φ z)
    (hf : DifferentiableAt ℝ (D.distTo p) z) {v : ℂ}
    (hg : ∀ u, fderiv ℝ (D.distTo p) z u = -inner ℝ (D.A z v) (D.A z u))
    (hv : ‖D.A z v‖ ≤ 1) {γ : ℝ → M} (hγ : IvanovSplice.IsUnitShortest γ (dist (D.Φ z) p))
    (h0 : γ 0 = D.Φ z) (h1 : γ (dist (D.Φ z) p) = p) :
    Tendsto (fun t : ℝ => ‖t⁻¹ • D.A z (D.coord (γ t) - z)‖) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t : ℝ => t⁻¹ • D.A z (D.coord (γ t) - z)) (𝓝[>] 0) (𝓝 (D.A z v)) := by
  set T := dist (D.Φ z) p with hTdef
  have hT : 0 < T := dist_pos.2 (Ne.symm hp)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 T := Ioo_mem_nhdsGT hT
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le
  have hdz : ∀ t ∈ Ioo 0 T, dist (γ t) (D.Φ z) = t := fun t ht => by
    rw [← h0, dist_comm]; exact IvanovSplice.dist_start hγ ⟨ht.1.le, ht.2.le⟩
  have hdp : ∀ t ∈ Ioo 0 T, D.distTo p (D.coord (γ t)) = D.distTo p z - t := fun t ht => by
    rw [D.distTo_eq p (mem_closedBall_zero_iff.1 (D.coord_mem _)), D.Φ_coord,
      D.distTo_eq p hz1, ← hTdef]
    have := hγ t ⟨ht.1.le, ht.2.le⟩ T ⟨hT.le, le_rfl⟩
    rw [h1, abs_of_nonpos (by linarith [ht.2])] at this
    linarith
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hγt : Tendsto γ (𝓝[>] 0) (𝓝 (D.Φ z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact hid.congr' (hev.mono fun t ht => (hdz t ht).symm)
  have hc : Tendsto (fun t => D.coord (γ t)) (𝓝[>] 0) (𝓝 z) := by
    have := (D.continuousOn_coord.tendsto (D.Φ z)).comp hγt
    rwa [D.coord_Φ (ball_subset_closedBall hz)] at this
  have o1 := (D.isLittleO_dist hz).comp_tendsto hc
  obtain ⟨C, hC, hCb⟩ := D.exists_antilipschitz hz
  have hO : (fun t => D.coord (γ t) - z) =O[𝓝[>] 0] fun t : ℝ => t := by
    refine IsBigO.of_bound (2 * C) ?_
    filter_upwards [hev, isLittleO_iff.1 o1 (show 0 < 1 / (2 * C) by positivity)] with t ht h
    simp only [Function.comp, D.Φ_coord, hdz t ht, Real.norm_eq_abs] at h
    have h2 := (abs_le.1 h).1
    have h3 := hCb (D.coord (γ t) - z)
    have h4 : ‖D.A z (D.coord (γ t) - z)‖ ≤ t + 1 / (2 * C) * ‖D.coord (γ t) - z‖ := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hC.le
    have h6 : C * (t + 1 / (2 * C) * ‖D.coord (γ t) - z‖) =
        C * t + ‖D.coord (γ t) - z‖ / 2 := by field_simp
    rw [Real.norm_eq_abs, abs_of_pos ht.1]
    linarith
  have t1 := (o1.trans_isBigO hO).tendsto_div_nhds_zero
  have t2 := ((hf.hasFDerivAt.isLittleO.comp_tendsto hc).trans_isBigO hO).tendsto_div_nhds_zero
  have n1 : Tendsto (fun t : ℝ => ‖t⁻¹ • D.A z (D.coord (γ t) - z)‖) (𝓝[>] 0) (𝓝 1) := by
    have := t1.const_sub 1
    rw [sub_zero] at this
    refine this.congr' (hev.mono fun t ht => ?_)
    have h0 : t ≠ 0 := ht.1.ne'
    simp only [Function.comp, D.Φ_coord, hdz t ht]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht.1]
    field_simp
    ring
  have n2 : Tendsto (fun t : ℝ => inner ℝ (t⁻¹ • D.A z (D.coord (γ t) - z)) (D.A z v))
      (𝓝[>] 0) (𝓝 1) := by
    have := t2.const_add 1
    rw [add_zero] at this
    refine this.congr' (hev.mono fun t ht => ?_)
    have h0 : t ≠ 0 := ht.1.ne'
    simp only [Function.comp, hdp t ht, hg]
    rw [real_inner_smul_left, real_inner_comm]
    field_simp
    ring
  refine ⟨n1, ?_⟩
  have hsq : Tendsto (fun t : ℝ => ‖t⁻¹ • D.A z (D.coord (γ t) - z) - D.A z v‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hub := ((n1.pow 2).sub (n2.const_mul 2)).add_const 1
    rw [show (1 : ℝ) ^ 2 - 2 * 1 + 1 = 0 by norm_num] at hub
    refine squeeze_zero (fun t => by positivity) (fun t => ?_) hub
    rw [norm_sub_sq_real]
    nlinarith [norm_nonneg (D.A z v)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at this
  exact this.congr fun t => Real.sqrt_sq (norm_nonneg _)

/-- **Directions exist where `d(p, ·)` is differentiable.** -/
theorem exists_hasDir {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {p : M} (hp : p ≠ D.Φ z)
    (hf : DifferentiableAt ℝ (D.distTo p) z) : ∃ v, D.HasDir z p v := by
  obtain ⟨e, he⟩ := D.exists_equiv hz
  set L : StrongDual ℝ ℂ := (fderiv ℝ (D.distTo p) z).comp (e.symm : ℂ →L[ℝ] ℂ) with hL
  have hLe : ∀ u, L (e u) = fderiv ℝ (D.distTo p) z u := fun u => by simp [hL]
  have hLn : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun y => ?_
    have h := D.abs_fderiv_distTo_le hz hf (e.symm y)
    rw [← hLe, ← he, e.apply_symm_apply] at h
    rw [one_mul, Real.norm_eq_abs]; exact h
  set w := (InnerProductSpace.toDual ℝ ℂ).symm L with hw
  have hAv : D.A z (e.symm (-w)) = -w := by rw [← he, e.apply_symm_apply]
  have hwn : ‖D.A z (e.symm (-w))‖ ≤ 1 := by
    rw [hAv, norm_neg, hw, LinearIsometryEquiv.norm_map]; exact hLn
  have hg : ∀ u, fderiv ℝ (D.distTo p) z u =
      -inner ℝ (D.A z (e.symm (-w))) (D.A z u) := fun u => by
    rw [hAv, inner_neg_left, neg_neg, hw, InnerProductSpace.toDual_symm_apply, ← he, hLe]
  refine ⟨e.symm (-w), ?_, fun u => ?_, fun γ hγ h0 h1 => ?_⟩
  · obtain ⟨γ, hγ, h0, h1⟩ := D.geodesic (D.Φ z) p
    obtain ⟨t1, t2⟩ := D.path_tendsto hz hp hf hg hwn hγ h0 h1
    exact tendsto_nhds_unique t2.norm t1
  · rw [hg, Complex.inner]; simp; ring
  · obtain ⟨-, t2⟩ := D.path_tendsto hz hp hf hg hwn hγ h0 h1
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have t3 := (e.symm.continuous.tendsto _).comp t2
    rw [← he, e.symm_apply_apply] at t3
    refine t3.congr fun t => ?_
    simp only [Function.comp, slope, vsub_eq_sub, sub_zero, h0,
      D.coord_Φ (ball_subset_closedBall hz)]
    rw [← he, ← map_smul, e.symm_apply_apply]

/-! ### The area density -/

theorem abs_detC_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : |detC (D.A z)| ≤ 2 * D.K ^ 2 := by
  have h1 := D.norm_A_le hz 1
  have h2 := D.norm_A_le hz I
  rw [norm_one, mul_one] at h1
  rw [norm_I, mul_one] at h2
  have hK : (0 : ℝ) ≤ D.K := D.K.2
  unfold detC
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a1 := (abs_re_le_norm (D.A z 1)).trans h1
  have a2 := (abs_im_le_norm (D.A z 1)).trans h1
  have a3 := (abs_re_le_norm (D.A z I)).trans h2
  have a4 := (abs_im_le_norm (D.A z I)).trans h2
  have m1 := mul_le_mul a1 a4 (abs_nonneg _) hK
  have m2 := mul_le_mul a3 a2 (abs_nonneg _) hK
  linarith

theorem chart_mem_ball {x : ℝ × ℝ} (hr : x.2 ∈ Ioo (0 : ℝ) 1) :
    chart x ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, chart, clamp01_of_mem ⟨hr.1.le, hr.2.le⟩, norm_mul,
    norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [hr.2])]
  linarith [hr.1]

theorem integrable_det :
    IntegrableOn (fun x : ℝ × ℝ => detC (D.A (chart x)) * (1 - x.2)) IvanovPolar.box := by
  refine IntegrableOn.congr_set_ae ?_ IvanovRademacher.box_ae_eq
  have hm : MeasurableSet IvanovRademacher.obox := measurableSet_Ioo.prod measurableSet_Ioo
  have hA : ContinuousOn (fun x : ℝ × ℝ => D.A (chart x)) IvanovRademacher.obox :=
    D.contA.comp lipschitz_chart.continuous.continuousOn fun x hx => chart_mem_ball hx.2
  have hcont : ContinuousOn (fun x : ℝ × ℝ => detC (D.A (chart x)) * (1 - x.2))
      IvanovRademacher.obox := by
    unfold detC
    have e1 : ContinuousOn (fun x : ℝ × ℝ => D.A (chart x) 1) IvanovRademacher.obox :=
      hA.clm_apply continuousOn_const
    have e2 : ContinuousOn (fun x : ℝ × ℝ => D.A (chart x) I) IvanovRademacher.obox :=
      hA.clm_apply continuousOn_const
    exact (((continuous_re.comp_continuousOn e1).mul (continuous_im.comp_continuousOn e2)).sub
      ((continuous_re.comp_continuousOn e2).mul (continuous_im.comp_continuousOn e1))).mul
      (continuousOn_const.sub continuousOn_snd)
  have hfin : volume IvanovRademacher.obox < ⊤ := by
    rw [IvanovRademacher.obox, Measure.volume_eq_prod, Measure.prod_prod]
    simp [ENNReal.mul_lt_top_iff]
  have : IsFiniteMeasure (volume.restrict IvanovRademacher.obox) :=
    isFiniteMeasure_restrict.2 hfin.ne
  refine Integrable.of_bound (hcont.aestronglyMeasurable hm) (2 * D.K ^ 2) ?_
  · refine (ae_restrict_iff' hm).2 (Eventually.of_forall fun x hx => ?_)
    have h := D.abs_detC_le (chart_mem_ball hx.2)
    have h1 : |1 - x.2| ≤ 1 := by
      rw [abs_of_pos (by linarith [hx.2.2])]; linarith [hx.2.1]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (detC (D.A (chart x))), abs_nonneg (1 - x.2)]

end RiemannianDisk

end IvanovDisk
