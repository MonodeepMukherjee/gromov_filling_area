/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovAreaFromPaths
public import GromovFillingArea.IvanovGeodesicFan

/-!
# The distance of a continuous metric on the closed unit disk

`IvanovGeodesicFan.two_pi_le_area_of_geodesics` takes the distance functions to the boundary points
as data, and their boundary values as a hypothesis. Here the distance is defined from the metric,
and those hypotheses are proved.

Let `‖A(w) ·‖` be a metric on the closed unit disk, with `A` continuous there.

* `IsCurve η a b p q`, `len A η a b`: the Lipschitz curves from `p` to `q` in the closed disk, and
  their length `∫ ‖A(η) η'‖`. Curves can be reversed (`len_symm`) and joined (`len_join`).
* `IsCurve.abs_sub_le_len`: a function that changes at every point at most at unit rate, to first
  order, changes along a curve at most by its length. This bounds distances from below.
* `diskDist A p q`: the infimum of the lengths of the curves from `p` to `q`. It is symmetric
  (`diskDist_comm`) and satisfies the triangle inequality (`diskDist_triangle`). It lies between
  two multiples of the Euclidean distance (`exists_mul_norm_sub_le_diskDist`,
  `exists_lipschitzOnWith_diskDist`), so it is positive for `p ≠ q` (`diskDist_pos`).
* `IsCurve.abs_diskDist_sub_le`: the distance to a point changes along a curve at most by its
  length. This is the hypothesis `hlen` of `IvanovGeodesicFan.fan_of_shortest`.
* `diskDist_circle`: **boundary values.** If the boundary circle has speed at most one, and
  antipodal boundary points have distance at least `π`, then the distance of any two boundary
  points is their distance on the circle.
* `two_pi_le_area_of_shortest_paths`: **Ivanov's bound, given shortest paths.** For such a metric
  the area is at least `2π`, if every point of the open disk is joined to every boundary point by a
  shortest path. The existence of these paths is a hypothesis here; it is proved in
  `IvanovShortestPaths`.
-/

open Set Filter Topology Complex Real MeasureTheory Metric IvanovPolarDisk IvanovPolarChart
  IvanovFrameOrder IvanovCyclicAssembly IvanovCyclicAE IvanovPeriodic

@[expose] public section

noncomputable section

namespace IvanovDiskDistance

variable {A : ℂ → (ℂ ≃L[ℝ] ℂ)} {η ζ : ℝ → ℂ} {a b c d : ℝ} {p q r : ℂ}

/-! ### Curves and their length -/

/-- `η` is a Lipschitz curve on `[a, b]` from `p` to `q` in the closed unit disk. It may run along
the boundary circle. -/
structure IsCurve (η : ℝ → ℂ) (a b : ℝ) (p q : ℂ) : Prop where
  le : a ≤ b
  lipschitz : ∃ K : NNReal, LipschitzOnWith K η (Icc a b)
  inside : ∀ t ∈ Icc a b, ‖η t‖ ≤ 1
  left : η a = p
  right : η b = q

/-- The length of the curve `η` on `[a, b]` for the metric `‖A(w) ·‖`. -/
def len (A : ℂ → (ℂ ≃L[ℝ] ℂ)) (η : ℝ → ℂ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖A (η t) (deriv η t)‖

/-- A length is nonnegative. -/
theorem IsCurve.len_nonneg (h : IsCurve η a b p q) : 0 ≤ len A η a b :=
  intervalIntegral.integral_nonneg h.le fun _ _ => norm_nonneg _

theorem IsCurve.mapsTo (h : IsCurve η a b p q) : MapsTo η (Icc a b) (closedBall 0 1) :=
  fun t ht => mem_closedBall_zero_iff.2 (h.inside t ht)

/-- The speed of a curve is integrable if the metric is continuous on the closed disk. -/
theorem IsCurve.intervalIntegrable (h : IsCurve η a b p q)
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) :
    IntervalIntegrable (fun t => ‖A (η t) (deriv η t)‖) volume a b := by
  obtain ⟨K, hK⟩ := h.lipschitz
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hA
  have hc := ((hA.comp hK.continuousOn h.mapsTo).mono Ioo_subset_Icc_self).aestronglyMeasurable
    (μ := volume) measurableSet_Ioo
  have hm : AEStronglyMeasurable (fun t => A (η t) (deriv η t)) (volume.restrict (Ioo a b)) :=
    (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℂ)).aestronglyMeasurable_comp₂ hc
      (measurable_deriv η).aestronglyMeasurable
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.le]
  refine Integrable.of_bound hm.norm (M * K) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_norm]
  have h1 := hM _ (h.mapsTo (Ioo_subset_Icc_self ht))
  have h2 : ‖deriv η t‖ ≤ K := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hK
  exact ((A (η t) : ℂ →L[ℝ] ℂ).le_opNorm _).trans
    (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))

/-- The curve run backwards. -/
theorem IsCurve.symm (h : IsCurve η a b p q) : IsCurve (fun t => η (a + b - t)) a b q p where
  le := h.le
  lipschitz := by
    obtain ⟨K, hK⟩ := h.lipschitz
    refine ⟨K, LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
    have := hK.dist_le_mul (a + b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [dist_sub_left] at this
  inside t ht := h.inside _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  left := by rw [add_sub_cancel_left]; exact h.right
  right := by rw [add_sub_cancel_right]; exact h.left

/-- The reversed curve has the same length. -/
theorem len_symm (A : ℂ → (ℂ ≃L[ℝ] ℂ)) (η : ℝ → ℂ) (a b : ℝ) :
    len A (fun t => η (a + b - t)) a b = len A η a b := by
  have h : ∀ t, ‖A (η (a + b - t)) (deriv (fun s => η (a + b - s)) t)‖ =
      (fun s => ‖A (η s) (deriv η s)‖) (a + b - t) := fun t => by
    rw [deriv_comp_const_sub, map_neg, norm_neg]
  simp only [len, h]
  rw [intervalIntegral.integral_comp_sub_left (fun s => ‖A (η s) (deriv η s)‖) (a + b),
    add_sub_cancel_right, add_sub_cancel_left]

/-- Lipschitz bounds on two adjacent intervals give one on their union. -/
theorem lipschitzOnWith_Icc_trans {f : ℝ → ℂ} {K : NNReal} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : LipschitzOnWith K f (Icc a b)) (h₂ : LipschitzOnWith K f (Icc b c)) :
    LipschitzOnWith K f (Icc a c) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x]
    exact this y hy x hx (le_of_not_ge hxy)
  rcases le_total y b with hyb | hyb
  · exact h₁.dist_le_mul x ⟨hx.1, hxy.trans hyb⟩ y ⟨hy.1, hyb⟩
  rcases le_total b x with hxb | hxb
  · exact h₂.dist_le_mul x ⟨hxb, hx.2⟩ y ⟨hyb, hy.2⟩
  calc dist (f x) (f y) ≤ dist (f x) (f b) + dist (f b) (f y) := dist_triangle _ _ _
    _ ≤ K * dist x b + K * dist b y :=
        add_le_add (h₁.dist_le_mul x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩)
          (h₂.dist_le_mul b ⟨le_rfl, hbc⟩ y ⟨hyb, hy.2⟩)
    _ = K * dist x y := by
        rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring

/-- The curve that follows `η` up to the time `b`, and then `ζ` from its time `c` on. -/
def join (η ζ : ℝ → ℂ) (b c : ℝ) : ℝ → ℂ := fun t => if t ≤ b then η t else ζ (t - (b - c))

theorem join_of_le {t : ℝ} (ht : t ≤ b) : join η ζ b c t = η t := ite_eq_left ht

theorem join_of_ge (hb : η b = ζ c) {t : ℝ} (ht : b ≤ t) :
    join η ζ b c t = ζ (t - (b - c)) := by
  rcases ht.eq_or_lt with rfl | h
  · rw [join_of_le le_rfl, hb, sub_sub_cancel]
  · exact ite_eq_right h.not_ge

/-- Two curves joined. -/
theorem IsCurve.trans (h₁ : IsCurve η a b p q) (h₂ : IsCurve ζ c d q r) :
    IsCurve (join η ζ b c) a (b + (d - c)) p r := by
  have hb : η b = ζ c := h₁.right.trans h₂.left.symm
  have hcd := h₂.le
  have hbd : b ≤ b + (d - c) := by linarith
  have hshift : ∀ t ∈ Icc b (b + (d - c)), t - (b - c) ∈ Icc c d := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨h₁.le.trans hbd, ?_, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨K₁, hK₁⟩ := h₁.lipschitz
    obtain ⟨K₂, hK₂⟩ := h₂.lipschitz
    refine ⟨max K₁ K₂, lipschitzOnWith_Icc_trans h₁.le hbd ?_ ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      rw [join_of_le hs.2, join_of_le ht.2]
      exact (hK₁.weaken (le_max_left _ _)).dist_le_mul s hs t ht
    · refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      rw [join_of_ge hb hs.1, join_of_ge hb ht.1]
      have := (hK₂.weaken (le_max_right K₁ K₂)).dist_le_mul _ (hshift s hs) _ (hshift t ht)
      rwa [dist_sub_right] at this
  · rcases le_total t b with h | h
    · rw [join_of_le h]; exact h₁.inside t ⟨ht.1, h⟩
    · rw [join_of_ge hb h]; exact h₂.inside _ (hshift t ⟨h, ht.2⟩)
  · rw [join_of_le h₁.le, h₁.left]
  · rw [join_of_ge hb hbd, ← h₂.right]
    congr 1; ring

/-- The lengths of two joined curves add up. -/
theorem len_join (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1))
    (h₁ : IsCurve η a b p q) (h₂ : IsCurve ζ c d q r) :
    len A (join η ζ b c) a (b + (d - c)) = len A η a b + len A ζ c d := by
  have hb : η b = ζ c := h₁.right.trans h₂.left.symm
  have hcd := h₂.le
  have hbd : b ≤ b + (d - c) := by linarith
  have hint := (h₁.trans h₂).intervalIntegrable hA
  have hI₁ := hint.mono_set (by
    rw [uIcc_of_le h₁.le, uIcc_of_le (h₁.le.trans hbd)]; exact Icc_subset_Icc_right hbd)
  have hI₂ := hint.mono_set (by
    rw [uIcc_of_le hbd, uIcc_of_le (h₁.le.trans hbd)]; exact Icc_subset_Icc_left h₁.le)
  rw [len, ← intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂]
  congr 1
  · refine intervalIntegral.integral_congr_Ioo_of_le h₁.le fun t ht => ?_
    have he : join η ζ b c =ᶠ[𝓝 t] η := by
      filter_upwards [Iio_mem_nhds ht.2] with s hs using join_of_le (le_of_lt hs)
    simp only [he.deriv_eq, he.eq_of_nhds]
  · have hcong : EqOn (fun t => ‖A (join η ζ b c t) (deriv (join η ζ b c) t)‖)
        (fun t => (fun s => ‖A (ζ s) (deriv ζ s)‖) (t - (b - c))) (Ioo b (b + (d - c))) :=
      fun t ht => by
        have he : join η ζ b c =ᶠ[𝓝 t] fun s => ζ (s - (b - c)) := by
          filter_upwards [Ioi_mem_nhds ht.1] with s hs using join_of_ge hb (le_of_lt hs)
        simp only [he.deriv_eq, he.eq_of_nhds, deriv_comp_sub_const]
    rw [intervalIntegral.integral_congr_Ioo_of_le hbd hcong,
      intervalIntegral.integral_comp_sub_right (fun s => ‖A (ζ s) (deriv ζ s)‖) (b - c), len]
    congr 1 <;> ring

/-- The straight segment. -/
theorem isCurve_segment (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    IsCurve (fun t : ℝ => p + t • (q - p)) 0 1 p q where
  le := zero_le_one
  lipschitz := ⟨‖q - p‖₊, (LipschitzWith.of_dist_le_mul fun s t => by
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, mul_comm, Real.dist_eq]
    rfl).lipschitzOnWith⟩
  inside t ht := mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1).add_smul_sub_mem
    (mem_closedBall_zero_iff.2 hp) (mem_closedBall_zero_iff.2 hq) ht)
  left := by rw [zero_smul, add_zero]
  right := by rw [one_smul, add_sub_cancel]

theorem deriv_segment (p q : ℂ) (t : ℝ) : deriv (fun t : ℝ => p + t • (q - p)) t = q - p := by
  have h : HasDerivAt (fun t : ℝ => p + t • (q - p)) (q - p) t := by
    simpa using ((hasDerivAt_id' t).smul_const (q - p)).const_add p
  exact h.deriv

/-! ### Functions that change at most at unit rate -/

/-- If `f` changes at `η t` at most at unit rate for the norm `‖B ·‖`, to first order, then `f ∘ η`
changes at the time `t` at most at the speed `‖B (η' t)‖`. -/
theorem norm_deriv_le_speed {B : ℂ →L[ℝ] ℂ} {f : ℂ → ℝ} {s : Set ℂ} {t : ℝ}
    (hη : DifferentiableAt ℝ η t) (hin : ∀ᶠ u in 𝓝 t, η u ∈ s)
    (hrate : ∀ ε > 0, ∀ᶠ w in 𝓝[s] (η t), |f w - f (η t)| ≤ (1 + ε) * ‖B (w - η t)‖) :
    ‖deriv (fun u => f (η u)) t‖ ≤ ‖B (deriv η t)‖ := by
  by_cases hd : DifferentiableAt ℝ (fun u => f (η u)) t
  swap
  · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]
    exact norm_nonneg _
  have hc : Tendsto η (𝓝 t) (𝓝[s] (η t)) := tendsto_nhdsWithin_iff.2 ⟨hη.continuousAt, hin⟩
  have hB : HasDerivAt (fun u => B (η u)) (B (deriv η t)) t :=
    B.hasFDerivAt.comp_hasDerivAt t hη.hasDerivAt
  set v := ‖B (deriv η t)‖ with hv
  have key : ∀ ε > 0, ‖deriv (fun u => f (η u)) t‖ ≤ (1 + ε) * (v + ε) := fun ε hε => by
    refine hd.hasDerivAt.le_of_lip' (by positivity) ?_
    filter_upwards [hc.eventually (hrate ε hε), (hasDerivAt_iff_isLittleO.1 hB).def hε]
      with u h1 h2
    have h3 : ‖B (η u - η t)‖ ≤ (v + ε) * ‖u - t‖ :=
      calc ‖B (η u - η t)‖ = ‖(u - t) • B (deriv η t) +
              (B (η u) - B (η t) - (u - t) • B (deriv η t))‖ := by rw [map_sub]; congr 1; abel
        _ ≤ ‖u - t‖ * v + ε * ‖u - t‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_smul _ _).le h2)
        _ = (v + ε) * ‖u - t‖ := by ring
    calc ‖f (η u) - f (η t)‖ ≤ (1 + ε) * ‖B (η u - η t)‖ := h1
      _ ≤ (1 + ε) * ((v + ε) * ‖u - t‖) := by gcongr
      _ = (1 + ε) * (v + ε) * ‖u - t‖ := by ring
  have hlim : Tendsto (fun ε : ℝ => (1 + ε) * (v + ε)) (𝓝[>] 0) (𝓝 v) := by
    have h : Continuous fun ε : ℝ => (1 + ε) * (v + ε) := by fun_prop
    have h0 := h.tendsto 0
    rw [add_zero, add_zero, one_mul] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

/-- **Change along a curve.** If `f` is Lipschitz on the closed disk and changes at every point of
the disk at most at unit rate for the metric `‖A(w) ·‖`, to first order, then `f` changes along a
curve at most by the length of the curve. -/
theorem IsCurve.abs_sub_le_len (h : IsCurve η a b p q)
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) {f : ℂ → ℝ} {K : NNReal}
    (hf : LipschitzOnWith K f (closedBall 0 1))
    (hrate : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ε > 0, ∀ᶠ w in 𝓝[closedBall 0 1] z,
      |f w - f z| ≤ (1 + ε) * ‖A z (w - z)‖) :
    |f q - f p| ≤ len A η a b := by
  obtain ⟨L, hL⟩ := h.lipschitz
  have hg : LipschitzOnWith (K * L) (fun t => f (η t)) (uIcc a b) := by
    rw [uIcc_of_le h.le]
    exact hf.comp hL h.mapsTo
  have hac := hg.absolutelyContinuousOnInterval
  have hd : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      ‖deriv (fun t => f (η t)) t‖ ≤ ‖A (η t) (deriv η t)‖ := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
    have hdiff := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (hL.ae_differentiableWithinAt_real measurableSet_Icc)
    filter_upwards [hdiff, ae_restrict_mem measurableSet_Ioo] with t htd ht
    have hn := Icc_mem_nhds ht.1 ht.2
    exact norm_deriv_le_speed (B := (A (η t) : ℂ →L[ℝ] ℂ)) (htd.differentiableAt hn)
      (by filter_upwards [hn] with u hu using h.mapsTo hu)
      (hrate _ (h.mapsTo (Ioo_subset_Icc_self ht)))
  have e : f q - f p = ∫ t in a..b, deriv (fun t => f (η t)) t := by
    rw [hac.integral_deriv_eq_sub, h.left, h.right]
  rw [e, ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_integral_norm h.le).trans
    (intervalIntegral.integral_mono_ae_restrict h.le hac.intervalIntegrable_deriv.norm
      (h.intervalIntegrable hA) hd)

/-! ### The distance -/

/-- The lengths of the Lipschitz curves from `p` to `q` in the closed unit disk. -/
def lengths (A : ℂ → (ℂ ≃L[ℝ] ℂ)) (p q : ℂ) : Set ℝ :=
  {ℓ | ∃ η a b, IsCurve η a b p q ∧ len A η a b = ℓ}

/-- **The distance of the metric `‖A(w) ·‖` on the closed unit disk**: the infimum of the lengths
of the Lipschitz curves from `p` to `q` in the closed disk.

It is meant for points of the closed disk and for `A` continuous there. If `p` or `q` is not in the
closed disk, there is no such curve, and the value is `0`. -/
def diskDist (A : ℂ → (ℂ ≃L[ℝ] ℂ)) (p q : ℂ) : ℝ := sInf (lengths A p q)

theorem lengths_nonempty (A : ℂ → (ℂ ≃L[ℝ] ℂ)) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    (lengths A p q).Nonempty := ⟨_, _, _, _, isCurve_segment hp hq, rfl⟩

theorem diskDist_nonneg (A : ℂ → (ℂ ≃L[ℝ] ℂ)) (p q : ℂ) : 0 ≤ diskDist A p q :=
  Real.sInf_nonneg (by rintro _ ⟨η, a, b, h, rfl⟩; exact h.len_nonneg)

/-- The distance is at most the length of any curve. -/
theorem IsCurve.diskDist_le (h : IsCurve η a b p q) : diskDist A p q ≤ len A η a b :=
  csInf_le ⟨0, by rintro _ ⟨η, a, b, h, rfl⟩; exact h.len_nonneg⟩ ⟨η, a, b, h, rfl⟩

/-- A lower bound for all lengths is a lower bound for the distance. -/
theorem le_diskDist (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) {m : ℝ}
    (h : ∀ η a b, IsCurve η a b p q → m ≤ len A η a b) : m ≤ diskDist A p q :=
  le_csInf (lengths_nonempty A hp hq) (by rintro _ ⟨η, a, b, hη, rfl⟩; exact h η a b hη)

theorem diskDist_self (A : ℂ → (ℂ ≃L[ℝ] ℂ)) (hp : ‖p‖ ≤ 1) : diskDist A p p = 0 := by
  have h : IsCurve (fun _ => p) 0 0 p p :=
    ⟨le_rfl, ⟨0, (LipschitzWith.const p).lipschitzOnWith⟩, fun _ _ => hp, rfl, rfl⟩
  refine le_antisymm (h.diskDist_le.trans ?_) (diskDist_nonneg A p p)
  rw [len, intervalIntegral.integral_same]

theorem diskDist_comm (A : ℂ → (ℂ ≃L[ℝ] ℂ)) (p q : ℂ) : diskDist A p q = diskDist A q p := by
  have h : ∀ p q, lengths A p q ⊆ lengths A q p := fun p q => by
    rintro _ ⟨η, a, b, h, rfl⟩
    exact ⟨_, a, b, h.symm, len_symm A η a b⟩
  rw [diskDist, diskDist, (h p q).antisymm (h q p)]

/-- Following a curve adds at most its length to the distance. -/
theorem IsCurve.diskDist_le_add_len (h : IsCurve η a b q r)
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) (hp : ‖p‖ ≤ 1) :
    diskDist A p r ≤ diskDist A p q + len A η a b := by
  rw [← sub_le_iff_le_add]
  refine le_diskDist hp (h.left ▸ h.inside a (left_mem_Icc.2 h.le)) fun ζ c d hζ => ?_
  rw [sub_le_iff_le_add, ← len_join hA hζ h]
  exact (hζ.trans h).diskDist_le

theorem diskDist_triangle (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1))
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1) :
    diskDist A p r ≤ diskDist A p q + diskDist A q r := by
  rw [← sub_le_iff_le_add']
  exact le_diskDist hq hr fun η a b h => sub_le_iff_le_add'.2 (h.diskDist_le_add_len hA hp)

/-- **The length bound.** The distance to `p` changes along a curve at most by its length. -/
theorem IsCurve.abs_diskDist_sub_le (h : IsCurve η a b q r)
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) (hp : ‖p‖ ≤ 1) :
    |diskDist A p r - diskDist A p q| ≤ len A η a b := by
  have h1 := h.diskDist_le_add_len hA hp
  have h2 := h.symm.diskDist_le_add_len hA hp
  rw [len_symm] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- The distance to `p` is Lipschitz on the closed disk, with a constant that does not depend on
`p`. -/
theorem exists_lipschitzOnWith_diskDist
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) :
    ∃ M : NNReal, ∀ p : ℂ, ‖p‖ ≤ 1 → LipschitzOnWith M (diskDist A p) (closedBall 0 1) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hA
  refine ⟨M.toNNReal, fun p hp => LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_⟩
  rw [mem_closedBall_zero_iff] at hz hw
  have h := isCurve_segment hw hz
  rw [Real.dist_eq, dist_eq_norm]
  refine (h.abs_diskDist_sub_le hA hp).trans ((le_abs_self _).trans ?_)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M.toNNReal * ‖z - w‖)
    (f := fun t : ℝ => ‖A (w + t • (z - w)) (deriv (fun t : ℝ => w + t • (z - w)) t)‖)
    fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [norm_norm, deriv_segment]
      refine ((A _ : ℂ →L[ℝ] ℂ).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((hM _ (h.mapsTo ⟨ht.1.le, ht.2⟩)).trans (Real.le_coe_toNNReal M)) (norm_nonneg _))
  rwa [sub_zero, abs_one, mul_one] at hb

/-- A continuous metric on the closed disk is bounded below by a multiple of the Euclidean one. -/
theorem exists_mul_norm_le (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) :
    ∃ c > 0, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ u, c * ‖u‖ ≤ ‖A w u‖ := by
  set S := closedBall (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1
  have hK : IsCompact S := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_sphere (0 : ℂ) 1)
  have hc : ContinuousOn (fun x : ℂ × ℂ => ‖A x.1 x.2‖) S :=
    ((hA.comp (continuousOn_fst (s := S)) fun x hx => hx.1).clm_apply continuousOn_snd).norm
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨(0, 1), by simp [S]⟩ hc
  have hx2 : x.2 ≠ 0 := ne_zero_of_mem_unit_sphere ⟨x.2, hx.2⟩
  refine ⟨‖A x.1 x.2‖, norm_pos_iff.2 fun h => hx2 ((A x.1).map_eq_zero_iff.1 h), fun w hw u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h1 : ‖A x.1 x.2‖ ≤ ‖A w (‖u‖⁻¹ • u)‖ := hmin (a := (w, ‖u‖⁻¹ • u))
    ⟨hw, by simp [hu'.ne']⟩
  rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hu'] at h1
  exact h1

/-- The distance is at least a multiple of the Euclidean one. -/
theorem exists_mul_norm_sub_le_diskDist
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) :
    ∃ c > 0, ∀ p q : ℂ, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → c * ‖q - p‖ ≤ diskDist A p q := by
  obtain ⟨c, hc, h⟩ := exists_mul_norm_le hA
  refine ⟨c, hc, fun p q hp hq => ?_⟩
  rcases eq_or_ne q p with rfl | hne
  · rw [sub_self, norm_zero, mul_zero]
    exact diskDist_nonneg _ _ _
  have hn : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  -- the linear function that measures the direction `q - p`
  set L : ℂ →L[ℝ] ℝ := (c / ‖q - p‖) • innerSL ℝ (q - p) with hL
  have hLu : ∀ u, |L u| ≤ c * ‖u‖ := fun u => by
    rw [hL, smul_apply, innerSL_apply_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
    calc c / ‖q - p‖ * |inner ℝ (q - p) u| ≤ c / ‖q - p‖ * (‖q - p‖ * ‖u‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = c * ‖u‖ := by field_simp
  refine le_diskDist hp hq fun η a b hη => ?_
  have h1 := hη.abs_sub_le_len hA (f := L) L.lipschitzWith.lipschitzOnWith fun z hz ε hε =>
    Eventually.of_forall fun w => by
      rw [← map_sub]
      refine (hLu _).trans ((h z hz _).trans ?_)
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h1)
  rw [← map_sub, hL, smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  field_simp

theorem diskDist_pos (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1))
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hpq : p ≠ q) : 0 < diskDist A p q := by
  obtain ⟨c, hc, h⟩ := exists_mul_norm_sub_le_diskDist hA
  exact (mul_pos hc (norm_pos_iff.2 (sub_ne_zero.2 hpq.symm))).trans_le (h p q hp hq)

/-! ### Boundary values -/

/-- An arc of the boundary circle. -/
theorem isCurve_circle {α β : ℝ} (h : α ≤ β) :
    IsCurve (fun t : ℝ => exp (t * I)) α β (exp (α * I)) (exp (β * I)) where
  le := h
  lipschitz := ⟨1, LipschitzOnWith.of_dist_le_mul fun s _ t _ => by
    rw [dist_eq_norm, NNReal.coe_one, one_mul, Real.dist_eq]
    exact norm_exp_sub_exp s t⟩
  inside t _ := (norm_exp_ofReal_mul_I t).le
  left := rfl
  right := rfl

/-- If the boundary circle has speed at most one, two boundary points are at most as far apart as
the arc between them is long. -/
theorem diskDist_circle_le (hunit : ∀ θ : ℝ, ‖A (exp (θ * I)) (exp (θ * I) * I)‖ ≤ 1) (α β : ℝ) :
    diskDist A (exp (α * I)) (exp (β * I)) ≤ |β - α| := by
  wlog h : α ≤ β generalizing α β
  · rw [diskDist_comm, abs_sub_comm]
    exact this β α (le_of_not_ge h)
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => exp (t * I)) t = exp (t * I) * I := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I t := by
      simpa using (hasDerivAt_id' t).ofReal_comp.mul_const I
    exact h1.cexp.deriv
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := β) (C := 1)
    (f := fun t : ℝ => ‖A (exp (t * I)) (deriv (fun t : ℝ => exp (t * I)) t)‖) fun t _ => by
      rw [norm_norm, hd]
      exact hunit t
  rw [one_mul] at h1
  exact (isCurve_circle h).diskDist_le.trans ((le_abs_self _).trans h1)

/-- The parametrisation of the circle is `2π`-periodic. -/
theorem circle_periodic : Function.Periodic (fun θ : ℝ => exp (θ * I)) (2 * π) := fun θ => by
  push_cast
  exact exp_mul_I_periodic θ

/-- **Boundary values.** Let the boundary circle have speed at most one, and let antipodal boundary
points have distance at least `π`. Then the boundary has no shortcuts: the distance of any two
boundary points is their distance on the circle.

By the triangle inequality, a shortcut between two points would give one between antipodal
points. -/
theorem diskDist_circle (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1))
    (hunit : ∀ θ : ℝ, ‖A (exp (θ * I)) (exp (θ * I) * I)‖ ≤ 1)
    (hanti : ∀ p : ℂ, ‖p‖ = 1 → π ≤ diskDist A p (-p)) (α β : ℝ) :
    diskDist A (exp (α * I)) (exp (β * I)) = cdist (β - α) := by
  have hper : Function.Periodic (fun β : ℝ =>
      diskDist A (exp (α * I)) (exp (β * I)) - cdist (β - α)) (2 * π) := fun β => by
    have h := circle_periodic β
    simp only at h ⊢
    rw [h, add_sub_right_comm, cdist_periodic]
  obtain ⟨y, hy, h⟩ := hper.exists_mem_Ico Real.two_pi_pos β α
  refine sub_eq_zero.1 (h.trans (sub_eq_zero.2 ?_))
  have h0 : 0 ≤ y - α := by linarith [hy.1]
  have h2π : y - α < 2 * π := by linarith [hy.2]
  rw [cdist_of_mem ⟨h0, h2π⟩, IvanovBoundary.circDist, sub_zero, abs_of_nonneg h0]
  have hn : ∀ θ : ℝ, ‖exp (θ * I)‖ ≤ 1 := fun θ => (norm_exp_ofReal_mul_I θ).le
  have h1 := diskDist_circle_le hunit α y
  have h2 := diskDist_circle_le hunit (α + 2 * π) y
  have e2 := circle_periodic α
  simp only at e2
  rw [e2] at h2
  -- the antipodal point of `exp (α * I)`
  have h3 := hanti _ (norm_exp_ofReal_mul_I α)
  have e3 : -exp (α * I) = exp ((α + π : ℝ) * I) := by
    push_cast
    rw [add_mul, Complex.exp_add, exp_pi_mul_I, mul_neg_one]
  rw [e3] at h3
  have h4 := diskDist_triangle hA (hn α) (hn y) (hn (α + π))
  have h5 := diskDist_circle_le hunit y (α + π)
  rw [abs_of_nonneg h0] at h1
  rw [abs_of_nonpos (by linarith)] at h2
  refine le_antisymm (le_min h1 (by linarith)) ?_
  rcases le_total (y - α) π with hle | hle
  · rw [abs_of_nonneg (by linarith)] at h5
    exact (min_le_left _ _).trans (by linarith)
  · rw [abs_of_nonpos (by linarith)] at h5
    exact (min_le_right _ _).trans (by linarith)

/-! ### Ivanov's bound for the distance functions -/

/-- **Ivanov's bound, given shortest paths.** Let `‖A(w) ·‖` be a continuous metric on the closed
unit disk whose boundary circle has speed at most one, with antipodal boundary points at distance
at least `π`. Suppose that every point `z` of the open disk is joined to every boundary point `p`
by a shortest path in the closed disk: a curve of speed at most one that takes the time
`diskDist A p z`. Then the area of the metric is at least `2π`.

The frame `A(w)` is positive, `⟪A(w) u, u⟫ > 0` for `u ≠ 0`, as the positive square root of a
metric tensor is. The distance functions, their boundary values and the fans of
`IvanovGeodesicFan.two_pi_le_area_of_geodesics` are derived here from the metric. -/
theorem two_pi_le_area_of_shortest_paths (A : ℂ → (ℂ ≃L[ℝ] ℂ))
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1))
    (hpos : ∀ w : ℂ, ‖w‖ ≤ 1 → IsPositive (A w : ℂ →L[ℝ] ℂ))
    (hunit : ∀ θ : ℝ, ‖A (exp (θ * I)) (exp (θ * I) * I)‖ ≤ 1)
    (hanti : ∀ p : ℂ, ‖p‖ = 1 → π ≤ diskDist A p (-p))
    (hshort : ∀ p z : ℂ, ‖p‖ = 1 → ‖z‖ < 1 → ∃ γ, IsCurve γ 0 (diskDist A p z) z p ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 (diskDist A p z))), ‖A (γ t) (deriv γ t)‖ ≤ 1) :
    2 * π ≤ ∫ x in IvanovPolar.box, detC (A (chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2) := by
  obtain ⟨M, hM⟩ := exists_lipschitzOnWith_diskDist hA
  -- Lipschitz extensions of the distance functions to the plane
  choose! F hF using fun p (hp : ‖p‖ = 1) => (hM p hp.le).extend_real
  have hFd : ∀ p : ℂ, ‖p‖ = 1 → ∀ w : ℂ, ‖w‖ ≤ 1 → F p w = diskDist A p w := fun p hp w hw =>
    ((hF p hp).2 (mem_closedBall_zero_iff.2 hw)).symm
  set P : ℕ → ℕ → ℂ := fun n i => exp ((((i : ℝ) * (2 * π / n) : ℝ) : ℂ) * I) with hPdef
  have hP : ∀ n i, ‖P n i‖ = 1 := fun n i => norm_exp_ofReal_mul_I _
  refine IvanovGeodesicFan.two_pi_le_area_of_geodesics A
    (Eventually.of_forall fun x => hpos _ (norm_chart_le x)) (K := M) (fun n i => F (P n i))
    (fun n _ i _ => (hF _ (hP n i)).1) (fun n _ i _ θ _ => ?_) (fun n hn => ?_) (fun n _ => ?_) ?_
  · -- boundary values
    rw [hFd _ (hP n i) _ (norm_exp_ofReal_mul_I θ).le, diskDist_circle hA hunit hanti]
  · -- the last boundary point is the first one
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h : P n n = P n 0 := by
      have h1 := circle_periodic 0
      simp only [zero_add] at h1
      simp only [hPdef]
      rw [mul_div_cancel₀ _ hn0, h1]
      simp
    simp only [h]
  · -- the fan
    have hdiff : ∀ᵐ x ∂(volume.restrict IvanovPolar.box),
        ∀ i, DifferentiableAt ℝ (F (P n i)) (chart x) :=
      ae_all_iff.2 fun i => ae_differentiableAt_chart (hF _ (hP n i)).1
    filter_upwards [hdiff] with x hd hx
    have hz : ‖chart x‖ < 1 := IvanovAreaFromPaths.norm_chart_lt hx
    choose γ hγ using fun i => hshort (P n i) (chart x) (hP n i) hz
    choose C hC using fun i => (hγ i).1.lipschitz
    have hT : ∀ i, F (P n i) (chart x) = diskDist A (P n i) (chart x) := fun i =>
      hFd _ (hP n i) _ hz.le
    refine IvanovGeodesicFan.fan_of_shortest (C := (Finset.range n).sup C) (γ := γ) hz
      (hA.continuousAt (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hz))) (fun i _ => hd i)
      (fun i _ => ?_) (fun i _ η K a b hab hη hin => ?_) (fun i _ => ?_) (fun i hi => ?_)
      (fun i _ => (hγ i).1.left) (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_)
    · rw [hT]
      refine diskDist_pos hA (hP n i).le hz.le fun h => hz.ne ?_
      rw [← h, hP]
    · have hc : IsCurve η a b (η a) (η b) := ⟨hab, ⟨K, hη⟩, hin, rfl, rfl⟩
      rw [hFd _ (hP n i) _ (hin b (right_mem_Icc.2 hab)),
        hFd _ (hP n i) _ (hin a (left_mem_Icc.2 hab))]
      exact hc.abs_diskDist_sub_le hA (hP n i).le
    · exact (hFd _ (hP n i) _ (hP n i).le).trans (diskDist_self A (hP n i).le)
    · rw [hT]
      exact (hC i).weaken (Finset.le_sup (Finset.mem_range.2 hi))
    · rw [hT]
      exact (hγ i).1.right
    · rw [hT]
      exact (hγ i).1.inside
    · rw [hT]
      exact (hγ i).2
  · -- the area is finite
    have hc : ∀ u : ℂ, Continuous fun x : ℝ × ℝ => A (chart x) u := fun u =>
      ContinuousOn.comp_continuous (f := chart) (g := fun w => A w u)
        (hA.clm_apply continuousOn_const) lipschitz_chart.continuous fun x =>
          mem_closedBall_zero_iff.2 (norm_chart_le x)
    have h : Continuous fun x : ℝ × ℝ => detC (A (chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2) :=
      (((continuous_re.comp (hc 1)).mul (continuous_im.comp (hc I))).sub
        ((continuous_re.comp (hc I)).mul (continuous_im.comp (hc 1)))).mul
          (continuous_const.sub continuous_snd)
    exact h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

end IvanovDiskDistance
