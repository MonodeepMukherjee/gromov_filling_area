/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovDiskDistance

/-!
# Shortest paths in the closed unit disk, and Ivanov's bound

`IvanovDiskDistance.two_pi_le_area_of_shortest_paths` bounds the area of a disk metric below by
`2π`, given shortest paths from the points of the open disk to the boundary points. Here it is
proved that shortest paths exist, for every metric `‖A(w) ·‖` that is continuous on the closed
unit disk. So the bound holds without that hypothesis.

* `IsCurve.exists_param`: **parametrisation by length.** A curve of length `ℓ` can be run through
  on `[0, ℓ]` so that the points at the times `s` and `t` have distance at most `|s - t|`. This
  needs no derivative: for every `s` one chooses a time at which the length so far is `s`.
* `exists_limit_curve`: let `d` be the distance from `p` to `q`. Curves whose lengths tend to `d`,
  parametrised by length, have a pointwise limit along an ultrafilter. The limit runs from `p` to
  `q` in the time `d`, and its points at the times `s` and `t` have distance at most `|s - t|`.
* `exists_norm_le_diskDist`: for `w₁, w₂` near `z`, the norm `‖A z (w₂ - w₁)‖` is at most `1 + ε`
  times the distance from `w₁` to `w₂`.
* `speed_le_one`: hence the limit curve has speed at most one.
* `exists_shortest_path`: **shortest paths exist**, parametrised by length.
  `exists_len_eq_diskDist`: the infimum in the definition of `diskDist` is attained.
* `two_pi_le_area`: **Ivanov's bound for disks.** If the boundary circle of a continuous metric on
  the closed unit disk has speed at most one, and antipodal boundary points have distance at least
  `π`, then the area of the metric is at least `2π`.
-/

open Set Filter Topology Complex Real MeasureTheory Metric IvanovPolarChart IvanovFrameOrder
  IvanovCyclicAssembly IvanovDiskDistance

@[expose] public section

noncomputable section

namespace IvanovShortestPaths

variable {A : ℂ → (ℂ ≃L[ℝ] ℂ)} {η : ℝ → ℂ} {a b : ℝ} {p q z : ℂ}

/-! ### Curves parametrised by length -/

/-- A piece of a curve is a curve. -/
theorem _root_.IvanovDiskDistance.IsCurve.restrict (h : IsCurve η a b p q) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) : IsCurve η s t (η s) (η t) := by
  obtain ⟨K, hK⟩ := h.lipschitz
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  exact ⟨hst, ⟨K, hK.mono hsub⟩, fun u hu => h.inside u (hsub hu), rfl, rfl⟩

/-- Two points of a curve are at most as far apart as the piece between them is long. -/
theorem _root_.IvanovDiskDistance.IsCurve.diskDist_le_abs (h : IsCurve η a b p q)
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    diskDist A (η s) (η t) ≤ |len A η a s - len A η a t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [diskDist_comm, abs_sub_comm]
    exact this ht hs (le_of_not_ge hst)
  have hI : ∀ u ∈ Icc a b, IntervalIntegrable (fun t => ‖A (η t) (deriv η t)‖) volume a u :=
    fun u hu => (h.restrict (left_mem_Icc.2 h.le) hu hu.1).intervalIntegrable hA
  have h1 : len A η a t - len A η a s = len A η s t :=
    intervalIntegral.integral_interval_sub_left (hI t ht) (hI s hs)
  rw [abs_sub_comm, h1]
  exact (h.restrict hs ht hst).diskDist_le.trans (le_abs_self _)

/-- **Parametrisation by length.** A curve of length `ℓ` from `p` to `q` can be run through on
`[0, ℓ]` so that the points at the times `s` and `t` have distance at most `|s - t|`. -/
theorem _root_.IvanovDiskDistance.IsCurve.exists_param (h : IsCurve η a b p q)
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) :
    ∃ g : ℝ → ℂ, ∀ s ∈ Icc 0 (len A η a b), ‖g s‖ ≤ 1 ∧ diskDist A p (g s) ≤ s ∧
      diskDist A q (g s) ≤ len A η a b - s ∧
      ∀ t ∈ Icc 0 (len A η a b), diskDist A (g s) (g t) ≤ |s - t| := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 h.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 h.le
  have h0 : len A η a a = 0 := intervalIntegral.integral_same
  have hc : ContinuousOn (fun t => len A η a t) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' (h.intervalIntegrable hA)
      left_mem_uIcc
    rwa [uIcc_of_le h.le] at this
  -- `τ s` is a time at which the length so far is `s`
  have hivt : ∀ s ∈ Icc 0 (len A η a b), ∃ t ∈ Icc a b, len A η a t = s := fun s hs =>
    intermediate_value_Icc h.le hc (by simpa only [h0] using hs)
  choose! τ hτ using hivt
  refine ⟨fun s => η (τ s), fun s hs => ⟨h.inside _ (hτ s hs).1, ?_, ?_, fun t ht => ?_⟩⟩
  · have := h.diskDist_le_abs hA ha (hτ s hs).1
    rwa [h0, (hτ s hs).2, h.left, zero_sub, abs_neg, abs_of_nonneg hs.1] at this
  · have := h.diskDist_le_abs hA hb (hτ s hs).1
    rwa [(hτ s hs).2, h.right, abs_of_nonneg (sub_nonneg.2 hs.2)] at this
  · have := h.diskDist_le_abs hA (hτ s hs).1 (hτ t ht).1
    rwa [(hτ s hs).2, (hτ t ht).2] at this

/-! ### The limit curve -/

/-- The distance is jointly continuous on the closed disk. -/
theorem continuousOn_diskDist
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) :
    ContinuousOn (fun x : ℂ × ℂ => diskDist A x.1 x.2) (closedBall 0 1 ×ˢ closedBall 0 1) := by
  obtain ⟨M, hM⟩ := exists_lipschitzOnWith_diskDist hA
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' (K := M) _
    (fun p hp => hM p (mem_closedBall_zero_iff.1 hp)) fun q hq => ?_
  simp only [diskDist_comm A _ q]
  exact (hM q (mem_closedBall_zero_iff.1 hq)).continuousOn

/-- Points at distance zero are equal. -/
theorem eq_of_diskDist_le_zero (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1))
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (h : diskDist A p q ≤ 0) : p = q :=
  by_contra fun hne => (diskDist_pos hA hp hq hne).not_ge h

/-- **The limit curve.** Two points of the closed disk are joined by a curve on `[0, d]`, where `d`
is their distance, on which the points at the times `s` and `t` have distance at most `|s - t|`.

It is a pointwise limit, along an ultrafilter, of curves with lengths tending to `d` that are
parametrised by length. -/
theorem exists_limit_curve (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1))
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    ∃ γ : ℝ → ℂ, γ 0 = p ∧ γ (diskDist A p q) = q ∧ ∀ s ∈ Icc 0 (diskDist A p q), ‖γ s‖ ≤ 1 ∧
      ∀ t ∈ Icc 0 (diskDist A p q), diskDist A (γ s) (γ t) ≤ |s - t| := by
  set d := diskDist A p q with hd
  have hd0 : 0 ≤ d := diskDist_nonneg A p q
  have hex : ∀ k : ℕ, ∃ g : ℝ → ℂ, ∀ s ∈ Icc 0 d, ‖g s‖ ≤ 1 ∧ diskDist A p (g s) ≤ s ∧
      diskDist A q (g s) ≤ d + 1 / ((k : ℝ) + 1) - s ∧
      ∀ t ∈ Icc 0 d, diskDist A (g s) (g t) ≤ |s - t| := fun k => by
    have hk : sInf (lengths A p q) < d + 1 / ((k : ℝ) + 1) :=
      lt_add_of_pos_right d (by positivity)
    obtain ⟨_, ⟨η, a, b, h, rfl⟩, hℓ⟩ := exists_lt_of_csInf_lt (lengths_nonempty A hp hq) hk
    obtain ⟨g, hg⟩ := h.exists_param hA
    have hsub : Icc 0 d ⊆ Icc 0 (len A η a b) := Icc_subset_Icc_right h.diskDist_le
    refine ⟨g, fun s hs => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hg s (hsub hs)
    exact ⟨h1, h2, h3.trans (by linarith), fun t ht => h4 t (hsub ht)⟩
  choose g hg using hex
  have hlim : ∀ s ∈ Icc 0 d, ∃ x ∈ closedBall (0 : ℂ) 1,
      Tendsto (fun k => g k s) (hyperfilter ℕ) (𝓝 x) := fun s hs =>
    (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds' ((hyperfilter ℕ).map fun k => g k s)
      (Ultrafilter.mem_map.2 (univ_mem' fun k => mem_closedBall_zero_iff.2 (hg k s hs).1))
  choose! γ hγD hγ using hlim
  have hdist : ∀ {x y : ℂ} {u v : ℕ → ℂ}, (∀ k, ‖u k‖ ≤ 1) → (∀ k, ‖v k‖ ≤ 1) →
      x ∈ closedBall (0 : ℂ) 1 → y ∈ closedBall (0 : ℂ) 1 → Tendsto u (hyperfilter ℕ) (𝓝 x) →
      Tendsto v (hyperfilter ℕ) (𝓝 y) →
      Tendsto (fun k => diskDist A (u k) (v k)) (hyperfilter ℕ) (𝓝 (diskDist A x y)) :=
    fun hu hv hx hy h1 h2 => (continuousOn_diskDist hA (_, _) ⟨hx, hy⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1.prodMk_nhds h2, Eventually.of_forall fun k =>
        ⟨mem_closedBall_zero_iff.2 (hu k), mem_closedBall_zero_iff.2 (hv k)⟩⟩)
  have h0 : (0 : ℝ) ∈ Icc 0 d := left_mem_Icc.2 hd0
  have h1 : d ∈ Icc 0 d := right_mem_Icc.2 hd0
  have hγn : ∀ s ∈ Icc 0 d, ‖γ s‖ ≤ 1 := fun s hs => mem_closedBall_zero_iff.1 (hγD s hs)
  refine ⟨γ, ?_, ?_, fun s hs => ⟨hγn s hs, fun t ht => ?_⟩⟩
  · refine (eq_of_diskDist_le_zero hA hp (hγn 0 h0) ?_).symm
    exact le_of_tendsto (hdist (fun _ => hp) (fun k => (hg k 0 h0).1)
      (mem_closedBall_zero_iff.2 hp) (hγD 0 h0) tendsto_const_nhds (hγ 0 h0))
      (Eventually.of_forall fun k => (hg k 0 h0).2.1)
  · refine (eq_of_diskDist_le_zero hA hq (hγn d h1) ?_).symm
    have h2 : Tendsto (fun k : ℕ => d + 1 / ((k : ℝ) + 1) - d) (hyperfilter ℕ) (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left
        Nat.hyperfilter_le_atTop
      simpa using this
    exact le_of_tendsto_of_tendsto (hdist (fun _ => hq) (fun k => (hg k d h1).1)
      (mem_closedBall_zero_iff.2 hq) (hγD d h1) tendsto_const_nhds (hγ d h1)) h2
      (Eventually.of_forall fun k => (hg k d h1).2.2.1)
  · exact le_of_tendsto (hdist (fun k => (hg k s hs).1) (fun k => (hg k t ht).1) (hγD s hs)
      (hγD t ht) (hγ s hs) (hγ t ht)) (Eventually.of_forall fun k => (hg k s hs).2.2.2 t ht)

/-! ### Its speed -/

/-- A function with unit rate bounds the distance from below. -/
theorem abs_sub_le_diskDist (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1))
    {f : ℂ → ℝ} {K : NNReal} (hf : LipschitzOnWith K f (closedBall 0 1))
    (hrate : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ε > 0, ∀ᶠ w in 𝓝[closedBall 0 1] z,
      |f w - f z| ≤ (1 + ε) * ‖A z (w - z)‖) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    |f q - f p| ≤ diskDist A p q :=
  le_diskDist hp hq fun _ _ _ h => h.abs_sub_le_len hA hf hrate

/-- **The metric is the first-order part of the distance.** For points `w₁, w₂` near a point `z` of
the closed disk, the norm `‖A z (w₂ - w₁)‖` is at most `1 + ε` times their distance.

The function `x ↦ ‖A z (x - w₁)‖`, cut off at a small height, changes at rate at most `1 + ε`: near
`z` because the metric is continuous, and away from `z` because it is constant there. -/
theorem exists_norm_le_diskDist
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) (hz : ‖z‖ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ w₁ ∈ closedBall (0 : ℂ) 1 ∩ ball z δ, ∀ w₂ ∈ closedBall (0 : ℂ) 1 ∩ ball z δ,
      ‖A z (w₂ - w₁)‖ ≤ (1 + ε) * diskDist A w₁ w₂ := by
  obtain ⟨c, hc, hcA⟩ := exists_mul_norm_le hA
  have hzD : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz
  obtain ⟨r, hr, hnear⟩ := Metric.continuousWithinAt_iff.1 (hA z hzD) (ε * c) (by positivity)
  set ρ := c * r / 4 with hρ
  set m := ‖(A z : ℂ →L[ℝ] ℂ)‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  have hρ0 : 0 < ρ := by positivity
  have hε1 : 0 < 1 + ε := by linarith
  refine ⟨min (r / 2) (ρ / (2 * (m + 1))), by positivity, fun w₁ h₁ w₂ h₂ => ?_⟩
  have h1r : dist w₁ z < r / 2 := (mem_ball.1 h₁.2).trans_le (min_le_left _ _)
  set N : ℂ → ℝ := fun x => ‖A z (x - w₁)‖ with hN
  have hNc : Continuous N := ((A z).continuous.comp (continuous_id.sub continuous_const)).norm
  have hN1 : N w₁ = 0 := by simp [hN]
  have hN2 : N w₂ ≤ ρ := by
    have h3 : ‖w₂ - w₁‖ ≤ ρ / (m + 1) := by
      rw [← dist_eq_norm]
      have h4 := (mem_ball.1 h₁.2).trans_le (min_le_right (r / 2) _)
      have h5 := (mem_ball.1 h₂.2).trans_le (min_le_right (r / 2) _)
      have h6 : ρ / (m + 1) = ρ / (2 * (m + 1)) + ρ / (2 * (m + 1)) := by field_simp; ring
      rw [h6]
      exact (dist_triangle_right w₂ w₁ z).trans (add_le_add h5.le h4.le)
    calc N w₂ ≤ m * ‖w₂ - w₁‖ := (A z : ℂ →L[ℝ] ℂ).le_opNorm _
      _ ≤ m * (ρ / (m + 1)) := by gcongr
      _ ≤ ρ := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have hNdiff : ∀ x y, |min (N y) ρ - min (N x) ρ| ≤ ‖A z (y - x)‖ := fun x y => by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [← map_sub, sub_sub_sub_cancel_right]
  set f : ℂ → ℝ := fun x => min (N x) ρ / (1 + ε) with hf
  have hfsub : ∀ x y, |f y - f x| = |min (N y) ρ - min (N x) ρ| / (1 + ε) := fun x y => by
    rw [hf]
    simp only
    rw [← sub_div, abs_div, abs_of_pos hε1]
  have hlip : LipschitzWith ‖(A z : ℂ →L[ℝ] ℂ)‖₊ f := LipschitzWith.of_dist_le_mul fun y x => by
    rw [Real.dist_eq, hfsub, dist_eq_norm, coe_nnNorm]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans
      ((hNdiff x y).trans ((A z : ℂ →L[ℝ] ℂ).le_opNorm _))
  have hrate : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ ε' > 0, ∀ᶠ y in 𝓝[closedBall 0 1] x,
      |f y - f x| ≤ (1 + ε') * ‖A x (y - x)‖ := fun x hx ε' hε' => by
    rcases lt_or_ge (dist x z) r with hxr | hxr
    · refine Eventually.of_forall fun y => ?_
      have h1 : ‖A z (y - x)‖ ≤ (1 + ε) * ‖A x (y - x)‖ := by
        have h2 : ‖(A z : ℂ →L[ℝ] ℂ) - A x‖ ≤ ε * c := by
          rw [← dist_eq_norm, dist_comm]
          exact (hnear hx hxr).le
        calc ‖A z (y - x)‖ = ‖A x (y - x) + ((A z : ℂ →L[ℝ] ℂ) - A x) (y - x)‖ := by simp
          _ ≤ ‖A x (y - x)‖ + ε * c * ‖y - x‖ := (norm_add_le _ _).trans (add_le_add_right
              ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)) _)
          _ ≤ ‖A x (y - x)‖ + ε * ‖A x (y - x)‖ := by
              rw [mul_assoc]
              gcongr
              exact hcA x hx _
          _ = (1 + ε) * ‖A x (y - x)‖ := by ring
      rw [hfsub, div_le_iff₀ hε1]
      refine (hNdiff x y).trans (h1.trans ?_)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
        hε1.le
    · have hx1 : ρ < N x := by
        have h3 : r / 2 ≤ ‖x - w₁‖ := by
          rw [← dist_eq_norm]
          linarith [dist_triangle_right x z w₁, dist_comm z w₁]
        have h4 := hcA z hzD (x - w₁)
        have h5 : c * (r / 2) ≤ c * ‖x - w₁‖ := by gcongr
        have h6 : 0 < c * r := by positivity
        change c * r / 4 < ‖A z (x - w₁)‖
        linarith
      filter_upwards [nhdsWithin_le_nhds (hNc.continuousAt.eventually (lt_mem_nhds hx1))] with y hy
      rw [hfsub, min_eq_right hy.le, min_eq_right hx1.le, sub_self, abs_zero, zero_div]
      positivity
  have h := abs_sub_le_diskDist hA hlip.lipschitzOnWith hrate
    (mem_closedBall_zero_iff.1 h₁.1) (mem_closedBall_zero_iff.1 h₂.1)
  rw [hfsub, hN1, min_eq_left hN2, min_eq_left hρ0.le, sub_zero, abs_of_nonneg (norm_nonneg _),
    div_le_iff₀ hε1, mul_comm] at h
  exact h

/-- For `w` near `z`, the norm `‖A z (w - z)‖` is at most `1 + ε` times the distance from `z` to
`w`. -/
theorem eventually_norm_le_diskDist
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) (hz : ‖z‖ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ w in 𝓝[closedBall 0 1] z, ‖A z (w - z)‖ ≤ (1 + ε) * diskDist A z w := by
  obtain ⟨δ, hδ, h⟩ := exists_norm_le_diskDist hA hz hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ)]
    with w hw hwδ
  exact h z ⟨mem_closedBall_zero_iff.2 hz, mem_ball_self hδ⟩ w ⟨hw, hwδ⟩

/-- **Speed.** A curve in the closed disk on which the points at the times `s` and `u` have
distance at most `|s - u|` has speed at most one. -/
theorem speed_le_one (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1))
    {γ : ℝ → ℂ} {t : ℝ} (hin : ∀ s ∈ Icc a b, ‖γ s‖ ≤ 1)
    (hγ : ∀ s ∈ Icc a b, ∀ u ∈ Icc a b, diskDist A (γ s) (γ u) ≤ |s - u|) (ht : t ∈ Ioo a b) :
    ‖A (γ t) (deriv γ t)‖ ≤ 1 := by
  by_cases hd : DifferentiableAt ℝ γ t
  swap
  · rw [deriv_zero_of_not_differentiableAt hd, map_zero, norm_zero]
    exact zero_le_one
  have htI := Ioo_subset_Icc_self ht
  have hn : ∀ᶠ s in 𝓝 t, s ∈ Icc a b := Icc_mem_nhds ht.1 ht.2
  have hc : Tendsto γ (𝓝 t) (𝓝[closedBall 0 1] (γ t)) := tendsto_nhdsWithin_iff.2
    ⟨hd.continuousAt, hn.mono fun s hs => mem_closedBall_zero_iff.2 (hin s hs)⟩
  have hB : HasDerivAt (fun s => (A (γ t) : ℂ →L[ℝ] ℂ) (γ s))
      ((A (γ t) : ℂ →L[ℝ] ℂ) (deriv γ t)) t :=
    (A (γ t) : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  refine le_of_forall_pos_le_add fun ε hε => hB.le_of_lip' (by positivity) ?_
  filter_upwards [hc.eventually (eventually_norm_le_diskDist hA (hin t htI) hε), hn] with s hs hsI
  rw [← map_sub]
  refine hs.trans ?_
  rw [Real.norm_eq_abs, abs_sub_comm]
  gcongr
  exact hγ t htI s hsI

/-! ### Shortest paths, and Ivanov's bound -/

/-- **Shortest paths exist.** For a metric that is continuous on the closed disk, any two points
`p` and `q` of the closed disk are joined by a curve in the closed disk that has speed at most one
and takes the time `diskDist A p q`. -/
theorem exists_shortest_path
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) (hp : ‖p‖ ≤ 1)
    (hq : ‖q‖ ≤ 1) :
    ∃ γ, IsCurve γ 0 (diskDist A p q) p q ∧
      ∀ t ∈ Ioo 0 (diskDist A p q), ‖A (γ t) (deriv γ t)‖ ≤ 1 := by
  obtain ⟨γ, h0, h1, hγ⟩ := exists_limit_curve hA hp hq
  obtain ⟨c, hc, hcd⟩ := exists_mul_norm_sub_le_diskDist hA
  have hin := fun s hs => (hγ s hs).1
  have hdist := fun s hs => (hγ s hs).2
  refine ⟨γ, ⟨diskDist_nonneg A p q, ⟨Real.toNNReal c⁻¹, ?_⟩, hin, h0, h1⟩, fun t ht =>
    speed_le_one hA hin hdist ht⟩
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm,
    dist_eq_norm, Real.dist_eq, norm_sub_rev]
  exact (hcd _ _ (hin s hs) (hin t ht)).trans (hdist s hs t ht)

/-- The infimum in the definition of `diskDist` is attained. -/
theorem exists_len_eq_diskDist
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1)) (hp : ‖p‖ ≤ 1)
    (hq : ‖q‖ ≤ 1) : ∃ η a b, IsCurve η a b p q ∧ len A η a b = diskDist A p q := by
  obtain ⟨γ, hγ, hspeed⟩ := exists_shortest_path hA hp hq
  refine ⟨γ, 0, _, hγ, le_antisymm ?_ hγ.diskDist_le⟩
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hγ.le (hγ.intervalIntegrable hA)
    (intervalIntegrable_const (c := (1 : ℝ))) hspeed
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h

/-- **Ivanov's bound for disks.** Let `‖A(w) ·‖` be a continuous metric on the closed unit disk.
If the boundary circle has speed at most one, and antipodal boundary points have distance at least
`π`, then the area of the metric is at least `2π`.

The distance is `diskDist A`, the infimum of the lengths of the curves in the closed disk. The
frame `A(w)` is positive, `⟪A(w) u, u⟫ > 0` for `u ≠ 0`, as the positive square root of a metric
tensor is. The area `∫ det A` is written in the polar chart `chart (θ, r) = (1 - r) e^{iθ}`. The
metric need not be conformal to the round one, and nothing is assumed about its shortest paths. -/
theorem two_pi_le_area (A : ℂ → (ℂ ≃L[ℝ] ℂ))
    (hA : ContinuousOn (fun w => (A w : ℂ →L[ℝ] ℂ)) (closedBall 0 1))
    (hpos : ∀ w : ℂ, ‖w‖ ≤ 1 → IsPositive (A w : ℂ →L[ℝ] ℂ))
    (hunit : ∀ θ : ℝ, ‖A (exp (θ * I)) (exp (θ * I) * I)‖ ≤ 1)
    (hanti : ∀ p : ℂ, ‖p‖ = 1 → π ≤ diskDist A p (-p)) :
    2 * π ≤ ∫ x in IvanovPolar.box, detC (A (chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2) :=
  two_pi_le_area_of_shortest_paths A hA hpos hunit hanti fun p z hp hz => by
    obtain ⟨γ, hγ, hspeed⟩ := exists_shortest_path hA hz.le hp.le
    rw [diskDist_comm A p z]
    exact ⟨γ, hγ, (ae_restrict_mem measurableSet_Ioo).mono hspeed⟩

end IvanovShortestPaths
