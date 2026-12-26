/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.SphericalDisk

/-!
# Curvature at most 1 forces large vertex angles

Let `v` be a vertex of a surface glued from spherical triangles, and let the space satisfy the
CAT(1) condition for small triangles.

* If `v` lies on a geodesic boundary, its total angle is at least `π` (`Fan.pi_le`): the boundary
  leaves `v` in two opposite directions, and angles satisfy the triangle inequality.
* If `v` is an interior point, its total angle `L` is at least `2 π` (`ClosedFan.two_pi_le`).
  Suppose `L < 2 π` and take four directions `0, L/4, L/2, 3L/4`. Folding the cone onto the sphere
  shows that opposite directions make an angle of at least `L/2` (`ClosedFan.fold_le`). Compare the
  points at distance `t` in these directions with the midpoint of the first and the third: CAT(1)
  gives `sin (L/4) ≤ 1 - cos (L/4)` as `t → 0`, which is false.

So the angle conditions of `SphericalDisk` follow from the curvature condition
(`DiskAlong.eight_le`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory InnerProductGeometry
open scoped ENNReal

namespace GromovFillingArea.Girard

open CatOneFilling ShortLoop

/-! ### Spherical distance in polar coordinates -/

/-- The distance on the unit sphere between points with polar coordinates `(a, θ)`, `(b, φ)`. -/
noncomputable def sd (a θ b φ : ℝ) : ℝ := arccos (cos a * cos b + sin a * sin b * cos (θ - φ))

theorem angle_polar (a θ b φ : ℝ) : angle (polar a θ) (polar b φ) = sd a θ b φ := by
  have h1 := dist_polar_sq a b θ φ
  rw [dist_eq_norm, norm_sub_sq_real, norm_polar, norm_polar] at h1
  rw [angle, norm_polar, norm_polar, sd]
  congr 1; linarith

theorem cos_sd (a θ b φ : ℝ) :
    cos (sd a θ b φ) = cos a * cos b + sin a * sin b * cos (θ - φ) := by
  have h := abs_le.1 (abs_polar_le_one a b (θ - φ))
  exact cos_arccos h.1 h.2

theorem sd_same {a b : ℝ} (θ : ℝ) (h : |a - b| ≤ π) : sd a θ b θ = |a - b| := by
  rw [sd, sub_self, cos_zero, mul_one, ← cos_sub, ← cos_abs, arccos_cos (abs_nonneg _) h]

theorem sd_le_sd {a b θ φ θ' φ' : ℝ} (ha : 0 ≤ sin a) (hb : 0 ≤ sin b) (h : |θ - φ| ≤ |θ' - φ'|)
    (hπ : |θ' - φ'| ≤ π) : sd a θ b φ ≤ sd a θ' b φ' := by
  refine arccos_le_arccos ?_
  have := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ h
  rw [cos_abs, cos_abs] at this
  linarith [mul_le_mul_of_nonneg_left this (mul_nonneg ha hb)]

/-! ### Paths that run through finitely many closed pieces -/

/-- If an interval is covered by finitely many closed sets, and `ρ` is at most the length on each
of them, then `ρ` is at most the length of the interval. -/
theorem le_of_closed_cover {ι : Type*} {ρ : ℝ → ℝ → ℝ}
    (htri : ∀ a b c, ρ a c ≤ ρ a b + ρ b c) {A : ι → Set ℝ} (hA : ∀ i, IsClosed (A i))
    (hρ : ∀ i, ∀ s ∈ A i, ∀ t ∈ A i, s ≤ t → ρ s t ≤ t - s) (T : Finset ι) :
    ∀ a b, a ≤ b → Icc a b ⊆ ⋃ i ∈ T, A i → ρ a b ≤ b - a := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    intro a b hab hcov
    obtain ⟨i, hi, hai⟩ := mem_iUnion₂.1 (hcov (left_mem_Icc.2 hab))
    have hK : IsCompact (A i ∩ Icc a b) := isCompact_Icc.inter_left (hA i)
    obtain ⟨m, ⟨hmi, hm⟩, hmax⟩ := hK.exists_isGreatest ⟨a, hai, left_mem_Icc.2 hab⟩
    have h1 := hρ i a hai m hmi hm.1
    rcases hm.2.eq_or_lt with rfl | hmb
    · exact h1
    have hcl : IsClosed (⋃ j ∈ T.erase i, A j) :=
      (T.erase i).finite_toSet.isClosed_biUnion fun j _ => hA j
    have hsub : Ioc m b ⊆ ⋃ j ∈ T.erase i, A j := by
      intro u hu
      have huI : u ∈ Icc a b := ⟨hm.1.trans hu.1.le, hu.2⟩
      obtain ⟨j, hj, huj⟩ := mem_iUnion₂.1 (hcov huI)
      refine mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨?_, hj⟩, huj⟩
      rintro rfl
      exact (hmax ⟨huj, huI⟩).not_gt hu.1
    have hsub' : Icc m b ⊆ ⋃ j ∈ T.erase i, A j := by
      rw [← closure_Ioc hmb.ne]; exact hcl.closure_subset_iff.2 hsub
    have h2 := ih _ (Finset.erase_ssubset hi) m b hmb.le hsub'
    linarith [htri a m b]

/-! ### Fans of spherical sectors -/

variable {M : Type*} [MetricSpace M] {v : M} {n : ℕ} {θ : ℕ → ℝ} {δ : ℝ} {C : ℝ → ℝ → M}

/-- The direction at which the `i`-th sector starts. -/
def start (θ : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, θ j

theorem start_succ (θ : ℕ → ℝ) (i : ℕ) : start θ (i + 1) = start θ i + θ i :=
  Finset.sum_range_succ _ _

/-- **Polar coordinates at a vertex.** Around `v` there are `n` spherical sectors with angles
`θ 0, …, θ (n - 1)`, one after the other. `C ρ ψ` is the point at distance `ρ ≤ δ` from `v` in
direction `ψ`, and within one sector distances are those of the unit sphere. -/
structure Fan (v : M) (n : ℕ) (θ : ℕ → ℝ) (δ : ℝ) (C : ℝ → ℝ → M) : Prop where
  pos : 0 < δ
  le_one : δ ≤ 1
  angle_pos : ∀ i < n, 0 < θ i
  angle_le : ∀ i < n, θ i ≤ π
  center : ∀ ψ, C 0 ψ = v
  dist_eq : ∀ i < n, ∀ ψ ∈ Icc (start θ i) (start θ (i + 1)),
    ∀ ψ' ∈ Icc (start θ i) (start θ (i + 1)), ∀ ρ ∈ Icc 0 δ, ∀ ρ' ∈ Icc 0 δ,
      dist (C ρ ψ) (C ρ' ψ') = sd ρ ψ ρ' ψ'

/-- The fan closes up and fills a neighbourhood of `v`: `v` is an interior point of the surface. -/
structure ClosedFan (v : M) (n : ℕ) (θ : ℕ → ℝ) (δ : ℝ) (C : ℝ → ℝ → M) : Prop
    extends Fan v n θ δ C where
  closes : ∀ ρ ∈ Icc 0 δ, C ρ (start θ n) = C ρ 0
  inj : ∀ ρ ∈ Ioc 0 δ, ∀ ψ ∈ Icc 0 (start θ n), ∀ ψ' ∈ Icc 0 (start θ n), C ρ ψ = C ρ ψ' →
    (ψ : AddCircle (start θ n)) = ψ'
  cover : ∀ p, dist v p < δ → ∃ i < n, ∃ ψ ∈ Icc (start θ i) (start θ (i + 1)), p = C (dist v p) ψ

namespace Fan

theorem start_mono (F : Fan v n θ δ C) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    start θ i ≤ start θ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    rw [start_succ]
    linarith [ih (by omega), F.angle_pos j (by omega)]

/-- Every direction lies in a sector. -/
theorem exists_sector (_F : Fan v n θ δ C) : ∀ m ≤ n, 0 < m → ∀ ψ ∈ Icc 0 (start θ m),
    ∃ i < n, ψ ∈ Icc (start θ i) (start θ (i + 1)) := by
  intro m
  induction m with
  | zero => intro _ h; exact absurd h (lt_irrefl _)
  | succ m ih =>
    intro hm _ ψ hψ
    rcases le_total (start θ m) ψ with h | h
    · exact ⟨m, by omega, h, hψ.2⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact ⟨0, by omega, by simpa [start] using hψ.1, hψ.2⟩
      · exact ih (by omega) hm0 ψ ⟨hψ.1, h⟩

theorem abs_sub_le (F : Fan v n θ δ C) {i : ℕ} (hi : i < n) {ψ ψ' : ℝ}
    (h : ψ ∈ Icc (start θ i) (start θ (i + 1))) (h' : ψ' ∈ Icc (start θ i) (start θ (i + 1))) :
    |ψ - ψ'| ≤ π := by
  have := F.angle_le i hi
  rw [start_succ] at h h'
  exact abs_le.2 ⟨by linarith [h.1, h'.2], by linarith [h.2, h'.1]⟩

/-- The rays from `v` are shortest paths. -/
theorem ray (F : Fan v n θ δ C) (hn : 0 < n) {ψ : ℝ} (hψ : ψ ∈ Icc 0 (start θ n)) :
    IsGeod v (fun ρ => C ρ ψ) δ := by
  obtain ⟨i, hi, h⟩ := F.exists_sector n le_rfl hn ψ hψ
  refine ⟨F.center ψ, fun s hs t ht => ?_⟩
  rw [F.dist_eq i hi ψ h ψ h s hs t ht, sd_same]
  exact abs_le.2 ⟨by linarith [hs.1, ht.2, F.le_one, pi_gt_three],
    by linarith [hs.2, ht.1, F.le_one, pi_gt_three]⟩

/-- Within a sector the angle between two rays is the difference of their directions. -/
theorem hasAngle_sector (F : Fan v n θ δ C) {i : ℕ} (hi : i < n) {ψ ψ' : ℝ}
    (h : ψ ∈ Icc (start θ i) (start θ (i + 1))) (h' : ψ' ∈ Icc (start θ i) (start θ (i + 1)))
    (hle : ψ ≤ ψ') : HasAngle (fun ρ => C ρ ψ) (fun ρ => C ρ ψ') (ψ' - ψ) := by
  have hπ := F.abs_sub_le hi h' h
  rw [abs_of_nonneg (by linarith)] at hπ
  refine ⟨⟨by linarith, hπ⟩, fun u hu w hw => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_mem_Ioc hu F.pos, eventually_mem_Ioc hw F.pos] with t hs ht
  have h3 := pi_gt_three
  have h1 := (sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, F.le_one])).ne'
  have h2 := (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, F.le_one])).ne'
  rw [compCos, F.dist_eq i hi ψ h ψ' h' _ (Ioc_subset_Icc_self hs) _ (Ioc_subset_Icc_self ht),
    cos_sd, eq_div_iff (mul_ne_zero h1 h2), ← cos_neg (ψ' - ψ), neg_sub]
  ring

variable {r : ℝ}

/-- The angle between two rays is at most the difference of their directions. -/
theorem angle_le_sub (F : Fan v n θ δ C) (hl : LocCat M r) (hr : 0 < r) : ∀ m ≤ n, ∀ ψ ψ' : ℝ,
    0 ≤ ψ → ψ ≤ ψ' → ψ' ≤ start θ m → 0 < m → ∀ α,
      HasAngle (fun ρ => C ρ ψ) (fun ρ => C ρ ψ') α → α ≤ ψ' - ψ := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ h; exact absurd h (lt_irrefl _)
  | succ m ih =>
    intro hm ψ ψ' h0 hle hψ' _ α hα
    have hmn : start θ (m + 1) ≤ start θ n := F.start_mono hm le_rfl
    have sector : ∀ φ φ' : ℝ, start θ m ≤ φ → φ ≤ φ' → φ' ≤ start θ (m + 1) → ∀ β,
        HasAngle (fun ρ => C ρ φ) (fun ρ => C ρ φ') β → β = φ' - φ := by
      intro φ φ' h1 h2 h3 β hβ
      exact hβ.unique (F.hasAngle_sector (by omega : m < n) ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2)
        one_pos fun _ _ => rfl
    rcases le_total (start θ m) ψ with h | h
    · exact (sector ψ ψ' h hle hψ' α hα).le
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have e : start θ 0 = 0 := by simp [start]
      exact (sector ψ ψ' (by rw [e]; exact h0) hle hψ' α hα).le
    rcases le_total ψ' (start θ m) with h' | h'
    · exact ih (by omega) ψ ψ' h0 hle h' hm0 α hα
    have g1 := F.ray (by omega) ⟨h0, by linarith⟩
    have g2 := F.ray (ψ := start θ m) (by omega) ⟨h0.trans h, by linarith⟩
    have g3 := F.ray (ψ := ψ') (by omega) ⟨h0.trans hle, by linarith⟩
    obtain ⟨β, hβ⟩ := hl.exists_hasAngle hr g1 g2 F.pos F.pos
    obtain ⟨γ, hγ⟩ := hl.exists_hasAngle hr g2 g3 F.pos F.pos
    have k1 := ih (by omega) ψ _ h0 h le_rfl hm0 β hβ
    have k2 := sector _ _ le_rfl h' hψ' γ hγ
    have k3 := hα.triangle hβ hγ g1 g2 g3 F.pos F.pos F.pos
    linarith

/-- **Boundary vertices.** If the first and the last ray together form a shortest path, the total
angle is at least `π`. -/
theorem pi_le (F : Fan v n θ δ C) (hn : 0 < n) (hl : LocCat M r) (hr : 0 < r) {ε : ℝ}
    (hε : 0 < ε) (hopp : ∀ s ∈ Ioc 0 ε, ∀ t ∈ Ioc 0 ε, dist (C s 0) (C t (start θ n)) = s + t) :
    π ≤ start θ n := by
  have h0 : 0 ≤ start θ n := by
    have := F.start_mono (Nat.zero_le n) le_rfl
    simpa [start] using this
  have := F.angle_le_sub hl hr n le_rfl 0 (start θ n) le_rfl h0 le_rfl hn π
    (hasAngle_opposite hε hopp)
  linarith

/-- A sector is closed. -/
theorem isClosed_sector (F : Fan v n θ δ C) {i : ℕ} (hi : i < n) :
    IsClosed ((fun q : ℝ × ℝ => C q.1 q.2) '' (Icc 0 δ ×ˢ Icc (start θ i) (start θ (i + 1)))) := by
  refine ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun q hq => ?_).isClosed
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun q' : ℝ × ℝ => sd q'.1 q'.2 q.1 q.2)
      (𝓝[Icc 0 δ ×ˢ Icc (start θ i) (start θ (i + 1))] q) (𝓝 0) := by
    have h2 : sd q.1 q.2 q.1 q.2 = 0 := by
      rw [sd_same _ (by simpa using pi_pos.le), sub_self, abs_zero]
    have h3 : Continuous fun q' : ℝ × ℝ => sd q'.1 q'.2 q.1 q.2 := by
      unfold sd; fun_prop
    have := h3.tendsto q
    simp only [h2] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q' hq'
  exact (F.dist_eq i hi _ hq'.2 _ hq.2 _ hq'.1 _ hq.1).symm

end Fan

namespace ClosedFan

variable {r : ℝ}

theorem n_pos (F : ClosedFan v n θ δ C) : 0 < n := by
  obtain ⟨i, hi, -⟩ := F.cover v (by rw [dist_self]; exact F.pos)
  omega

theorem total_pos (F : ClosedFan v n θ δ C) : 0 < start θ n := by
  have h1 := F.toFan.start_mono F.n_pos le_rfl
  have h2 := F.angle_pos 0 F.n_pos
  rw [start_succ] at h1
  simp only [start, Finset.range_zero, Finset.sum_empty, zero_add] at h1 ⊢
  linarith

/-- **Folding.** The points in opposite directions are at least as far apart as on the sphere with
angle `L / 2`. -/
theorem fold_le (F : ClosedFan v n θ δ C) (geo : Geodesic M) {a s t : ℝ}
    (ha : a ∈ Icc 0 (start θ n / 2)) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 2 * (s + t) < δ) :
    sd s 0 t (start θ n / 2) ≤ dist (C s a) (C t (a + start θ n / 2)) := by
  classical
  set L := start θ n with hL
  have hL0 : 0 < L := F.total_pos
  have h3 := pi_gt_three
  have hδ1 := F.le_one
  have hn := F.n_pos
  have sec0 : ∀ i < n, ∀ ψ ∈ Icc (start θ i) (start θ (i + 1)), ψ ∈ Icc 0 L := by
    intro i hi ψ hψ
    have h1 := F.toFan.start_mono (Nat.zero_le i) hi.le
    have h2 := F.toFan.start_mono (Nat.succ_le_of_lt hi) le_rfl
    rw [show start θ 0 = 0 by simp [start]] at h1
    exact ⟨h1.trans hψ.1, hψ.2.trans h2⟩
  have hdv : ∀ ψ ∈ Icc 0 L, ∀ ρ ∈ Icc 0 δ, dist v (C ρ ψ) = ρ := fun ψ hψ ρ hρ =>
    (F.toFan.ray hn hψ).dist_start hρ
  -- the folding map
  choose! I hI Ψ hΨ hΨC using F.cover
  let G : M → Hemisphere.E3 := fun p =>
    polar (dist v p) ‖((Ψ p : ℝ) : AddCircle L) - (a : AddCircle L)‖
  have hG : ∀ ψ ∈ Icc 0 L, ∀ ρ ∈ Ico 0 δ,
      G (C ρ ψ) = polar ρ ‖(ψ : AddCircle L) - (a : AddCircle L)‖ := by
    intro ψ hψ ρ hρ
    have hd := hdv ψ hψ ρ ⟨hρ.1, hρ.2.le⟩
    simp only [G, hd]
    rcases hρ.1.eq_or_lt with rfl | h0
    · simp [polar]
    have hlt : dist v (C ρ ψ) < δ := by rw [hd]; exact hρ.2
    have e := hΨC _ hlt
    rw [hd] at e
    rw [F.inj ρ ⟨h0, hρ.2.le⟩ ψ hψ _ (sec0 _ (hI _ hlt) _ (hΨ _ hlt)) e]
  -- a shortest path between the two points
  set x := C s a with hx
  set y := C t (a + L / 2) with hy
  have haL : a ∈ Icc 0 L := ⟨ha.1, by linarith [ha.2]⟩
  have haL' : a + L / 2 ∈ Icc 0 L := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  obtain ⟨c, hc⟩ := geo x y
  have hdx : dist v x = s := hdv a haL s ⟨hs, by linarith⟩
  have hdy : dist v y = t := hdv _ haL' t ⟨ht, by linarith⟩
  have hdxy : dist x y ≤ s + t := by
    have := dist_triangle_left x y v
    rwa [hdx, hdy] at this
  have hnear : ∀ u ∈ Icc 0 (dist x y), dist v (c u) < δ := by
    intro u hu
    have h1 := (hc.left hu).length
    have h2 := dist_triangle v x (c u)
    rw [hdx, h1] at h2
    linarith [hu.2]
  let A : Fin n → Set ℝ := fun i => Icc 0 (dist x y) ∩ c ⁻¹'
    ((fun q : ℝ × ℝ => C q.1 q.2) '' (Icc 0 δ ×ˢ Icc (start θ i) (start θ (i + 1))))
  have hcont : ContinuousOn c (Icc 0 (dist x y)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun u hu w hw => ?_).continuousOn
    rw [hc.geod.dist_eq u hu w hw, NNReal.coe_one, one_mul, Real.dist_eq]
  have key := le_of_closed_cover (ρ := fun u w => angle (G (c u)) (G (c w)))
    (fun _ _ _ => angle_le_angle_add_angle _ _ _) (A := A)
    (fun i => hcont.preimage_isClosed_of_isClosed isClosed_Icc (F.toFan.isClosed_sector i.2))
    (by
      rintro i u ⟨hu, ⟨ρ, ψ⟩, ⟨hρ, hψ⟩, hq⟩ w ⟨hw, ⟨ρ', ψ'⟩, ⟨hρ', hψ'⟩, hq'⟩ huw
      simp only at hq hq' hρ hψ hρ' hψ'
      have l1 := hnear u hu
      have l2 := hnear w hw
      have m1 := sec0 i i.2 ψ hψ
      have m2 := sec0 i i.2 ψ' hψ'
      rw [← hq, hdv ψ m1 ρ hρ] at l1
      rw [← hq', hdv ψ' m2 ρ' hρ'] at l2
      have e1 : dist (c u) (c w) = w - u := by
        rw [hc.geod.dist_eq u hu w hw, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [← e1, ← hq, ← hq', hG ψ m1 ρ ⟨hρ.1, l1⟩, hG ψ' m2 ρ' ⟨hρ'.1, l2⟩, angle_polar,
        F.dist_eq i i.2 ψ hψ ψ' hψ' ρ hρ ρ' hρ']
      refine sd_le_sd (sin_nonneg_of_nonneg_of_le_pi hρ.1 (by linarith))
        (sin_nonneg_of_nonneg_of_le_pi hρ'.1 (by linarith)) ?_ (F.toFan.abs_sub_le i.2 hψ hψ')
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [sub_sub_sub_cancel_right, ← AddCircle.coe_sub]
      exact QuotientAddGroup.norm_mk_le_norm)
    Finset.univ 0 (dist x y) dist_nonneg (by
      intro u hu
      have l1 := hnear u hu
      refine mem_iUnion₂.2 ⟨⟨I (c u), hI _ l1⟩, Finset.mem_univ _, hu, (dist v (c u), Ψ (c u)),
        ⟨⟨dist_nonneg, l1.le⟩, hΨ _ l1⟩, (hΨC _ l1).symm⟩)
  have c0 : c 0 = x := hc.geod.start
  have cd : c (dist x y) = y := hc.stop
  simp only [c0, cd, sub_zero] at key
  rw [hx, hG a haL s ⟨hs, by linarith⟩, ← hx, hy, hG _ haL' t ⟨ht, by linarith⟩, ← hy, sub_self,
    norm_zero, ← AddCircle.coe_sub, add_sub_cancel_left, angle_polar,
    (AddCircle.norm_coe_eq_abs_iff L hL0.ne').2
      (by rw [abs_of_pos hL0, abs_of_pos (by linarith)]), abs_of_pos (by linarith)] at key
  exact key

/-- Opposite directions make an angle of at least half the total angle. -/
theorem half_le_angle (F : ClosedFan v n θ δ C) (geo : Geodesic M) (hL : start θ n ≤ 2 * π)
    {a α : ℝ} (ha : a ∈ Icc 0 (start θ n / 2))
    (hα : HasAngle (fun ρ => C ρ a) (fun ρ => C ρ (a + start θ n / 2)) α) :
    start θ n / 2 ≤ α := by
  have hL0 := F.total_pos
  have h3 := pi_gt_three
  have hδ1 := F.le_one
  have hcos : cos α ≤ cos (start θ n / 2) := by
    refine le_of_tendsto (hα.2 1 one_pos 1 one_pos) ?_
    have hδ' : 0 < δ / 5 := by linarith [F.pos]
    filter_upwards [eventually_mem_Ioc one_pos hδ'] with t ht
    have s1 := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
    have h1 := F.fold_le geo ha ht.1.le ht.1.le (by linarith [ht.2, F.pos])
    have hd : dist (C (1 * t) a) (C (1 * t) (a + start θ n / 2)) ≤ π := by
      have g1 := F.toFan.ray F.n_pos ⟨ha.1, by linarith [ha.2]⟩
      have g2 := F.toFan.ray F.n_pos (ψ := a + start θ n / 2)
        ⟨by linarith [ha.1], by linarith [ha.2]⟩
      have := g1.dist_le g2 ⟨ht.1.le, by linarith [ht.2, F.pos]⟩
        ⟨ht.1.le, by linarith [ht.2, F.pos]⟩
      linarith [ht.2]
    have h2 := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hd h1
    change _ ≤ cos (sd _ _ _ _) at h2
    rw [cos_sd, zero_sub, cos_neg] at h2
    rw [compCos, div_le_iff₀ (mul_pos s1 s1)]
    linarith
  by_contra hlt
  exact absurd hcos (not_le.2 (cos_lt_cos_of_nonneg_of_le_pi hα.1.1 (by linarith)
    (not_le.1 hlt)))

/-- The midpoint inequality in a locally CAT(1) space, for chords. -/
theorem midpoint_le (hl : LocCat M r) (hr : 0 < r) (hr1 : r ≤ 1) (geo : Geodesic M) {x y m z : M}
    {F : ℝ → M} (hF : Seg F x y (dist x y)) (hz : z = F (dist x y / 2)) (hD : dist x y ≤ r)
    (h1 : dist m x ≤ r) (h2 : dist m y ≤ r) (h3 : dist z m ≤ r) {T : ℝ} (hT : dist x y / 2 ≤ T)
    (hTπ : T ≤ π / 2) :
    cos T * chord (dist z m) ^ 2 ≤
      (chord (dist m x) ^ 2 + chord (dist m y) ^ 2) / 2 - chord (dist x y) ^ 2 / 4 := by
  have hπ := pi_gt_three
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · have hzx : z = x := by rw [hz, ← h0, zero_div]; exact hF.geod.start
    have hxy : x = y := dist_eq_zero.1 h0.symm
    rw [hzx, ← hxy, dist_self, dist_comm m x]
    have : chord 0 = 0 := by simp [chord]
    rw [this]
    nlinarith [cos_le_one T, sq_nonneg (chord (dist x m))]
  set D := dist x y with hDdef
  obtain ⟨k, hk⟩ := geo z m
  obtain ⟨k₁, hk₁⟩ := geo x m
  obtain ⟨k₂, hk₂⟩ := geo y m
  have hin : D / 2 ∈ Icc 0 D := ⟨by linarith, by linarith⟩
  rw [hz] at hk
  have G1 := hl.good hr1 (hF.left hin) hk₁ hk (by linarith) (by rw [dist_comm]; exact h1)
    (by rw [← hz]; exact h3)
  have G2 := hl.good hr1 (hF.right hin) hk hk₂ (by linarith) (by rw [← hz]; exact h3)
    (by rw [dist_comm]; exact h2)
  have St := stewart hl hr (a := D / 2) (a' := D - D / 2) (by rw [add_sub_cancel]; exact hF)
    (by linarith) (by linarith) (by linarith) hk (by rw [← hz]; linarith) G1.snd G2.fst
  rw [← hz, show D - D / 2 = D / 2 by ring, add_halves, dist_comm x m, dist_comm y m] at St
  have hs := sin_pos_of_pos_of_lt_pi (by linarith : 0 < D / 2) (by linarith)
  have e : sin D = 2 * sin (D / 2) * cos (D / 2) := by
    rw [← sin_two_mul]; congr 1; ring
  have St' : cos (dist m x) + cos (dist m y) ≤ 2 * cos (D / 2) * cos (dist z m) := by
    refine le_of_mul_le_mul_left ?_ hs
    rw [e] at St; linarith
  have e2 : cos D = 2 * cos (D / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; congr 1; ring
  have hcT := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ D / 2) (by linarith) hT
  have hT0 : 0 ≤ cos T := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hTπ
  have h4 := mul_le_mul_of_nonneg_right hcT (sq_nonneg (chord (dist z m)))
  refine h4.trans ?_
  rw [chord_sq, chord_sq, chord_sq, chord_sq, e2]
  nlinarith [sq_nonneg (1 - cos (D / 2))]

/-- The limit of the midpoint inequality for two neighbouring angles `a, b` and an opposite one. -/
theorem limit_lt {β Q a b c : ℝ} (hβ1 : β < π / 2) (hQ : 1 - cos β < Q) (ha0 : 0 ≤ a) (ha : a ≤ β)
    (hb0 : 0 ≤ b) (hb : b ≤ β) (hc : 2 * β ≤ c) (hcπ : c ≤ π) :
    ((1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * cos a + (1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * cos b)) / 2 -
      (1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * cos c) / 4) / 1 < Q ^ 2 := by
  have h3 := pi_pos
  have h1 := cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith) ha
  have h2 := cos_le_cos_of_nonneg_of_le_pi hb0 (by linarith) hb
  have h4 := cos_le_cos_of_nonneg_of_le_pi (by linarith) hcπ hc
  rw [cos_two_mul] at h4
  have h5 : (1 - cos β) ^ 2 < Q ^ 2 :=
    pow_lt_pow_left₀ hQ (by linarith [cos_le_one β]) two_ne_zero
  linarith

/-- From the midpoint inequality at scale `t` to a bound on the chord. -/
theorem le_of_scaled {k x y w c t Q : ℝ} (hc : 0 < c) (ht : 0 < t) (hQ : 0 < Q)
    (h : c * k ^ 2 ≤ (x + y) / 2 - w / 4)
    (h' : ((x / t ^ 2 + y / t ^ 2) / 2 - w / t ^ 2 / 4) / c < Q ^ 2) : k ≤ Q * t := by
  have ht2 : 0 < t ^ 2 := by positivity
  have e : ((x / t ^ 2 + y / t ^ 2) / 2 - w / t ^ 2 / 4) / c =
      ((x + y) / 2 - w / 4) / (c * t ^ 2) := by
    field_simp
  rw [e, div_lt_iff₀ (mul_pos hc ht2)] at h'
  refine le_of_sq_le_sq ?_ (by positivity)
  refine le_of_mul_le_mul_left ?_ hc
  linarith [mul_pow Q t 2]

/-- Two short diagonal pieces contradict a long diagonal. -/
theorem absurd_of_chords (r : ℝ) {z x y : M} {t Q : ℝ} (ht : 0 < t) (hr : r ≤ 1)
    (k1 : chord (dist z x) ≤ Q * t) (k2 : chord (dist z y) ≤ Q * t)
    (d1 : dist z x ≤ r) (d2 : dist z y ≤ r)
    (h : (2 * Q) ^ 2 < chord (dist x y) ^ 2 / t ^ 2) : False := by
  have h3 := pi_gt_three
  have k3 := chord_le_add (dist_nonneg (x := z) (y := x)) (dist_nonneg (x := z) (y := y))
    dist_nonneg (dist_triangle_left x y z) (by linarith)
  have k4 : 0 ≤ chord (dist x y) :=
    chord_nonneg dist_nonneg (by linarith [dist_triangle_left x y z])
  rw [lt_div_iff₀ (by positivity)] at h
  have := pow_le_pow_left₀ k4 (by linarith : chord (dist x y) ≤ 2 * Q * t) 2
  linarith [mul_pow (2 * Q) t 2]

/-- **Interior vertices.** In a space with curvature at most `1`, in the sense of small triangles,
the total angle at an interior vertex is at least `2 π`. -/
theorem two_pi_le (F : ClosedFan v n θ δ C) (hl : LocCat M r) (hr : 0 < r) (hr1 : r ≤ 1)
    (geo : Geodesic M) : 2 * π ≤ start θ n := by
  by_contra hcon
  rw [not_le] at hcon
  set L := start θ n with hL
  have hL0 : 0 < L := F.total_pos
  have hn := F.n_pos
  have h3 := pi_gt_three
  set β := L / 4 with hβ
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < π / 2 := by linarith
  -- four rays
  have g0 := F.toFan.ray hn (ψ := 0) ⟨le_rfl, hL0.le⟩
  have g1 := F.toFan.ray hn (ψ := β) ⟨hβ0.le, by linarith⟩
  have g2 := F.toFan.ray hn (ψ := L / 2) ⟨by linarith, by linarith⟩
  have g3 := F.toFan.ray hn (ψ := β + L / 2) ⟨by linarith, by linarith⟩
  have hδ := F.pos
  obtain ⟨a01, h01⟩ := hl.exists_hasAngle hr g1 g0 hδ hδ
  obtain ⟨a12, h12⟩ := hl.exists_hasAngle hr g1 g2 hδ hδ
  obtain ⟨a23, h23⟩ := hl.exists_hasAngle hr g3 g2 hδ hδ
  obtain ⟨a30, h30⟩ := hl.exists_hasAngle hr g3 g0 hδ hδ
  obtain ⟨a02, h02⟩ := hl.exists_hasAngle hr g0 g2 hδ hδ
  obtain ⟨a13, h13⟩ := hl.exists_hasAngle hr g1 g3 hδ hδ
  have u01 : a01 ≤ β := by
    have := F.toFan.angle_le_sub hl hr n le_rfl 0 β le_rfl hβ0.le (by linarith) hn _ h01.symm
    linarith
  have u12 : a12 ≤ β := by
    have := F.toFan.angle_le_sub hl hr n le_rfl β (L / 2) hβ0.le (by linarith) (by linarith) hn _
      h12
    linarith
  have u23 : a23 ≤ β := by
    have := F.toFan.angle_le_sub hl hr n le_rfl (L / 2) (β + L / 2) (by linarith) (by linarith)
      (by linarith) hn _ h23.symm
    linarith
  have u30 : a30 ≤ β := by
    have h30' : HasAngle (fun ρ => C ρ (β + L / 2)) (fun ρ => C ρ L) a30 := by
      refine ⟨h30.1, fun u hu w hw => (h30.2 u hu w hw).congr' ?_⟩
      filter_upwards [eventually_mem_Ioc hw hδ] with t ht
      have e : C (w * t) L = C (w * t) 0 := F.closes _ (Ioc_subset_Icc_self ht)
      simp only [compCos, e]
    have := F.toFan.angle_le_sub hl hr n le_rfl (β + L / 2) L (by linarith) (by linarith) le_rfl hn
      _ h30'
    linarith
  have l02 : 2 * β ≤ a02 := by
    have := F.half_le_angle geo hcon.le (a := 0) ⟨le_rfl, by linarith⟩ (α := a02)
      (by rw [zero_add]; exact h02)
    linarith
  have l13 : 2 * β ≤ a13 := by
    have := F.half_le_angle geo hcon.le (a := β) ⟨hβ0.le, by linarith⟩ h13
    linarith
  -- limits of the chords
  have T01 := h01.tendsto_chord one_pos one_pos
  have T12 := h12.tendsto_chord one_pos one_pos
  have T23 := h23.tendsto_chord one_pos one_pos
  have T30 := h30.tendsto_chord one_pos one_pos
  have T02 := h02.tendsto_chord one_pos one_pos
  have T13 := h13.tendsto_chord one_pos one_pos
  have Tcos : Tendsto (fun t : ℝ => cos t) (𝓝[>] 0) (𝓝 1) := by
    have := continuous_cos.tendsto 0
    rw [cos_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsβ := sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have hcβ : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith, hβ1⟩
  have hcβ1 := cos_le_one β
  have hsc := sin_sq_add_cos_sq β
  have hgap : 1 - cos β < sin β := by nlinarith
  obtain ⟨Q, hQ1, hQ2⟩ := exists_between hgap
  have hQ0 : 0 < Q := by linarith
  have W1 := (((T01.add T12).div_const 2).sub (T02.div_const 4)).div Tcos one_ne_zero
  have W2 := (((T30.add T23).div_const 2).sub (T02.div_const 4)).div Tcos one_ne_zero
  have b1 := limit_lt hβ1 hQ1 h01.1.1 u01 h12.1.1 u12 l02 h02.1.2
  have b2 := limit_lt hβ1 hQ1 h30.1.1 u30 h23.1.1 u23 l02 h02.1.2
  have b3 : (2 * Q) ^ 2 < 1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * cos a13 := by
    have h4 := cos_le_cos_of_nonneg_of_le_pi (by linarith) h13.1.2 l13
    rw [cos_two_mul] at h4
    have h5 := pow_lt_pow_left₀ hQ2 hQ0.le two_ne_zero
    linarith [mul_pow 2 Q 2]
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 * t ∈ Ioc 0 (min δ (r / 4)) :=
    eventually_mem_Ioc one_pos (lt_min hδ (by linarith))
  obtain ⟨t, e1, e2, e3, ht⟩ := ((W1.eventually_lt_const b1).and
    ((W2.eventually_lt_const b2).and ((T13.eventually_const_lt b3).and small))).exists
  simp only [Pi.div_apply] at e1 e2
  rw [one_mul] at e1 e2 e3 ht
  have ht0 : 0 < t := ht.1
  have htδ : t ∈ Icc 0 δ := ⟨ht0.le, ht.2.trans (min_le_left _ _)⟩
  have htr : t ≤ r / 4 := ht.2.trans (min_le_right _ _)
  have d01 := g1.dist_le g0 htδ htδ
  have d12 := g1.dist_le g2 htδ htδ
  have d23 := g3.dist_le g2 htδ htδ
  have d30 := g3.dist_le g0 htδ htδ
  have d02 := g0.dist_le g2 htδ htδ
  obtain ⟨S, hS⟩ := geo (C t 0) (C t (L / 2))
  set z := S (dist (C t 0) (C t (L / 2)) / 2) with hz
  have hzx : dist (C t 0) z ≤ t := by
    have := (hS.left (s := dist (C t 0) (C t (L / 2)) / 2)
      ⟨by positivity, by linarith [dist_nonneg (x := C t 0) (y := C t (L / 2))]⟩).length
    rw [hz, this]; linarith
  have dz1 : dist z (C t β) ≤ r := by
    have := dist_triangle_left z (C t β) (C t 0)
    rw [dist_comm (C t 0) (C t β)] at this
    linarith
  have dz3 : dist z (C t (β + L / 2)) ≤ r := by
    have := dist_triangle_left z (C t (β + L / 2)) (C t 0)
    rw [dist_comm (C t 0) (C t (β + L / 2))] at this
    linarith
  have M1 := midpoint_le hl hr hr1 geo hS hz (by linarith) (by linarith) (by linarith) dz1 (T := t)
    (by linarith) (by linarith)
  have M2 := midpoint_le hl hr hr1 geo hS hz (by linarith) (by linarith) (by linarith) dz3 (T := t)
    (by linarith) (by linarith)
  have hct : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact absurd_of_chords r ht0 hr1 (le_of_scaled hct ht0 hQ0 M1 e1)
    (le_of_scaled hct ht0 hQ0 M2 e2) dz1 dz3 e3

end ClosedFan

/-! ### Triangulated disks bounded by a closed geodesic -/

section Disk

variable [MeasurableSpace M] [BorelSpace M] {V : Type*} [DecidableEq V] {ℓ : ℝ}

/-- The triangles of `K` around the vertex `v` are the sectors of a fan at a point `p` of `M`. At
an interior vertex the fan closes up. At a boundary vertex its outer rays run along the
closed curve
`e`, in the two directions. No condition on the size of the total angle is made. -/
def VertexFan (K : Triangulated.Triangulation V) (ang : Finset V → V → ℝ)
    (region : Finset V → Set M) (e : AddCircle ℓ → M) (v : V) : Prop :=
  ∃ (p : M) (n : ℕ) (θ : ℕ → ℝ) (δ : ℝ) (C : ℝ → ℝ → M) (σ : ℕ → Finset V),
    Set.InjOn σ (Finset.range n) ∧ (Finset.range n).image σ = K.faces.filter (v ∈ ·) ∧
    (∀ i < n, θ i = ang (σ i) v) ∧
    (∀ i < n, ∀ ρ ∈ Icc 0 δ, ∀ ψ ∈ Icc (start θ i) (start θ (i + 1)),
      C ρ ψ ∈ closure (region (σ i))) ∧
    if v ∈ K.bdryVerts then
      Fan p n θ δ C ∧ ∃ τ : ℝ, ∀ s ∈ Icc 0 δ,
        C s 0 = e ((τ + s : ℝ) : AddCircle ℓ) ∧ C s (start θ n) = e ((τ - s : ℝ) : AddCircle ℓ)
    else ClosedFan p n θ δ C

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The angle conditions follow from curvature at most `1`** and from the boundary being a closed
geodesic. -/
theorem VertexFan.curv_nonpos {K : Triangulated.Triangulation V} {ang : Finset V → V → ℝ}
    {region : Finset V → Set M} {e : AddCircle ℓ → M} {v : V} (hv : v ∈ K.verts)
    (h : VertexFan K ang region e v) (he : Isometry e) (hℓ : 0 < ℓ) {r : ℝ} (hl : LocCat M r)
    (hr : 0 < r) (hr1 : r ≤ 1) (geo : Geodesic M) : K.curv ang v ≤ 0 := by
  obtain ⟨p, n, θ, δ, C, σ, hinj, himg, hθ, -, hif⟩ := h
  have htot : K.totalAngle ang v = start θ n := by
    rw [Triangulated.Triangulation.totalAngle, ← himg, Finset.sum_image hinj, start]
    exact Finset.sum_congr rfl fun i hi => (hθ i (Finset.mem_range.1 hi)).symm
  have hn : 0 < n := by
    obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.1 hv
    have : f ∈ (Finset.range n).image σ := himg ▸ Finset.mem_filter.2 ⟨hf, hvf⟩
    obtain ⟨i, hi, -⟩ := Finset.mem_image.1 this
    have := Finset.mem_range.1 hi
    omega
  rw [Triangulated.Triangulation.curv, htot]
  split_ifs at hif ⊢ with hb
  · obtain ⟨F, τ, hτ⟩ := hif
    have hδ := F.pos
    have := F.pi_le hn hl hr (ε := min δ (ℓ / 4)) (lt_min hδ (by linarith)) fun s hs t ht => by
      have hs1 := hs.2.trans (min_le_left _ _)
      have ht1 := ht.2.trans (min_le_left _ _)
      have hs2 := hs.2.trans (min_le_right _ _)
      have ht2 := ht.2.trans (min_le_right _ _)
      have h1 : |s + t| = s + t := abs_of_nonneg (by linarith [hs.1, ht.1])
      rw [(hτ s ⟨hs.1.le, hs1⟩).1, (hτ t ⟨ht.1.le, ht1⟩).2, he.dist_eq, dist_eq_norm,
        ← AddCircle.coe_sub, show τ + s - (τ - t) = s + t by ring,
        (AddCircle.norm_coe_eq_abs_iff ℓ hℓ.ne').2 (by rw [h1, abs_of_pos hℓ]; linarith), h1]
    linarith
  · have := hif.two_pi_le hl hr hr1 geo
    linarith

/-- A disk in `M` glued from spherical triangles and bounded by the closed curve `e`. Unlike
`SphericalDisk`, nothing is assumed about the size of the angles. -/
structure DiskAlong (e : AddCircle ℓ → M) (V : Type*) [DecidableEq V] where
  /-- The triangulation. -/
  K : Triangulated.Triangulation V
  /-- The angles. -/
  ang : Finset V → V → ℝ
  /-- The place of each triangle in `M`. -/
  region : Finset V → Set M
  euler : K.euler = 1
  face : ∀ f ∈ K.faces, IsFace (ang f) f (region f)
  measurable : ∀ f ∈ K.faces, MeasurableSet (region f)
  disjoint : (K.faces : Set (Finset V)).PairwiseDisjoint region
  vertex : ∀ v ∈ K.verts, VertexFan K ang region e v

/-- **A disk of spherical triangles bounded by a closed geodesic, in a space of curvature at most
`1`, has at least the area of the hemisphere.** -/
theorem DiskAlong.eight_le {e : AddCircle ℓ → M} (D : DiskAlong e V) (he : Isometry e)
    (hℓ : 0 < ℓ) {r : ℝ} (hl : LocCat M r) (hr : 0 < r) (hr1 : r ≤ 1) (geo : Geodesic M) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  SphericalDisk.eight_le (V := V)
    { K := D.K, ang := D.ang, region := D.region, euler := D.euler, face := D.face
      measurable := D.measurable, disjoint := D.disjoint
      link := fun v hv => (D.vertex v hv).curv_nonpos hv he hℓ hl hr hr1 geo }

/-- **Short loops, without Gauss-Bonnet and without angle conditions.** Let `M` be a filling of any
genus with curvature at most `1` in the sense of small triangles. If every isometric circle shorter
than `2 π` can be contracted, and contractible ones bound a disk glued from spherical triangles,
then `M` has at least the area of the hemisphere. -/
theorem eight_le_muH_of_disks [CompactSpace M] (F : IsometricFilling M) (geo : Geodesic M)
    (hloc : LocallyCatOne M)
    (hloop : ∀ ℓ ∈ Ioo 0 (2 * π), ∀ (e : AddCircle ℓ → M) (he : Isometry e),
      ContinuousMap.Nullhomotopic ⟨e, he.continuous⟩)
    (hdisk : ∀ ℓ ∈ Ioo 0 (2 * π), ∀ (e : AddCircle ℓ → M) (he : Isometry e),
      ContinuousMap.Nullhomotopic ⟨e, he.continuous⟩ → Nonempty (DiskAlong e V)) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  rcases catOneAt_or_circle geo hloc with h | ⟨ℓ, hℓ, e, he⟩
  · exact CatOneFilling.eight_le_muH_of_catOne F (h _)
  · obtain ⟨D⟩ := hdisk ℓ hℓ e he (hloop ℓ hℓ e he)
    obtain ⟨r, hr, hr1, hl⟩ := hloc.exists_locCat
    exact D.eight_le he hℓ.1 hl hr hr1 geo

end Disk

/-! ### Example: the pole of the hemisphere -/

open Hemisphere (Hemi E3 norm_sq_E3)

/-- Polar coordinates around the pole of the hemisphere. -/
noncomputable def poleC (ρ ψ : ℝ) : Hemi :=
  ⟨!₂[sin ρ * cos ψ, sin ρ * sin ψ, |cos ρ|], by
    refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_, abs_nonneg _⟩
    rw [norm_sq_E3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sq_abs]
    linear_combination sin_sq_add_cos_sq ρ + sin ρ ^ 2 * sin_sq_add_cos_sq ψ⟩

theorem dist_poleC {ρ ρ' : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hρ' : ρ' ∈ Icc (0 : ℝ) 1) (ψ ψ' : ℝ) :
    dist (poleC ρ ψ) (poleC ρ' ψ') = sd ρ ψ ρ' ψ' := by
  have h3 := pi_gt_three
  have c1 : 0 ≤ cos ρ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hρ.1])
    (by linarith [hρ.2])
  have c2 : 0 ≤ cos ρ' := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hρ'.1])
    (by linarith [hρ'.2])
  rw [Hemi.dist_def, angle, (poleC ρ ψ).2.1, (poleC ρ' ψ').2.1, sd, inner_E3]
  congr 1
  simp only [poleC, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    abs_of_nonneg c1, abs_of_nonneg c2, cos_sub]
  ring

/-- **The pole of the hemisphere is an interior vertex** with four right angles, so the bound
`2 π ≤ total angle` is sharp and `ClosedFan` is not empty. -/
theorem closedFan_pole : ClosedFan (poleC 0 0) 4 (fun _ => π / 2) 1 poleC := by
  have h3 := pi_gt_three
  have hL : start (fun _ => π / 2) 4 = 2 * π := by simp [start]; ring
  have hc : ∀ ψ, poleC 0 ψ = poleC 0 0 := fun ψ => Subtype.ext (by simp [poleC])
  have F : Fan (poleC 0 0) 4 (fun _ => π / 2) 1 poleC :=
    { pos := one_pos
      le_one := le_rfl
      angle_pos := fun _ _ => by linarith
      angle_le := fun _ _ => by linarith
      center := hc
      dist_eq := fun _ _ ψ _ ψ' _ ρ hρ ρ' hρ' => dist_poleC hρ hρ' ψ ψ' }
  refine { F with closes := ?_, inj := ?_, cover := ?_ }
  · intro ρ _
    rw [hL]
    exact Subtype.ext (by simp [poleC])
  · intro ρ hρ ψ _ ψ' _ h
    have hs := (sin_pos_of_pos_of_lt_pi hρ.1 (by linarith [hρ.2])).ne'
    have h0 := congrArg (fun p : Hemi => p.1 0) h
    have h1 := congrArg (fun p : Hemi => p.1 1) h
    simp only [poleC, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [hL]
    exact Real.Angle.cos_sin_inj (mul_left_cancel₀ hs h0) (mul_left_cancel₀ hs h1)
  · intro p hp
    have hn := norm_sq_E3 p.1
    rw [p.2.1] at hn
    have h2 := p.2.2
    have hle : p.1 2 ≤ 1 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    have hd : dist (poleC 0 0) p = arccos (p.1 2) := by
      rw [Hemi.dist_def, angle, (poleC 0 0).2.1, p.2.1, inner_E3]
      simp [poleC]
    set z : ℂ := ⟨p.1 0, p.1 1⟩ with hz
    have hnz : ‖z‖ = sin (arccos (p.1 2)) := by
      rw [sin_arccos, Complex.norm_def, Complex.normSq_mk]; congr 1; linarith
    have e1 : ‖z‖ * cos z.arg = p.1 0 := Complex.norm_mul_cos_arg z
    have e2 : ‖z‖ * sin z.arg = p.1 1 := Complex.norm_mul_sin_arg z
    obtain ⟨ψ, hψ, hc1, hs1⟩ : ∃ ψ ∈ Icc 0 (2 * π), cos ψ = cos z.arg ∧ sin ψ = sin z.arg := by
      have a1 := Complex.neg_pi_lt_arg z
      have a2 := Complex.arg_le_pi z
      rcases le_total 0 z.arg with h | h
      · exact ⟨z.arg, ⟨h, by linarith⟩, rfl, rfl⟩
      · exact ⟨z.arg + 2 * π, ⟨by linarith, by linarith⟩, cos_add_two_pi _, sin_add_two_pi _⟩
    obtain ⟨i, hi, hψi⟩ := F.exists_sector 4 le_rfl (by norm_num) ψ (by rw [hL]; exact hψ)
    refine ⟨i, hi, ψ, hψi, Subtype.ext ?_⟩
    rw [hd]
    ext k
    fin_cases k
    · change p.1 0 = sin (arccos (p.1 2)) * cos ψ
      rw [← hnz, hc1, e1]
    · change p.1 1 = sin (arccos (p.1 2)) * sin ψ
      rw [← hnz, hs1, e2]
    · change p.1 2 = |cos (arccos (p.1 2))|
      rw [cos_arccos (by linarith) hle, abs_of_nonneg h2]

end GromovFillingArea.Girard
