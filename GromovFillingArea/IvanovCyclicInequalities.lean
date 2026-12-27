/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.IvanovPolarCoords
public import GromovFillingArea.IvanovCyclicHelpers
public import GromovFillingArea.IvanovGeodesicFan

/-!
# The cyclic order of directions to equally spaced boundary points

For a Riemannian disk `D` and an interior point `z` where the directions `vᵢ` of the shortest
paths to the `n` equally spaced boundary points `pᵢ` exist, the covectors of `d(pᵢ, ·)` satisfy
the `cyclic` condition of `IvanovPolarDisk.CyclicFamily`.

* `dist_bpt_equally_spaced`: no shortcuts between the `pᵢ`.
* `paths_disjoint`: shortest paths with distinct directions to distinct points meet only at `z`.
* `dir_order_of_distinct`: distinct directions leave `z` in the boundary's cyclic order.
* `cyclic_data`: the existential of `CyclicFamily.cyclic` at a box point. Coincident directions
  are allowed: the order is only needed for triples `v₀, vⱼ, vₖ` of distinct directions.
-/

open Set Filter Topology Complex Real MeasureTheory Metric IvanovFrameOrder IvanovPolarDisk
  IvanovPolarChart IvanovCyclicAssembly IvanovSplice

@[expose] public section

noncomputable section

namespace IvanovDisk

theorem exists_int_of_exp_eq {a b : ℝ} (h : exp (a * I) = exp (b * I)) :
    ∃ k : ℤ, a = b + 2 * π * k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simp at this
  linarith

theorem polar_add_int (θ : ℝ) (k : ℤ) :
    IvanovPolygon.polar 1 (θ + 2 * π * k) = IvanovPolygon.polar 1 θ := by
  have h : θ + 2 * π * k = θ + k * (2 * π) := by ring
  simp only [IvanovPolygon.polar, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem continuousOn_of_isUnitShortest {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {T : ℝ}
    (h : IsUnitShortest γ T) : ContinuousOn γ (Icc 0 T) := by
  have : LipschitzOnWith 1 γ (Icc 0 T) := LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
    rw [h s hs t ht, Real.dist_eq]; simp
  exact this.continuousOn

namespace RiemannianDisk

variable {M : Type*} [MetricSpace M] (D : RiemannianDisk M)

/-- **No shortcuts** between boundary points. -/
theorem dist_bpt (θ φ : ℝ) : dist (D.bpt θ) (D.bpt φ) = IvanovPeriodic.cdist (θ - φ) :=
  D.boundary θ φ

/-- **No shortcuts** between equally spaced boundary points. -/
theorem dist_bpt_equally_spaced (n i j : ℕ) :
    dist (D.bpt (i * (2 * π / n))) (D.bpt (j * (2 * π / n))) =
      IvanovPeriodic.cdist (((i : ℝ) - j) * (2 * π / n)) := by
  rw [dist_bpt, sub_mul]

theorem exp_mem (θ : ℝ) : exp (θ * I) ∈ closedBall (0 : ℂ) 1 := by
  simp [norm_exp_ofReal_mul_I]

theorem bpt_ne_bpt {n i j : ℕ} (hij : i < j) (hj : j < n) :
    D.bpt (i * (2 * π / n)) ≠ D.bpt (j * (2 * π / n)) := by
  intro h
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq (D.inj (exp_mem _) (exp_mem _) h).symm
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hj
  have hk' : (j : ℝ) = i + n * k := by
    have h2 : (j : ℝ) * (2 * π / n) - i * (2 * π / n) = 2 * π * k := by linarith
    have hp := Real.pi_pos.ne'
    field_simp at h2
    linarith
  have hz : (j : ℤ) = i + n * k := by exact_mod_cast hk'
  have h1 : (0 : ℤ) < n * k := by omega
  have h2 : (n : ℤ) * k < n * 1 := by omega
  have hnz : (0 : ℤ) < n := by omega
  have := lt_of_mul_lt_mul_left h2 hnz.le
  have := pos_of_mul_pos_right h1 hnz.le
  omega

theorem ne_bpt {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) : D.Φ z ≠ D.bpt θ := by
  intro h
  have := D.inj (by simpa using hz.le) (exp_mem θ) h
  rw [this, norm_exp_ofReal_mul_I] at hz
  exact lt_irrefl _ hz

variable {D}

/-- The initial velocity of a path in the chart. -/
def dir (D : RiemannianDisk M) (γ : ℝ → M) : ℂ :=
  derivWithin (fun t => D.coord (γ t)) (Ici 0) 0

theorem dir_germ (γ η : ℝ → M) (ε : ℝ) (hε : ε > 0) (h : EqOn γ η (Icc 0 ε)) :
    D.dir γ = D.dir η := by
  refine Filter.EventuallyEq.derivWithin_eq ?_ (by simp only [h ⟨le_rfl, hε.le⟩])
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds hε)] with t ht0 htε
  simp only [h ⟨ht0, htε.le⟩]

theorem HasDir.dir_eq {z : ℂ} {p : M} {v : ℂ} (h : D.HasDir z p v) {γ : ℝ → M}
    (hγ : IsUnitShortest γ (dist (D.Φ z) p)) (h0 : γ 0 = D.Φ z)
    (h1 : γ (dist (D.Φ z) p) = p) : D.dir γ = v :=
  (h.path γ hγ h0 h1).derivWithin (uniqueDiffWithinAt_Ici 0)

theorem HasDir.ne_zero {z : ℂ} {p : M} {v : ℂ} (h : D.HasDir z p v) : v ≠ 0 := by
  rintro rfl
  have := h.unit
  rw [map_zero, norm_zero] at this
  exact zero_ne_one this

/-- Shortest paths from `z` with distinct directions to distinct points meet only at `z`. -/
theorem paths_disjoint {z : ℂ} {p q : M} {v w : ℂ} (hp : D.HasDir z p v) (hq : D.HasDir z q w)
    (hvw : v ≠ w) (hpq : p ≠ q) {γ η : ℝ → M}
    (hγ : IsUnitShortest γ (dist (D.Φ z) p)) (hγ0 : γ 0 = D.Φ z)
    (hγ1 : γ (dist (D.Φ z) p) = p)
    (hη : IsUnitShortest η (dist (D.Φ z) q)) (hη0 : η 0 = D.Φ z)
    (hη1 : η (dist (D.Φ z) q) = q) {s t : ℝ} (hs : s ∈ Ioc 0 (dist (D.Φ z) p))
    (ht : t ∈ Ioc 0 (dist (D.Φ z) q)) : γ s ≠ η t := by
  intro h
  have hst := param_eq_of_meet hγ hη (hγ0.trans hη0.symm) (Ioc_subset_Icc_self hs)
    (Ioc_subset_Icc_self ht) h
  subst hst
  have dγ := hp.dir_eq hγ hγ0 hγ1
  have dη := hq.dir_eq hη hη0 hη1
  rcases lt_or_eq_of_le hs.2 with h1 | h1
  · refine hs.1.ne' (meet_only_at_start D.dir dir_germ hγ hη (hγ0.trans hη0.symm)
      (fun σ hσ h0 hT => ?_) (by rw [dγ, dη]; exact hvw.symm) (Ioc_subset_Icc_self hs) h1
      ht.2 h)
    rw [dγ]; exact hp.dir_eq hσ (h0.trans hγ0) (hT.trans hγ1)
  rcases lt_or_eq_of_le ht.2 with h2 | h2
  · refine hs.1.ne' (meet_only_at_start D.dir dir_germ hη hγ (hη0.trans hγ0.symm)
      (fun σ hσ h0 hT => ?_) (by rw [dγ, dη]; exact hvw) (Ioc_subset_Icc_self ht) h2
      hs.2 h.symm)
    rw [dη]; exact hq.dir_eq hσ (h0.trans hη0) (hT.trans hη1)
  · apply hpq
    rw [← hγ1, ← h1, h, h2, hη1]

/-- **Order of distinct directions.** For indices `idx 0 < ⋯ < idx (m - 1) < n` with pairwise
distinct directions, the directions leave `z` in the cyclic order of the boundary points. -/
theorem dir_order_of_distinct {z : ℂ} (hz : ‖z‖ < 1) {n m : ℕ} (idx : ℕ → ℕ) (v : ℕ → ℂ)
    (hidx : ∀ a b, a < b → b < m → idx a < idx b) (hlt : ∀ a < m, idx a < n)
    (hv : ∀ a < m, D.HasDir z (D.bpt (idx a * (2 * π / n))) (v a))
    (hne : ∀ a b, a < b → b < m → v a ≠ v b) :
    ∃ ψ : ℕ → ℝ, (∀ a < m, exp (ψ a * I) = exp (arg (v a) * I)) ∧
      (∀ a b, a < b → b < m → ψ a ≤ ψ b) ∧ ∀ a < m, ψ a ≤ ψ 0 + 2 * π := by
  set p : ℕ → M := fun a => D.bpt (idx a * (2 * π / n)) with hp
  set T : ℕ → ℝ := fun a => dist (D.Φ z) (p a) with hTdef
  have hT : ∀ a, 0 < T a := fun a => dist_pos.2 (D.ne_bpt hz _)
  choose γ hγ hγ0 hγ1 using fun a => D.geodesic (D.Φ z) (p a)
  have hcinj : ∀ {x y : M}, D.coord x = D.coord y → x = y := fun {x y} h => by
    rw [← D.Φ_coord x, h, D.Φ_coord]
  have hzc : D.coord (D.Φ z) = z := D.coord_Φ (by simpa using hz.le)
  have hmem : ∀ a, ∀ t ∈ Ioc (0 : ℝ) 1, T a * t ∈ Ioc 0 (T a) := fun a t ht =>
    ⟨mul_pos (hT a) ht.1, by nlinarith [ht.2, hT a]⟩
  have hdisj : ∀ a b, a < b → b < m → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      γ a (T a * s) ≠ γ b (T b * t) := fun a b hab hb s hs t ht =>
    paths_disjoint (hv a (hab.trans hb)) (hv b hb) (hne a b hab hb)
      (D.bpt_ne_bpt (hidx a b hab hb) (hlt b hb)) (hγ a) (hγ0 a) (hγ1 a) (hγ b) (hγ0 b) (hγ1 b)
      (hmem a s hs) (hmem b t ht)
  refine IvanovCyclicHelpers.dir_order_closed hz (fun a t => D.coord (γ a (T a * t)))
    (fun a => idx a * (2 * π / n))
    (fun a => arg (v a)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a _
    exact D.continuousOn_coord.comp_continuousOn ((continuousOn_of_isUnitShortest (hγ a)).comp
      (continuous_const.mul continuous_id).continuousOn
      fun t ht => Ioc_subset_Icc_self (hmem a t ht))
  · intro a _ t _
    simpa using D.coord_mem (γ a (T a * t))
  · intro a _ t ht h
    have h1 : γ a (T a * t) = γ a 0 := by
      rw [hγ0]; exact hcinj (h.trans hzc.symm)
    have h2 := dist_start (hγ a) (Ioc_subset_Icc_self (hmem a t ht))
    rw [h1, dist_self] at h2
    exact (hmem a t ht).1.ne h2
  · intro a ha
    exact (IvanovGeodesicFan.tendsto_dir (hv a ha).ne_zero (by simp only [hγ0, hzc])
      ((hv a ha).path (γ a) (hγ a) (hγ0 a) (hγ1 a))).comp
      (IvanovGeodesicFan.tendsto_mul_nhdsGT (hT a))
  · intro a ha
    have hc := ((hv a ha).path (γ a) (hγ a) (hγ0 a) (hγ1 a)).continuousWithinAt
    simp only [ContinuousWithinAt, hγ0, hzc] at hc
    exact hc.comp ((IvanovGeodesicFan.tendsto_mul_nhdsGT (hT a)).mono_right
      (nhdsWithin_mono _ Ioi_subset_Ici_self))
  · intro a _
    simp only [mul_one]
    rw [show γ a (T a) = p a from hγ1 a]
    exact D.coord_Φ (exp_mem _)
  · intro a ha b hb s hs t ht h
    have h' := hcinj h
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact absurd h' (hdisj a b hab hb s hs t ht)
    · refine ⟨rfl, mul_left_cancel₀ (hT a).ne' ?_⟩
      exact param_eq_of_meet (hγ a) (hγ a) rfl (Ioc_subset_Icc_self (hmem a s hs))
        (Ioc_subset_Icc_self (hmem a t ht)) h'
    · exact absurd h'.symm (hdisj b a hab ha t ht s hs)
  · intro a b hab hb
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt (hlt b hb)
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hidx a b hab hb)
      (div_pos Real.two_pi_pos hn)
  · intro a ha
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt (hlt a ha)
    have hs : 0 < 2 * π / n := div_pos Real.two_pi_pos hn
    have h1 : (idx a : ℝ) < n := by exact_mod_cast hlt a ha
    have h2 : (0 : ℝ) ≤ idx 0 * (2 * π / n) := by positivity
    have h3 : (n : ℝ) * (2 * π / n) = 2 * π := by field_simp
    have := mul_lt_mul_of_pos_right h1 hs
    linarith

/-- Frame angles of equal directions differ by a multiple of `2π`. -/
theorem frameAngle_congr {A : ℂ →L[ℝ] ℂ} {a b : ℝ} (h : exp (a * I) = exp (b * I)) :
    ∃ k : ℤ, frameAngle A a = frameAngle A b + 2 * π * k := by
  obtain ⟨k, rfl⟩ := exists_int_of_exp_eq h
  exact ⟨k, frameAngle_add_int b k⟩

/-- Reduction mod `2π` of an angle difference known up to multiples of `2π`. -/
theorem toIcoMod_eq_of_ne {a b a' b' : ℝ} {k l : ℤ} (ha : a' = a + 2 * π * k)
    (hb : b' = b + 2 * π * l) (h0 : a' ≤ b') (h1 : b' ≤ a' + 2 * π)
    (hne : toIcoMod Real.two_pi_pos 0 (b - a) ≠ 0) :
    toIcoMod Real.two_pi_pos 0 (b - a) = b' - a' := by
  have h2 : b' ≠ a' + 2 * π := fun h => hne ((toIcoMod_eq_iff Real.two_pi_pos).2
    ⟨⟨le_rfl, by linarith [Real.two_pi_pos]⟩, k - l + 1, by
      rw [zsmul_eq_mul]; push_cast; linarith⟩)
  refine (toIcoMod_eq_iff Real.two_pi_pos).2 ⟨⟨by linarith, ?_⟩, k - l, ?_⟩
  · have := lt_of_le_of_ne h1 h2; linarith
  · rw [zsmul_eq_mul]; push_cast; linarith

variable (D) in
/-- **The `cyclic` data at one box point**, from the directions of shortest paths. -/
theorem cyclic_data {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ × ℝ} (hr : x.2 ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℂ)
    (hv : ∀ i < n, D.HasDir (chart x) (D.bpt (i * (2 * π / n))) (v i))
    (hf : ∀ i < n, DifferentiableAt ℝ (D.fam n i) (chart x)) :
    ∃ a b c d θ₀ : ℝ, ∃ α : ℕ → ℝ,
      detC (D.A (chart x)) * (1 - x.2) = a * d - b * c ∧ 0 ≤ a * d - b * c ∧
      (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≤ 2 * π) ∧ α 0 = 0 ∧ α n = 0 ∧
      (∀ j k, j < k → k < n → α j ≠ 0 → α k ≠ 0 → α j ≤ α k) ∧
      ∀ i ≤ n, IsFrameCovector (fderiv ℝ (D.fam n i ∘ chart) x)
        (IvanovPolygon.polar 1 (θ₀ + α i)) a b c d := by
  have hz : ‖chart x‖ < 1 := by simpa using chart_mem_ball hr
  have hA : IsPositive (D.A (chart x)) := D.posA _ (by simpa using hz)
  set A := D.A (chart x) with hAdef
  set Φ : ℕ → ℝ := fun i => frameAngle A (arg (v i)) with hΦ
  have h0n : 0 < n := by omega
  set α : ℕ → ℝ := fun i => if i < n then toIcoMod Real.two_pi_pos 0 (Φ i - Φ 0) else 0
    with hα
  have hαi : ∀ i < n, α i = toIcoMod Real.two_pi_pos 0 (Φ i - Φ 0) := fun i hi => by
    simp only [hα, hi, ite_true]
  have hmem : ∀ i, 0 ≤ α i ∧ α i ≤ 2 * π := fun i => by
    by_cases hi : i < n
    · rw [hαi i hi]
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 (Φ i - Φ 0)
      exact ⟨this.1, by linarith [this.2]⟩
    · simp only [hα, hi, ite_false]; exact ⟨le_rfl, Real.two_pi_pos.le⟩
  have hsame : ∀ i < n, v i = v 0 → α i = 0 := fun i hi h => by
    rw [hαi i hi]; simp only [hΦ, h, sub_self]
    exact (toIcoMod_eq_self Real.two_pi_pos).2 ⟨le_rfl, by linarith [Real.two_pi_pos]⟩
  have hαn : α n = 0 := by simp [hα]
  have hcov : ∀ i < n, IsFrameCovector (fderiv ℝ (D.fam n i ∘ chart) x)
      (IvanovPolygon.polar 1 (Φ 0 + π + α i))
      (A (fderiv ℝ chart x (1, 0))).re (A (fderiv ℝ chart x (0, 1))).re
      (A (fderiv ℝ chart x (1, 0))).im (A (fderiv ℝ chart x (0, 1))).im := by
    intro i hi
    have hAv : A (v i) = exp (Φ i * I) :=
      frame_unit (norm_pos_iff.2 (hv i hi).ne_zero) (norm_mul_exp_arg_mul_I (v i)).symm
        (hv i hi).unit
    have key := frame_pullback A (φ := Φ i) hr (hf i hi) (fun u => by
      rw [← hAv]; exact (hv i hi).grad u)
    obtain ⟨-, k, hk⟩ := (toIcoMod_eq_iff Real.two_pi_pos).1 (hαi i hi).symm
    rw [zsmul_eq_mul] at hk
    have : Φ i + π = Φ 0 + π + α i + 2 * π * k := by linarith
    rwa [this, polar_add_int] at key
  refine ⟨_, _, _, _, Φ 0 + π, α, (det_frame_chart A hr).symm, ?_, fun i => (hmem i).1,
    fun i => (hmem i).2, hsame 0 h0n rfl, hαn, ?_, ?_⟩
  · rw [det_frame_chart A hr]
    exact mul_nonneg (det_pos_of_isPositive hA).le (by linarith [hr.2])
  · intro j k hjk hk hj0 hk0
    have hj := hjk.trans hk
    have hj' : 0 < j := Nat.pos_of_ne_zero fun h => hj0 (by rw [h]; exact hsame 0 h0n rfl)
    by_cases hvjk : v j = v k
    · rw [hαi j hj, hαi k hk]; simp only [hΦ, hvjk, le_refl]
    have h0j : v 0 ≠ v j := fun h => hj0 (hsame j hj h.symm)
    have h0k : v 0 ≠ v k := fun h => hk0 (hsame k hk h.symm)
    let idx : ℕ → ℕ := fun a => if a = 0 then 0 else if a = 1 then j else k
    have hlt : ∀ a < 3, idx a < n := by
      intro a ha; interval_cases a <;> simp [idx, h0n, hj, hk]
    obtain ⟨ψ, hψe, hψm, hψw⟩ := dir_order_of_distinct hz (n := n)
      (m := 3) idx (fun a => v (idx a))
      (by
        intro a b hab hb
        interval_cases b <;> interval_cases a <;> simp [idx, hj', hjk, hj'.trans hjk])
      hlt (fun a ha => hv _ (hlt a ha))
      (by
        intro a b hab hb
        interval_cases b <;> interval_cases a <;> simp [idx, h0j, h0k, hvjk])
    obtain ⟨hm, hw⟩ := frame_order hA ψ hψm hψw
    obtain ⟨k0, e0⟩ := frameAngle_congr (A := A) (hψe 0 (by norm_num))
    obtain ⟨k1, e1⟩ := frameAngle_congr (A := A) (hψe 1 (by norm_num))
    obtain ⟨k2, e2⟩ := frameAngle_congr (A := A) (hψe 2 (by norm_num))
    simp only [idx, ite_true, one_ne_zero, ite_false, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one] at e0 e1 e2
    rw [hαi j hj] at hj0 ⊢
    rw [hαi k hk] at hk0 ⊢
    rw [toIcoMod_eq_of_ne e0 e1 (hm 0 1 (by norm_num) (by norm_num)) (hw 1 (by norm_num)) hj0,
      toIcoMod_eq_of_ne e0 e2 (hm 0 2 (by norm_num) (by norm_num)) (hw 2 (by norm_num)) hk0]
    linarith [hm 1 2 (by norm_num) (by norm_num)]
  · intro i hi
    rcases lt_or_eq_of_le hi with hi | rfl
    · exact hcov i hi
    · have := hcov 0 h0n
      rw [hsame 0 h0n rfl, ← D.fam_self (by omega : 1 ≤ i)] at this
      rwa [hαn]

end RiemannianDisk

end IvanovDisk
