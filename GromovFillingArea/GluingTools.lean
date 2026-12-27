/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.BoundaryEdge

/-!
# Tools for gluing charts

* `Lip f`: `f` is Lipschitz with some constant; on a compact space this is stable under products;
* `exists_partition`: a Lipschitz partition of unity subordinate to given neighbourhoods of the
  points of a compact metric space, with only one function nonzero at a given point `x₀`;
* `eq_of_circ_eq_zero`: a Lipschitz function `S` with `∮ S dg = 0` for all Lipschitz `g` is
  constant on the boundary circle.
-/

@[expose] public section

namespace GluingTools

open Set Filter Topology MeasureTheory intervalIntegral TorusAnchors BoundaryEdge
open scoped NNReal

/-- Lipschitz with some constant. -/
def Lip {M : Type*} [PseudoEMetricSpace M] (f : M → ℝ) : Prop := ∃ K : ℝ≥0, LipschitzWith K f

section Lip

variable {M : Type*} [MetricSpace M] {f g : M → ℝ}

theorem Lip.continuous (hf : Lip f) : Continuous f := hf.choose_spec.continuous

theorem lip_of_abs {K : ℝ} (hK : 0 ≤ K) (h : ∀ x y, |f x - f y| ≤ K * dist x y) : Lip f :=
  ⟨⟨K, hK⟩, LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq]
    exact h x y⟩

theorem Lip.abs_le (hf : Lip f) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, |f x - f y| ≤ K * dist x y := by
  obtain ⟨K, hK⟩ := hf
  exact ⟨K, K.coe_nonneg, fun x y => by
    have := hK.dist_le_mul x y
    rwa [Real.dist_eq] at this⟩

theorem lip_const (c : ℝ) : Lip fun _ : M => c := ⟨0, LipschitzWith.const c⟩

theorem Lip.add (hf : Lip f) (hg : Lip g) : Lip fun x => f x + g x := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨K', hK'⟩ := hg
  exact ⟨K + K', hK.add hK'⟩

theorem lip_sum {α : Type*} (t : Finset α) {F : α → M → ℝ} (h : ∀ a ∈ t, Lip (F a)) :
    Lip fun x => ∑ a ∈ t, F a x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using lip_const 0
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem bounded_of_continuous [CompactSpace M] (hf : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun x => (hB x (mem_univ x)).trans (le_max_left _ _)⟩

theorem Lip.mul [CompactSpace M] (hf : Lip f) (hg : Lip g) : Lip fun x => f x * g x := by
  obtain ⟨A, hA0, hA⟩ := bounded_of_continuous hf.continuous
  obtain ⟨B, hB0, hB⟩ := bounded_of_continuous hg.continuous
  obtain ⟨K, hK0, hK⟩ := hf.abs_le
  obtain ⟨K', hK'0, hK'⟩ := hg.abs_le
  refine lip_of_abs (K := A * K' + B * K) (by positivity) fun x y => ?_
  calc |f x * g x - f y * g y| = |f x * (g x - g y) + g y * (f x - f y)| := by ring_nf
    _ ≤ |f x * (g x - g y)| + |g y * (f x - f y)| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |g y| * |f x - f y| := by rw [abs_mul, abs_mul]
    _ ≤ A * (K' * dist x y) + B * (K * dist x y) := by
        gcongr
        exacts [hA x, hK' x y, hB y, hK x y]
    _ = _ := by ring

theorem Lip.inv [CompactSpace M] (hf : Lip f) (hpos : ∀ x, 0 < f x) : Lip fun x => (f x)⁻¹ := by
  rcases isEmpty_or_nonempty M with h | h
  · exact ⟨0, fun x => h.elim x⟩
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  have hm := hpos x₀
  have hmin : ∀ x, f x₀ ≤ f x := fun x => hx₀ (mem_univ x)
  obtain ⟨K, hK0, hK⟩ := hf.abs_le
  refine lip_of_abs (K := K / f x₀ ^ 2) (by positivity) fun x y => ?_
  have hx := hpos x
  have hy := hpos y
  have h1 : (f x)⁻¹ - (f y)⁻¹ = (f y - f x) / (f x * f y) := by field_simp
  rw [h1, abs_div, abs_of_pos (mul_pos hx hy), abs_sub_comm, div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) (hK x y) (by positivity) ?_
  rw [sq]
  exact mul_le_mul (hmin x) (hmin y) hm.le hx.le

/-- **Lipschitz partition of unity**, with a single function at the base point `x₀`. -/
theorem exists_partition [CompactSpace M] {U : M → Set M} (hU : ∀ z, IsOpen (U z))
    (hzU : ∀ z, z ∈ U z) (x₀ : M) :
    ∃ (t : Finset M) (ρ : M → M → ℝ), x₀ ∈ t ∧ (∀ z, Lip (ρ z)) ∧ (∀ z y, 0 ≤ ρ z y) ∧
      (∀ y, ∑ z ∈ t, ρ z y = 1) ∧
      (∀ z, ∃ C : Set M, IsClosed C ∧ C ⊆ U z ∧ ∀ y ∉ C, ρ z y = 0) ∧
      ∀ z, z ≠ x₀ → ρ z x₀ = 0 := by
  classical
  choose r hr hrU using fun z => Metric.isOpen_iff.1 (hU z) z (hzU z)
  set R : M → ℝ := fun z => if z = x₀ then r z / 2 else min (r z / 2) (dist x₀ z) with hR
  have hRpos : ∀ z, 0 < R z := by
    intro z
    simp only [hR]
    split_ifs with h
    · exact half_pos (hr z)
    · exact lt_min (half_pos (hr z)) (dist_pos.2 (Ne.symm h))
  have hRr : ∀ z, R z < r z := by
    intro z
    have := hr z
    simp only [hR]
    split_ifs with h
    · linarith
    · exact (min_le_left _ _).trans_lt (by linarith)
  set η : M → M → ℝ := fun z y => max 0 (R z - dist y z) with hη
  have hη0 : ∀ z y, 0 ≤ η z y := fun z y => le_max_left _ _
  have hηL : ∀ z, Lip (η z) := by
    intro z
    refine lip_of_abs zero_le_one fun x y => ?_
    simp only [hη]
    rw [one_mul, max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show R z - dist x z - (R z - dist y z) = dist y z - dist x z by ring, dist_comm x y]
    exact abs_dist_sub_le y x z
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.elim_nhds_subcover (fun z => Metric.ball z (R z))
    fun z _ => Metric.ball_mem_nhds z (hRpos z)
  set t := insert x₀ t₀ with ht
  set Tot : M → ℝ := fun y => ∑ z ∈ t, η z y with hTot
  have hTpos : ∀ y, 0 < Tot y := by
    intro y
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht₀ (mem_univ y))
    refine Finset.sum_pos' (fun w _ => hη0 w y) ⟨z, Finset.mem_insert_of_mem hz, ?_⟩
    exact lt_max_of_lt_right (sub_pos.2 hyz)
  have hTL : Lip Tot := lip_sum t fun z _ => hηL z
  refine ⟨t, fun z y => η z y * (Tot y)⁻¹, Finset.mem_insert_self _ _,
    fun z => (hηL z).mul (hTL.inv hTpos), fun z y => mul_nonneg (hη0 z y)
      (inv_nonneg.2 (hTpos y).le), fun y => ?_, fun z => ?_, fun z hz => ?_⟩
  · rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ (hTpos y).ne'
  · refine ⟨Metric.closedBall z (R z), Metric.isClosed_closedBall,
      (Metric.closedBall_subset_ball (hRr z)).trans (hrU z), fun y hy => ?_⟩
    have : R z - dist y z ≤ 0 := by
      have : R z < dist y z := not_le.1 fun h => hy (Metric.mem_closedBall.2 h)
      linarith
    simp only [hη, max_eq_left this, zero_mul]
  · have : R z - dist x₀ z ≤ 0 := by
      simp only [hR, hz, ite_false]
      linarith [min_le_right (r z / 2) (dist x₀ z)]
    simp only [hη, max_eq_left this, zero_mul]

end Lip

section Circle

variable {M : Type*} [MetricSpace M] {ι : Circle2Pi → M}

/-- **The boundary weight is constant.** -/
theorem eq_of_circ_eq_zero (hι : RimBiLip ι) {S : M → ℝ} (hS : Lip S)
    (h0 : ∀ g : M → ℝ, Lip g → circ ι S g = 0) :
    ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), S (bpt ι t) = S (bpt ι 0) := by
  have hπ := Real.pi_pos
  have h2π : 0 < 2 * Real.pi := by positivity
  set φ : ℝ → ℝ := fun t => S (bpt ι t) with hφ
  have hφc : Continuous φ := hS.continuous.comp (lipschitz_bpt hι).continuous
  have hφp : Function.Periodic φ (2 * Real.pi) := fun t => by
    simp only [hφ, bpt_add_two_pi]
  set m : ℝ := (∫ t in (0 : ℝ)..2 * Real.pi, φ t) / (2 * Real.pi) with hm
  set γ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (φ s - m) with hγ
  have hc : Continuous fun s => φ s - m := hφc.sub continuous_const
  have hi : ∀ a b, IntervalIntegrable (fun s => φ s - m) volume a b := fun a b =>
    hc.intervalIntegrable a b
  have hder : ∀ t, HasDerivAt γ (φ t - m) t := fun t =>
    integral_hasDerivAt_right (hi 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have htot : ∫ s in (0 : ℝ)..2 * Real.pi, (φ s - m) = 0 := by
    rw [intervalIntegral.integral_sub (hφc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, hm, smul_eq_mul, sub_zero]
    field_simp
    ring
  have hγp : Function.Periodic γ (2 * Real.pi) := by
    intro t
    have hp : Function.Periodic (fun s => φ s - m) (2 * Real.pi) := fun s => by
      simp only [hφp s]
    have h1 := integral_add_adjacent_intervals (hi 0 t) (hi t (t + 2 * Real.pi))
    have h2 := hp.intervalIntegral_add_eq t 0
    rw [zero_add, htot] at h2
    simp only [hγ]
    rw [← h1, h2, add_zero]
  -- `γ` is Lipschitz, because `S` is bounded on the circle
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, LipschitzWith B γ := by
    obtain ⟨K, hK0, hK⟩ := hS.abs_le
    have hbd : ∀ t, |φ t - m| ≤ K * (2 * Real.pi) + |φ 0 - m| := by
      intro t
      have h1 : dist (bpt ι t) (bpt ι 0) ≤ 2 * Real.pi := by
        have h2 : dist (bpt ι t) (bpt ι 0) ≤ ‖((t : ℝ) : Circle2Pi)‖ := by
          refine (hι.le_dist _ _).trans ?_
          rw [AddCircle.coe_zero, dist_zero_right]
        refine h2.trans ((AddCircle.norm_le_half_period (2 * Real.pi) h2π.ne').trans ?_)
        rw [abs_of_pos h2π]
        linarith
      have h3 := hK (bpt ι t) (bpt ι 0)
      calc |φ t - m| = |(φ t - φ 0) + (φ 0 - m)| := by ring_nf
        _ ≤ |φ t - φ 0| + |φ 0 - m| := abs_add_le _ _
        _ ≤ K * (2 * Real.pi) + |φ 0 - m| := by
            gcongr
            exact h3.trans (mul_le_mul_of_nonneg_left h1 hK0)
    set B := K * (2 * Real.pi) + |φ 0 - m| with hBdef
    have hB0 : 0 ≤ B := by positivity
    refine ⟨⟨B, hB0⟩, lipschitzWith_of_nnNorm_deriv_le (fun t => (hder t).differentiableAt)
      fun t => ?_⟩
    rw [(hder t).deriv]
    exact NNReal.coe_le_coe.1 (hbd t)
  -- transplant `γ` to a Lipschitz function on `M`
  have hγbpt : ∀ s t, bpt ι s = bpt ι t → γ s = γ t := by
    intro s t hst
    have h1 : ((s - t : ℝ) : Circle2Pi) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact hι.injective hst
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).1 h1
    have : s = t + n • (2 * Real.pi) := by rw [hn]; ring
    rw [this]
    exact hγp.zsmul n t
  obtain ⟨K₁, hK₁⟩ := hι.anti
  have hrep : ∀ x ∈ range ι, ∃ t, bpt ι t = x := fun x hx =>
    let ⟨t, ht, _⟩ := exists_param_near hK₁ 0 hx
    ⟨t, ht⟩
  choose! a ha using hrep
  have hLa : LipschitzOnWith (B * K₁) (fun x => γ (a x)) (range ι) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    obtain ⟨t, ht, hd⟩ := exists_param_near hK₁ (a x) hy
    have h1 : γ (a y) = γ t := hγbpt _ _ (by rw [ha y hy, ht])
    rw [h1, dist_comm x y]
    refine (hB.dist_le_mul (a x) t).trans ?_
    rw [ha x hx] at hd
    rw [Real.dist_eq, abs_sub_comm, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hd B.coe_nonneg
  obtain ⟨g, hg, hge⟩ := hLa.extend_real
  have hgγ : (fun t => g (bpt ι t)) = γ := by
    funext t
    have hmem : bpt ι t ∈ range ι := ⟨_, rfl⟩
    rw [← hge hmem]
    exact hγbpt _ _ (ha _ hmem)
  -- the variance of `S` vanishes
  have hz := h0 g ⟨_, hg⟩
  have hsq : ∫ t in (0 : ℝ)..2 * Real.pi, (φ t - m) ^ 2 = 0 := by
    have h1 : ∫ t in (0 : ℝ)..2 * Real.pi, φ t * (φ t - m) = 0 := by
      rw [circ, hgγ] at hz
      rw [← hz]
      congr 1
      funext t
      rw [(hder t).deriv]
    have h2 : (fun t => (φ t - m) ^ 2) = fun t => φ t * (φ t - m) - m * (φ t - m) := by
      funext t
      ring
    have i1 : IntervalIntegrable (fun t => φ t * (φ t - m)) volume 0 (2 * Real.pi) :=
      (hφc.mul hc).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => m * (φ t - m)) volume 0 (2 * Real.pi) :=
      (continuous_const.mul hc).intervalIntegrable _ _
    rw [h2, intervalIntegral.integral_sub i1 i2, h1,
      intervalIntegral.integral_const_mul, htot]
    ring
  have hall : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), φ t = m := by
    by_contra hne
    push Not at hne
    obtain ⟨t, ht, htm⟩ := hne
    have hpos := intervalIntegral.integral_pos h2π ((hc.pow 2).continuousOn)
      (fun s _ => sq_nonneg _) ⟨t, ht, by
        exact (sq_pos_iff.2 (sub_ne_zero.2 htm))⟩
    exact hpos.ne' hsq
  intro t ht
  change φ t = φ 0
  rw [hall t ht, hall 0 ⟨le_rfl, h2π.le⟩]

end Circle

end GluingTools
