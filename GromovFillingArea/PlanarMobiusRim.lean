/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PlanarMobius

/-!
# Direction order for arcs that may run along the unit circle

`PlanarMobius.dir_order_at` asks the arcs to stay in the open disk before time `1`. Here that
hypothesis is dropped: the arcs stay in the closed disk, so they may run along the circle.

Each arc is shrunk by half and then continued radially to its old end point:
`pushIn γ t = γ (2t) / 2` for `t ≤ 1/2` and `pushIn γ t = t γ 1` for `t ≥ 1/2`.
The new arcs stay in the open disk before time `1`, are still disjoint, keep the initial
directions and the end points, and start at `x / 2`. So `dir_order_at` applies to them at `x / 2`.

* `pushIn`: the modified arc.
* `exists_meet_of_pushIn_eq`: modified arcs meet only where the original arcs meet.
* `dir_order_at_closed`: `dir_order_at` for arcs in the closed disk.
-/

open Set Filter Topology Complex Real

@[expose] public section

noncomputable section

namespace PlanarMobius

/-- The arc `γ` shrunk by half, followed by the radial segment out to `γ 1`. -/
def pushIn (γ : ℝ → ℂ) (t : ℝ) : ℂ := (max t (1 / 2) : ℝ) * γ (min (2 * t) 1)

theorem pushIn_of_le (γ : ℝ → ℂ) {t : ℝ} (ht : t ≤ 1 / 2) : pushIn γ t = γ (2 * t) / 2 := by
  rw [pushIn, max_eq_right ht, min_eq_left (by linarith)]
  push_cast
  ring

theorem pushIn_of_ge (γ : ℝ → ℂ) {t : ℝ} (ht : 1 / 2 ≤ t) : pushIn γ t = t * γ 1 := by
  rw [pushIn, max_eq_left ht, min_eq_right (by linarith)]

theorem continuousOn_pushIn {γ : ℝ → ℂ} (hc : ContinuousOn γ (Ioc 0 1)) :
    ContinuousOn (pushIn γ) (Ioc 0 1) := by
  have hm : MapsTo (fun t : ℝ => min (2 * t) 1) (Ioc 0 1) (Ioc 0 1) := fun t ht =>
    ⟨lt_min (by linarith [ht.1]) one_pos, min_le_right _ _⟩
  have hr : Continuous fun t : ℝ => ((max t (1 / 2) : ℝ) : ℂ) := by fun_prop
  have h2 : Continuous fun t : ℝ => min (2 * t) 1 := by fun_prop
  exact hr.continuousOn.mul (hc.comp h2.continuousOn hm)

/-- Up to time `1/2` the modified arc has norm at most `1/2`. -/
theorem norm_pushIn_le_half {γ : ℝ → ℂ} (hbdd : ∀ t ∈ Ioc (0 : ℝ) 1, ‖γ t‖ ≤ 1) {t : ℝ}
    (ht0 : 0 < t) (ht : t ≤ 1 / 2) : ‖pushIn γ t‖ ≤ 1 / 2 := by
  rw [pushIn_of_le γ ht, norm_div, Complex.norm_two]
  have := hbdd (2 * t) ⟨by linarith, by linarith⟩
  linarith

/-- From time `1/2` on, the modified arc has norm `t`. -/
theorem norm_pushIn_radial {γ : ℝ → ℂ} (h1 : ‖γ 1‖ = 1) {t : ℝ} (ht : 1 / 2 ≤ t) :
    ‖pushIn γ t‖ = t := by
  rw [pushIn_of_ge γ ht, norm_mul, norm_real, Real.norm_of_nonneg (by linarith), h1, mul_one]

/-- A meeting of two modified arcs comes from a meeting of the original arcs, at times that are
equal only if the two given times are. -/
theorem exists_meet_of_pushIn_eq {α β : ℝ → ℂ} (hα : ∀ t ∈ Ioc (0 : ℝ) 1, ‖α t‖ ≤ 1)
    (hβ : ∀ t ∈ Ioc (0 : ℝ) 1, ‖β t‖ ≤ 1) (hα1 : ‖α 1‖ = 1) (hβ1 : ‖β 1‖ = 1) {s t : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) (h : pushIn α s = pushIn β t) :
    ∃ s' ∈ Ioc (0 : ℝ) 1, ∃ t' ∈ Ioc (0 : ℝ) 1, α s' = β t' ∧ (s' = t' → s = t) := by
  rcases le_or_gt s (1 / 2) with hs2 | hs2 <;> rcases le_or_gt t (1 / 2) with ht2 | ht2
  · refine ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, 2 * t,
      ⟨by linarith [ht.1], by linarith⟩, ?_, fun _ => by linarith⟩
    rw [pushIn_of_le α hs2, pushIn_of_le β ht2] at h
    exact (div_left_inj₀ two_ne_zero).1 h
  · have h' := norm_pushIn_le_half hα hs.1 hs2
    rw [h, norm_pushIn_radial hβ1 ht2.le] at h'
    linarith
  · have h' := norm_pushIn_le_half hβ ht.1 ht2
    rw [← h, norm_pushIn_radial hα1 hs2.le] at h'
    linarith
  · have hst : s = t := by
      have := congrArg (‖·‖) h
      rwa [norm_pushIn_radial hα1 hs2.le, norm_pushIn_radial hβ1 ht2.le] at this
    refine ⟨1, ⟨one_pos, le_rfl⟩, 1, ⟨one_pos, le_rfl⟩, ?_, fun _ => hst⟩
    rw [pushIn_of_ge α hs2.le, pushIn_of_ge β ht2.le, hst] at h
    exact mul_left_cancel₀ (by exact_mod_cast ht.1.ne') h

/-- Near time `0` the modified arc is the original one, shrunk by half, at double speed. -/
theorem pushIn_eventuallyEq (γ : ℝ → ℂ) : pushIn γ =ᶠ[𝓝[>] 0] fun t => γ (2 * t) / 2 := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with t ht
  exact pushIn_of_le γ ht

/-- **Direction order from boundary order** at any interior point, for arcs in the closed disk.
This is `dir_order_at` without the hypothesis that the arcs avoid the circle before time `1`. -/
theorem dir_order_at_closed {n : ℕ} {x : ℂ} (hx : ‖x‖ < 1) (γ : ℕ → ℝ → ℂ) (θ ψ : ℕ → ℝ)
    (hc : ∀ i < n, ContinuousOn (γ i) (Ioc 0 1))
    (hbdd : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, ‖γ i t‖ ≤ 1)
    (hne : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ≠ x)
    (hdir : ∀ i < n,
      Tendsto (fun t => (γ i t - x) / (‖γ i t - x‖ : ℂ)) (𝓝[>] 0) (𝓝 (exp (ψ i * I))))
    (hγx : ∀ i < n, Tendsto (γ i) (𝓝[>] 0) (𝓝 x))
    (hend : ∀ i < n, γ i 1 = exp (θ i * I))
    (hinj : ∀ i < n, ∀ j < n, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      γ i s = γ j t → i = j ∧ s = t)
    (hθ : ∀ i j, i < j → j < n → θ i < θ j) (hθw : ∀ i < n, θ i < θ 0 + 2 * π) :
    ∃ ψ' : ℕ → ℝ, (∀ i < n, exp (ψ' i * I) = exp (ψ i * I)) ∧
      (∀ i j, i < j → j < n → ψ' i ≤ ψ' j) ∧ ∀ i < n, ψ' i ≤ ψ' 0 + 2 * π := by
  have h1 : ∀ i < n, ‖γ i 1‖ = 1 := fun i hi => by rw [hend i hi, norm_exp_ofReal_mul_I]
  have hx2 : ‖x / 2‖ < 1 := by
    rw [norm_div, Complex.norm_two]
    linarith
  have h2t : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero two_pos).ge
  refine dir_order_at hx2 (fun i => pushIn (γ i)) θ ψ (fun i hi => continuousOn_pushIn (hc i hi))
    ?_ ?_ ?_ ?_ ?_ (fun i hi => ?_) ?_ hθ hθw
  · -- the new arcs stay in the closed disk
    intro i hi t ht
    rcases le_total t (1 / 2) with h | h
    · exact (norm_pushIn_le_half (hbdd i hi) ht.1 h).trans (by norm_num)
    · exact (norm_pushIn_radial (h1 i hi) h).trans_le ht.2
  · -- they avoid `x / 2`
    intro i hi t ht h
    rcases le_or_gt t (1 / 2) with ht2 | ht2
    · rw [pushIn_of_le _ ht2, div_left_inj₀ two_ne_zero] at h
      exact hne i hi (2 * t) ⟨by linarith [ht.1], by linarith⟩ h
    · have := congrArg (‖·‖) h
      rw [norm_pushIn_radial (h1 i hi) ht2.le, norm_div, Complex.norm_two] at this
      linarith
  · -- initial directions at `x / 2`
    intro i hi
    refine ((hdir i hi).comp h2t).congr' ?_
    filter_upwards [pushIn_eventuallyEq (γ i)] with t ht
    simp only [Function.comp_apply, ht]
    rw [← sub_div, norm_div, Complex.norm_two]
    push_cast
    rw [div_div_div_cancel_right₀ two_ne_zero]
  · -- they start at `x / 2`
    intro i hi
    exact (((hγx i hi).comp h2t).div_const 2).congr' (pushIn_eventuallyEq (γ i)).symm
  · -- they stay in the open disk before time `1`
    intro i hi t ht
    rcases le_total t (1 / 2) with h | h
    · exact (norm_pushIn_le_half (hbdd i hi) ht.1 h).trans_lt (by norm_num)
    · exact (norm_pushIn_radial (h1 i hi) h).trans_lt ht.2
  · -- same end points
    rw [pushIn_of_ge (γ i) (show (1 / 2 : ℝ) ≤ 1 by norm_num), hend i hi, ofReal_one, one_mul]
  · -- disjointness
    intro i hi j hj s hs t ht h
    obtain ⟨s', hs', t', ht', hmeet, hst⟩ :=
      exists_meet_of_pushIn_eq (hbdd i hi) (hbdd j hj) (h1 i hi) (h1 j hj) hs ht h
    obtain ⟨hij, hst'⟩ := hinj i hi j hj s' hs' t' ht' hmeet
    exact ⟨hij, hst hst'⟩

end PlanarMobius
