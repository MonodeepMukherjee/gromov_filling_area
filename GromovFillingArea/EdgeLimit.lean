/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Convergence of one-dimensional boundary terms `∫ u_k w_k'` (step D, 1D core)

On `[a, b]`, let `u_k → u` uniformly (all continuous) and `w_k → w` uniformly with every
`w_k`, `w` `K`-Lipschitz. Then `∫ₐᵇ u_k · w_k' → ∫ₐᵇ u · w'`, where `w'` is the a.e.
derivative. The derivatives `w_k'` only converge weakly, so the proof goes through
polynomials: for a polynomial `p`, integration by parts for absolutely continuous functions
(`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`) gives
`∫ p w_k' = [p w_k]ₐᵇ - ∫ p' w_k`, which converges; Weierstrass approximation of `u` and the
uniform bound `|w_k'| ≤ K` handle the rest.

This is the one-dimensional core of the boundary-term hypothesis `hB` of
`GreenBox.integral_jac_eq_of_tendsto` (Ivanov route, M3b, step D).
-/

@[expose] public section

namespace EdgeLimit

open Set Filter Topology MeasureTheory intervalIntegral Polynomial

variable {a b : ℝ} {K : NNReal}

theorem abs_deriv_le {w : ℝ → ℝ} (hw : LipschitzWith K w) (x : ℝ) : |deriv w x| ≤ K := by
  rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hw

/-- `|∫ g w'| ≤ M K (b - a)` when `|g| ≤ M` on `[a, b]`. -/
theorem abs_integral_mul_deriv_le (hab : a ≤ b) {w g : ℝ → ℝ} (hw : LipschitzWith K w) {M : ℝ}
    (hg : ∀ x ∈ Icc a b, |g x| ≤ M) : |∫ x in a..b, g x * deriv w x| ≤ M * K * (b - a) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg a ⟨le_rfl, hab⟩)
  have h := norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x => g x * deriv w x) (C := M * K) fun x hx => by
      rw [uIoc_of_le hab] at hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hg x (Ioc_subset_Icc_self hx)) (abs_deriv_le hw x) (abs_nonneg _) hM
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at h

theorem ac_of_lipschitz {w : ℝ → ℝ} (hw : LipschitzWith K w) :
    AbsolutelyContinuousOnInterval w a b :=
  (hw.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval

theorem intervalIntegrable_mul_deriv (hab : a ≤ b) {w g : ℝ → ℝ} (hw : LipschitzWith K w)
    (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun x => g x * deriv w x) volume a b :=
  (ac_of_lipschitz (a := a) (b := b) hw).intervalIntegrable_deriv.continuousOn_mul
    (by rwa [uIcc_of_le hab])

theorem ac_poly (p : ℝ[X]) : AbsolutelyContinuousOnInterval (fun x => p.eval x) a b := by
  have hcd : ContDiff ℝ 1 (fun x : ℝ => p.eval x) := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      Polynomial.contDiff_aeval (𝕜 := ℝ) p 1
  obtain ⟨L, hL⟩ := hcd.contDiffOn.exists_lipschitzOnWith (s := uIcc a b)
    one_ne_zero (convex_uIcc a b) isCompact_uIcc
  exact hL.absolutelyContinuousOnInterval

/-- Uniform convergence of continuous integrands gives convergence of integrals. -/
theorem tendsto_integral_of_unif (hab : a ≤ b) {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : TendstoUniformlyOn F G atTop (Icc a b)) (hFc : ∀ k, ContinuousOn (F k) (Icc a b))
    (hG : ContinuousOn G (Icc a b)) :
    Tendsto (fun k => ∫ x in a..b, F k x) atTop (𝓝 (∫ x in a..b, G x)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hη : 0 < δ / (b - a + 1) := div_pos hδ (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hF _ hη)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, ← integral_sub ((hFc k).intervalIntegrable_of_Icc hab)
    (hG.intervalIntegrable_of_Icc hab)]
  have hb := norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x => F k x - G x) (C := δ / (b - a + 1)) fun x hx => by
      rw [uIoc_of_le hab] at hx
      have := hN k hk x (Ioc_subset_Icc_self hx)
      rw [Real.dist_eq, abs_sub_comm] at this
      rw [Real.norm_eq_abs]; exact this.le
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at hb
  calc |∫ x in a..b, F k x - G x| ≤ δ / (b - a + 1) * (b - a) := hb
    _ < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith

/-- Multiplying a uniformly convergent sequence by a bounded function keeps it uniform. -/
theorem unif_mul_bounded {s : Set ℝ} {c : ℝ → ℝ} {M : ℝ} (hc : ∀ x ∈ s, |c x| ≤ M)
    {w : ℕ → ℝ → ℝ} {w₀ : ℝ → ℝ} (hw : TendstoUniformlyOn w w₀ atTop s) :
    TendstoUniformlyOn (fun k x => c x * w k x) (fun x => c x * w₀ x) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hw ⊢
  intro ε hε
  have hη : 0 < ε / (|M| + 1) := div_pos hε (by positivity)
  filter_upwards [hw _ hη] with k hk x hx
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  have h1 := hk x hx
  rw [Real.dist_eq] at h1
  have hcx : |c x| ≤ |M| := (hc x hx).trans (le_abs_self M)
  calc |c x| * |w₀ x - w k x| ≤ |M| * |w₀ x - w k x| :=
        mul_le_mul_of_nonneg_right hcx (abs_nonneg _)
    _ ≤ |M| * (ε / (|M| + 1)) := mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg M]

variable {w : ℕ → ℝ → ℝ} {w₀ : ℝ → ℝ}

/-- For a polynomial `p`, `∫ p w_k' → ∫ p w'` (integration by parts). -/
theorem tendsto_poly (hab : a ≤ b) (p : ℝ[X]) (hwk : ∀ k, LipschitzWith K (w k))
    (hw₀ : LipschitzWith K w₀) (hw : TendstoUniformlyOn w w₀ atTop (Icc a b)) :
    Tendsto (fun k => ∫ x in a..b, p.eval x * deriv (w k) x) atTop
      (𝓝 (∫ x in a..b, p.eval x * deriv w₀ x)) := by
  have ibp : ∀ v : ℝ → ℝ, LipschitzWith K v → ∫ x in a..b, p.eval x * deriv v x =
      p.eval b * v b - p.eval a * v a - ∫ x in a..b, p.derivative.eval x * v x := by
    intro v hv
    rw [(ac_poly (a := a) (b := b) p).integral_mul_deriv_eq_deriv_mul (ac_of_lipschitz hv)]
    simp [Polynomial.deriv]
  simp_rw [ibp _ (hwk _), ibp _ hw₀]
  have hpt : ∀ x ∈ Icc a b, Tendsto (fun k => w k x) atTop (𝓝 (w₀ x)) :=
    fun x hx => hw.tendsto_at hx
  refine (((hpt b ⟨hab, le_rfl⟩).const_mul _).sub ((hpt a ⟨le_rfl, hab⟩).const_mul _)).sub ?_
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.derivative.continuous.continuousOn (s := Icc a b))
  refine tendsto_integral_of_unif hab
    (unif_mul_bounded (fun x hx => by simpa [Real.norm_eq_abs] using hM x hx) hw) (fun k => ?_) ?_
  · exact (p.derivative.continuous.continuousOn).mul (hwk k).continuous.continuousOn
  · exact (p.derivative.continuous.continuousOn).mul hw₀.continuous.continuousOn

/-- **Edge limit.** `u_k → u` and `w_k → w` uniformly on `[a, b]`, all `w_k, w` `K`-Lipschitz:
then `∫ₐᵇ u_k w_k' → ∫ₐᵇ u w'`. -/
theorem tendsto_edge (hab : a ≤ b) {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu : TendstoUniformlyOn u u₀ atTop (Icc a b)) (huc : ∀ k, ContinuousOn (u k) (Icc a b))
    (hu₀ : ContinuousOn u₀ (Icc a b)) (hwk : ∀ k, LipschitzWith K (w k))
    (hw₀ : LipschitzWith K w₀) (hw : TendstoUniformlyOn w w₀ atTop (Icc a b)) :
    Tendsto (fun k => ∫ x in a..b, u k x * deriv (w k) x) atTop
      (𝓝 (∫ x in a..b, u₀ x * deriv w₀ x)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set C : ℝ := K * (b - a) with hC
  have hC0 : 0 ≤ C := mul_nonneg K.coe_nonneg (sub_nonneg.2 hab)
  set η : ℝ := δ / (4 * (C + 1)) with hηdef
  have hη : 0 < η := div_pos hδ (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b u₀ hu₀ η hη
  have hJ := Metric.tendsto_atTop.1 (tendsto_poly hab p hwk hw₀ hw) (δ / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hJ
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu η hη)
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  have hk₁ : N₁ ≤ k := le_of_max_le_left hk
  have hk₂ : N₂ ≤ k := le_of_max_le_right hk
  have hpc : ContinuousOn (fun x => p.eval x) (Icc a b) := p.continuous.continuousOn
  -- split off the polynomial
  have e1 : ∫ x in a..b, u k x * deriv (w k) x =
      (∫ x in a..b, (u k x - p.eval x) * deriv (w k) x) +
        ∫ x in a..b, p.eval x * deriv (w k) x := by
    rw [← integral_add (intervalIntegrable_mul_deriv (g := fun x => u k x - p.eval x) hab (hwk k)
      ((huc k).sub hpc : ContinuousOn (fun x => u k x - p.eval x) (Icc a b)))
      (intervalIntegrable_mul_deriv hab (hwk k) hpc)]
    congr 1; ext x; ring
  have e2 : ∫ x in a..b, u₀ x * deriv w₀ x =
      (∫ x in a..b, (u₀ x - p.eval x) * deriv w₀ x) + ∫ x in a..b, p.eval x * deriv w₀ x := by
    rw [← integral_add (intervalIntegrable_mul_deriv (g := fun x => u₀ x - p.eval x) hab hw₀
      (hu₀.sub hpc : ContinuousOn (fun x => u₀ x - p.eval x) (Icc a b)))
      (intervalIntegrable_mul_deriv hab hw₀ hpc)]
    congr 1; ext x; ring
  have b1 : |∫ x in a..b, (u k x - p.eval x) * deriv (w k) x| ≤ 2 * η * K * (b - a) := by
    refine abs_integral_mul_deriv_le hab (hwk k) fun x hx => ?_
    have h1 := hN₂ k hk₂ x hx
    rw [Real.dist_eq] at h1
    have h2 := hp x hx
    calc |u k x - p.eval x| ≤ |u₀ x - u k x| + |p.eval x - u₀ x| := by
          rw [abs_sub_comm (u₀ x)]
          exact (abs_sub_le _ _ _).trans (by rw [abs_sub_comm (u₀ x)])
      _ ≤ 2 * η := by linarith
  have b2 : |∫ x in a..b, (u₀ x - p.eval x) * deriv w₀ x| ≤ η * K * (b - a) :=
    abs_integral_mul_deriv_le hab hw₀ fun x hx => by
      rw [abs_sub_comm]; exact (hp x hx).le
  have b3 := hN₁ k hk₁
  rw [Real.dist_eq] at b3 ⊢
  rw [e1, e2]
  have hηC : η * C ≤ δ / 4 := by
    rw [hηdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hrw : 2 * η * K * (b - a) = 2 * (η * C) := by rw [hC]; ring
  have hrw' : η * K * (b - a) = η * C := by rw [hC]; ring
  rw [hrw] at b1
  rw [hrw'] at b2
  calc |(∫ x in a..b, (u k x - p.eval x) * deriv (w k) x) +
        (∫ x in a..b, p.eval x * deriv (w k) x) -
        ((∫ x in a..b, (u₀ x - p.eval x) * deriv w₀ x) +
          ∫ x in a..b, p.eval x * deriv w₀ x)|
      ≤ |∫ x in a..b, (u k x - p.eval x) * deriv (w k) x| +
          |(∫ x in a..b, p.eval x * deriv (w k) x) - ∫ x in a..b, p.eval x * deriv w₀ x| +
          |∫ x in a..b, (u₀ x - p.eval x) * deriv w₀ x| := by
        have := abs_add_three (∫ x in a..b, (u k x - p.eval x) * deriv (w k) x)
          ((∫ x in a..b, p.eval x * deriv (w k) x) - ∫ x in a..b, p.eval x * deriv w₀ x)
          (-(∫ x in a..b, (u₀ x - p.eval x) * deriv w₀ x))
        rw [abs_neg] at this
        convert this using 2; ring
    _ < δ := by linarith

end EdgeLimit

end
