/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.MollifyConverge
public import GromovFillingArea.EdgeLimit
public import GromovFillingArea.IvanovBoxBoundary

/-!
# Green's theorem on a box for Lipschitz maps

For `K`-Lipschitz `F₁, F₂ : ℝ × ℝ → ℝ`,
`∫∫_box det D(F₁, F₂) = bdryLip F₁ F₂`, where `bdryLip` is the boundary term of
`GreenBox.bdry` written with derivatives of the restrictions to the edges (which exist a.e.
for Lipschitz maps). Proof: the mollifications `mollk k Fᵢ` are smooth, uniformly
`K`-Lipschitz, converge uniformly, and their Jacobians converge a.e. (step C); their boundary
terms converge edge by edge (`EdgeLimit.tendsto_edge`, step D). Then
`GreenBox.integral_jac_eq_of_tendsto` applies.

This completes M3b on a box (Ivanov route). In particular `∫∫ det DF` depends only on the
values of `F` on the boundary of the box (`integral_jac_congr_boundary_lip`), which is
Ivanov's Lemma 3.4 for Lipschitz maps on a box.
-/

@[expose] public section

namespace GreenLipschitz

open MeasureTheory Filter Topology Set LipschitzMollify GreenBox

/-- The boundary term of Green's theorem with edge-restriction derivatives. -/
noncomputable def bdryLip (F₁ F₂ : ℝ × ℝ → ℝ) (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  ((-∫ x in a₁..b₁, F₁ (x, b₂) * deriv (fun s => F₂ (s, b₂)) x) -
      -∫ x in a₁..b₁, F₁ (x, a₂) * deriv (fun s => F₂ (s, a₂)) x) +
    (∫ y in a₂..b₂, F₁ (b₁, y) * deriv (fun s => F₂ (b₁, s)) y) -
      ∫ y in a₂..b₂, F₁ (a₁, y) * deriv (fun s => F₂ (a₁, s)) y

/-- For differentiable `F₂`, the Green boundary term is `bdryLip`. -/
theorem bdry_eq_bdryLip {F₁ F₂ : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F₂) (a₁ a₂ b₁ b₂ : ℝ) :
    bdry F₁ F₂ a₁ a₂ b₁ b₂ = bdryLip F₁ F₂ a₁ a₂ b₁ b₂ := by
  simp only [bdry, bdryLip, fieldQ, fieldP, IvanovBox.fderiv_horiz (hF _),
    IvanovBox.fderiv_vert (hF _), intervalIntegral.integral_neg]

variable {K : NNReal} {F : ℝ × ℝ → ℝ}

theorem lipschitz_horiz (hF : LipschitzWith K F) (c : ℝ) : LipschitzWith K fun s => F (s, c) := by
  have h : LipschitzWith 1 fun s : ℝ => (s, c) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Prod.dist_eq]
  have := hF.comp h
  rw [mul_one] at this
  exact this

theorem lipschitz_vert (hF : LipschitzWith K F) (c : ℝ) : LipschitzWith K fun s => F (c, s) := by
  have h : LipschitzWith 1 fun s : ℝ => (c, s) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Prod.dist_eq]
  have := hF.comp h
  rw [mul_one] at this
  exact this

/-- `mollk k F → F` uniformly (everywhere). -/
theorem tendstoUniformly_mollk (hF : LipschitzWith K F) :
    TendstoUniformly (fun k => mollk k F) F atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have he : Tendsto (fun k => (K : ℝ) * eps k) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => (K : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (K : ℝ)
  filter_upwards [he.eventually (gt_mem_nhds hε)] with k hk x
  rw [dist_comm]
  exact (dist_moll_le hF (eps_pos k) x).trans_lt hk

theorem unif_horiz (hF : LipschitzWith K F) (c : ℝ) (s : Set ℝ) :
    TendstoUniformlyOn (fun k x => mollk k F (x, c)) (fun x => F (x, c)) atTop s :=
  ((tendstoUniformly_mollk hF).comp fun x => (x, c)).tendstoUniformlyOn

theorem unif_vert (hF : LipschitzWith K F) (c : ℝ) (s : Set ℝ) :
    TendstoUniformlyOn (fun k y => mollk k F (c, y)) (fun y => F (c, y)) atTop s :=
  ((tendstoUniformly_mollk hF).comp fun y => (c, y)).tendstoUniformlyOn

theorem continuous_mollk (hF : LipschitzWith K F) (k : ℕ) : Continuous (mollk k F) :=
  (lipschitzWith_moll hF (eps_pos k)).continuous

theorem lipschitz_mollk (hF : LipschitzWith K F) (k : ℕ) : LipschitzWith K (mollk k F) :=
  lipschitzWith_moll hF (eps_pos k)

variable {F₁ F₂ : ℝ × ℝ → ℝ}

theorem edge_h (h₁ : LipschitzWith K F₁) (h₂ : LipschitzWith K F₂) {a b : ℝ} (hab : a ≤ b)
    (c : ℝ) :
    Tendsto (fun k => ∫ x in a..b, mollk k F₁ (x, c) * deriv (fun s => mollk k F₂ (s, c)) x)
      atTop (𝓝 (∫ x in a..b, F₁ (x, c) * deriv (fun s => F₂ (s, c)) x)) :=
  EdgeLimit.tendsto_edge hab (unif_horiz h₁ c _)
    (fun k => ((continuous_mollk h₁ k).comp (continuous_id.prodMk continuous_const)).continuousOn)
    (h₁.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun k => lipschitz_horiz (lipschitz_mollk h₂ k) c) (lipschitz_horiz h₂ c)
    (unif_horiz h₂ c _)

theorem edge_v (h₁ : LipschitzWith K F₁) (h₂ : LipschitzWith K F₂) {a b : ℝ} (hab : a ≤ b)
    (c : ℝ) :
    Tendsto (fun k => ∫ y in a..b, mollk k F₁ (c, y) * deriv (fun s => mollk k F₂ (c, s)) y)
      atTop (𝓝 (∫ y in a..b, F₁ (c, y) * deriv (fun s => F₂ (c, s)) y)) :=
  EdgeLimit.tendsto_edge hab (unif_vert h₁ c _)
    (fun k => ((continuous_mollk h₁ k).comp (continuous_const.prodMk continuous_id)).continuousOn)
    (h₁.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun k => lipschitz_vert (lipschitz_mollk h₂ k) c) (lipschitz_vert h₂ c)
    (unif_vert h₂ c _)

/-- **Step D.** The Green boundary terms of the mollifications converge to `bdryLip`. -/
theorem tendsto_bdry_mollk (h₁ : LipschitzWith K F₁) (h₂ : LipschitzWith K F₂)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) :
    Tendsto (fun k => bdry (mollk k F₁) (mollk k F₂) a₁ a₂ b₁ b₂) atTop
      (𝓝 (bdryLip F₁ F₂ a₁ a₂ b₁ b₂)) := by
  have hd : ∀ k, Differentiable ℝ (mollk k F₂) := fun k =>
    (contDiff_moll h₂.continuous (eps_pos k)).differentiable (by simp)
  simp_rw [bdry_eq_bdryLip (hd _)]
  exact ((((edge_h h₁ h₂ ha₁ b₂).neg).sub (edge_h h₁ h₂ ha₁ a₂).neg).add
    (edge_v h₁ h₂ ha₂ b₁)).sub (edge_v h₁ h₂ ha₂ a₁)

/-- **Green's theorem on a box for Lipschitz maps.** -/
theorem integral_jac_eq_bdryLip (h₁ : LipschitzWith K F₁) (h₂ : LipschitzWith K F₂)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, jac F₁ F₂ (x, y)) = bdryLip F₁ F₂ a₁ a₂ b₁ b₂ :=
  integral_jac_eq_of_tendsto
    (fun k => (contDiff_moll h₁.continuous (eps_pos k)).of_le (by simp))
    (fun k => (contDiff_moll h₂.continuous (eps_pos k)).of_le (by simp))
    (L := K)
    (fun k x => norm_fderiv_le_of_lipschitz ℝ (lipschitz_mollk h₁ k))
    (fun k x => norm_fderiv_le_of_lipschitz ℝ (lipschitz_mollk h₂ k))
    ha₁ ha₂ (ae_restrict_of_ae (ae_tendsto_jac_mollk h₁ h₂)) (tendsto_bdry_mollk h₁ h₂ ha₁ ha₂)

end GreenLipschitz

end
