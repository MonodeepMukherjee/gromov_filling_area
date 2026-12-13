/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.Interval.Set.Basic

/-!
# Ivanov route, milestone M4b (metric half): shortest paths meet only at their start

Ivanov (arXiv:0910.2257), proof of Lemma 2.3, first claim: if the directions from `x` to
`p₁` and `p₂` are uniquely defined and distinct, then shortest paths `γ₁, γ₂` from `x` to
`p₁, p₂` have no common point except `x`. The argument is metric: a common point `q` sits
at the same parameter `d(x, q)` on both paths, and following `γ₂` up to `q` and then `γ₁`
is another shortest path to `p₁` whose initial germ is that of `γ₂`.

Paths are unit-speed shortest paths `γ : ℝ → X` on `[0, T]`: `d(γ s, γ t) = |s - t|`.

* `param_eq_of_meet`: a common point has the same parameter on both paths.
* `splice_isUnitShortest`: the spliced path is again a unit-speed shortest path to `p₁`.
* `meet_only_at_start`: for any germ-determined notion of initial direction, unique
  directions that differ force the paths to meet only at parameter `0`.

The second half of Lemma 2.3 (disjoint arcs from `x` to `∂D` leave `x` in the boundary's
cyclic order) needs planar topology (a Jordan curve theorem), which neither Mathlib nor this
repo provides.
-/

@[expose] public section

namespace IvanovSplice

open Set

variable {X : Type*} [PseudoMetricSpace X]

/-- `γ` is a unit-speed shortest path on `[0, T]`. -/
def IsUnitShortest (γ : ℝ → X) (T : ℝ) : Prop :=
  ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (γ s) (γ t) = |s - t|

theorem dist_start {γ : ℝ → X} {T : ℝ} (hγ : IsUnitShortest γ T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : dist (γ 0) (γ t) = t := by
  rw [hγ 0 ⟨le_rfl, ht.1.trans ht.2⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]

/-- A common point of two unit-speed shortest paths from the same start has the same
parameter on both: it is `d(x, q)`. -/
theorem param_eq_of_meet {γ₁ γ₂ : ℝ → X} {T₁ T₂ a b : ℝ} (h₁ : IsUnitShortest γ₁ T₁)
    (h₂ : IsUnitShortest γ₂ T₂) (h0 : γ₁ 0 = γ₂ 0) (ha : a ∈ Icc 0 T₁) (hb : b ∈ Icc 0 T₂)
    (hq : γ₁ a = γ₂ b) : a = b := by
  rw [← dist_start h₁ ha, ← dist_start h₂ hb, h0, hq]

/-- Follow `γ₂` up to parameter `a`, then `γ₁`. -/
noncomputable def splice (γ₁ γ₂ : ℝ → X) (a : ℝ) : ℝ → X :=
  fun t => if t ≤ a then γ₂ t else γ₁ t

/-- Distance across the splice point: `s ≤ a < t`. -/
theorem splice_dist_mixed {γ₁ γ₂ : ℝ → X} {T₁ T₂ a : ℝ} (h₁ : IsUnitShortest γ₁ T₁)
    (h₂ : IsUnitShortest γ₂ T₂) (h0 : γ₁ 0 = γ₂ 0) (ha : a ∈ Icc 0 T₁) (haT₂ : a ≤ T₂)
    (hq : γ₁ a = γ₂ a) {s t : ℝ} (hs : s ∈ Icc 0 a) (ht : t ∈ Icc a T₁) :
    dist (γ₂ s) (γ₁ t) = t - s := by
  have hs₂ : s ∈ Icc 0 T₂ := ⟨hs.1, hs.2.trans haT₂⟩
  have ha₂ : a ∈ Icc 0 T₂ := ⟨ha.1, haT₂⟩
  have ht₁ : t ∈ Icc 0 T₁ := ⟨ha.1.trans ht.1, ht.2⟩
  apply le_antisymm
  · calc dist (γ₂ s) (γ₁ t) ≤ dist (γ₂ s) (γ₂ a) + dist (γ₁ a) (γ₁ t) := by
          rw [← hq]; exact dist_triangle _ _ _
      _ = (a - s) + (t - a) := by
          rw [h₂ s hs₂ a ha₂, h₁ a ha t ht₁, abs_sub_comm, abs_of_nonneg (by linarith [hs.2]),
            abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
      _ = t - s := by ring
  · have e1 := dist_start h₁ ht₁
    have e2 := dist_start h₂ hs₂
    have := dist_triangle (γ₁ 0) (γ₂ s) (γ₁ t)
    rw [h0] at e1 this
    linarith

/-- **Splicing.** The path that follows `γ₂` up to the common point `γ₁ a = γ₂ a` and then
`γ₁` is again a unit-speed shortest path on `[0, T₁]`. -/
theorem splice_isUnitShortest {γ₁ γ₂ : ℝ → X} {T₁ T₂ a : ℝ} (h₁ : IsUnitShortest γ₁ T₁)
    (h₂ : IsUnitShortest γ₂ T₂) (h0 : γ₁ 0 = γ₂ 0) (ha : a ∈ Icc 0 T₁) (haT₂ : a ≤ T₂)
    (hq : γ₁ a = γ₂ a) : IsUnitShortest (splice γ₁ γ₂ a) T₁ := by
  intro s hs t ht
  simp only [splice]
  by_cases hsa : s ≤ a <;> by_cases hta : t ≤ a <;> simp only [hsa, hta, ite_true, ite_false]
  · exact h₂ s ⟨hs.1, hsa.trans haT₂⟩ t ⟨ht.1, hta.trans haT₂⟩
  · rw [splice_dist_mixed h₁ h₂ h0 ha haT₂ hq ⟨hs.1, hsa⟩ ⟨(not_le.1 hta).le, ht.2⟩,
      abs_sub_comm, abs_of_nonneg (by linarith [not_le.1 hta])]
  · rw [dist_comm, splice_dist_mixed h₁ h₂ h0 ha haT₂ hq ⟨ht.1, hta⟩
      ⟨(not_le.1 hsa).le, hs.2⟩, abs_of_nonneg (by linarith [not_le.1 hsa])]
  · exact h₁ s hs t ht

omit [PseudoMetricSpace X] in
theorem splice_start (γ₁ γ₂ : ℝ → X) {a : ℝ} (ha : 0 ≤ a) : splice γ₁ γ₂ a 0 = γ₂ 0 := by
  simp [splice, ha]

omit [PseudoMetricSpace X] in
theorem splice_end (γ₁ γ₂ : ℝ → X) {a T : ℝ} (haT : a < T) : splice γ₁ γ₂ a T = γ₁ T := by
  simp [splice, not_le.2 haT]

omit [PseudoMetricSpace X] in
theorem splice_eqOn (γ₁ γ₂ : ℝ → X) (a : ℝ) : EqOn (splice γ₁ γ₂ a) γ₂ (Icc 0 a) :=
  fun _ ht => by simp [splice, ht.2]

/-- **Ivanov Lemma 2.3, first claim.** Let `dir` be any notion of initial direction that
depends only on the germ of a path on some `[0, ε]`, `ε > 0`. Suppose every unit-speed
shortest path from `x` to `p₁ = γ₁ T₁` has the direction of `γ₁` (uniqueness), and
`dir γ₂ ≠ dir γ₁`. Then `γ₁` and `γ₂` can meet only at parameter `0`, i.e. only at `x`. -/
theorem meet_only_at_start {D : Type*} (dir : (ℝ → X) → D)
    (hgerm : ∀ γ η : ℝ → X, ∀ ε > 0, EqOn γ η (Icc 0 ε) → dir γ = dir η)
    {γ₁ γ₂ : ℝ → X} {T₁ T₂ a : ℝ} (h₁ : IsUnitShortest γ₁ T₁) (h₂ : IsUnitShortest γ₂ T₂)
    (h0 : γ₁ 0 = γ₂ 0)
    (huniq : ∀ σ : ℝ → X, IsUnitShortest σ T₁ → σ 0 = γ₁ 0 → σ T₁ = γ₁ T₁ → dir σ = dir γ₁)
    (hdist : dir γ₂ ≠ dir γ₁) (ha : a ∈ Icc 0 T₁) (haT₁ : a < T₁) (haT₂ : a ≤ T₂)
    (hq : γ₁ a = γ₂ a) : a = 0 := by
  by_contra hne
  have hpos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm hne)
  have hσ := splice_isUnitShortest h₁ h₂ h0 ha haT₂ hq
  have hd := huniq _ hσ (by rw [splice_start _ _ ha.1, h0]) (splice_end _ _ haT₁)
  exact hdist ((hgerm _ _ a hpos (splice_eqOn γ₁ γ₂ a)).symm.trans hd)

end IvanovSplice

end
