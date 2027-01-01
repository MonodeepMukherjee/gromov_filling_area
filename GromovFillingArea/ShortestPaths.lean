/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shortest curves in compact length spaces

In a compact metric space `X` whose distance is the infimum of the lengths of continuous
curves, any two points are joined by a curve `γ : ℝ → X` on `[0, 1]` whose length equals
their distance.

The proof has three steps.
1. Each almost-minimal curve is reparametrized by arc length, which makes it Lipschitz with
   constant equal to its length (`exists_reparam`).
2. The Lipschitz curves with fixed endpoints form a compact set in the pointwise topology,
   by Tychonoff's theorem (`isClosed_curves`, `IsCompact.exists_mapClusterPt`).
3. Length is lower semicontinuous in the pointwise topology (`lowerSemicontinuous_eVariationOn`),
   so a cluster point of the approximating curves has length at most `dist x y`.
-/

@[expose] public section

open scoped NNReal ENNReal
open Set Filter Topology

namespace ShortestPaths

variable {X : Type*} [MetricSpace X]

/-- A unit speed curve is `1`-Lipschitz on the interval it covers. -/
lemma dist_le_of_hasUnitSpeedOn {g : ℝ → X} {S : Set ℝ} (hU : HasUnitSpeedOn g S)
    {u w : ℝ} (hu : u ∈ S) (hw : w ∈ S) (huw : u ≤ w) : dist (g u) (g w) ≤ w - u := by
  have h := hU hu hw
  simp only [NNReal.coe_one, one_mul] at h
  rw [← edist_le_ofReal (sub_nonneg.2 huw)]
  calc edist (g u) (g w) ≤ eVariationOn g (S ∩ Icc u w) :=
        eVariationOn.edist_le g ⟨hu, le_refl u, huw⟩ ⟨hw, huw, le_refl w⟩
    _ = ENNReal.ofReal (w - u) := h

/-- A curve that is Lipschitz with constant `K` on `[0, 1]` has length at most `K`. -/
lemma eVariationOn_le_of_lipschitz {c : ℝ → X} {K : ℝ≥0}
    (hc : LipschitzOnWith K c (Icc (0:ℝ) 1)) :
    eVariationOn c (Icc (0:ℝ) 1) ≤ K := by
  have hid : MapsTo (id : ℝ → ℝ) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) := mapsTo_id _
  have h1 := hc.comp_eVariationOn_le hid
  have h2 : eVariationOn (id : ℝ → ℝ) (Icc (0:ℝ) 1) ≤ 1 := by
    have := (monotone_id.monotoneOn (Icc (0:ℝ) 1)).eVariationOn_le
      (a := 0) (b := 1) (by simp) (by simp)
    simpa using this
  calc eVariationOn c (Icc (0:ℝ) 1) = eVariationOn (c ∘ id) (Icc (0:ℝ) 1) := rfl
    _ ≤ K * eVariationOn (id : ℝ → ℝ) (Icc (0:ℝ) 1) := h1
    _ ≤ K * 1 := by gcongr
    _ = K := by simp

/-- Length on `[0, 1]` is lower semicontinuous for the pointwise topology on curves. -/
lemma lowerSemicontinuous_eVariationOn :
    LowerSemicontinuous (fun c : ℝ → X => eVariationOn c (Icc (0:ℝ) 1)) := by
  unfold eVariationOn
  refine lowerSemicontinuous_iSup (fun p => ?_)
  refine Continuous.lowerSemicontinuous ?_
  fun_prop

/-- Curves from `x` to `y` that are `C`-Lipschitz on `[0, 1]` form a closed set. -/
lemma isClosed_curves (x y : X) (C : ℝ) :
    IsClosed {c : ℝ → X | c 0 = x ∧ c 1 = y ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (c s) (c t) ≤ C * |s - t|} := by
  have : {c : ℝ → X | c 0 = x ∧ c 1 = y ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (c s) (c t) ≤ C * |s - t|} =
      {c | c 0 = x} ∩ {c | c 1 = y} ∩
        ⋂ s ∈ Icc (0:ℝ) 1, ⋂ t ∈ Icc (0:ℝ) 1, {c | dist (c s) (c t) ≤ C * |s - t|} := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter₂, and_assoc]
  rw [this]
  refine ((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) continuous_const)).inter ?_
  refine isClosed_biInter fun s _ => isClosed_biInter fun t _ => ?_
  have hcont : Continuous (fun c : ℝ → X => dist (c s) (c t)) := by fun_prop
  exact isClosed_le hcont continuous_const

/-- Arc-length reparametrization: every curve `f` on `[0, 1]` with finite length has a
reparametrization `c` with the same endpoints, no larger length, and Lipschitz constant equal
to its length. -/
lemma exists_reparam {f : ℝ → X} (hf : ContinuousOn f (Icc (0:ℝ) 1))
    (hV : eVariationOn f (Icc (0:ℝ) 1) ≠ ⊤) :
    ∃ c : ℝ → X, c 0 = f 0 ∧ c 1 = f 1 ∧
      eVariationOn c (Icc (0:ℝ) 1) ≤ eVariationOn f (Icc (0:ℝ) 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        dist (c s) (c t) ≤ (eVariationOn f (Icc (0:ℝ) 1)).toReal * |s - t| := by
  have hb : BoundedVariationOn f (Icc (0:ℝ) 1) := hV
  have hloc : LocallyBoundedVariationOn f (Icc (0:ℝ) 1) := hb.locallyBoundedVariationOn
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hV0 : 0 ≤ (eVariationOn f (Icc (0:ℝ) 1)).toReal := ENNReal.toReal_nonneg
  set φ : ℝ → ℝ := variationOnFromTo f (Icc (0:ℝ) 1) 0 with hφ
  set g : ℝ → X := naturalParameterization f (Icc (0:ℝ) 1) 0 with hg
  have hφc : ContinuousOn φ (Icc (0:ℝ) 1) := fun x hx =>
    (hb.continuousWithinAt_variationOnFromTo_iff h0 hx).2 (hf x hx)
  have hφ0 : φ 0 = 0 := variationOnFromTo.self _ _ _
  have hφ1 : φ 1 = (eVariationOn f (Icc (0:ℝ) 1)).toReal := by
    simp only [hφ, variationOnFromTo, zero_le_one, ite_true, inter_self]
  have hgφ : ∀ b ∈ Icc (0:ℝ) 1, g (φ b) = f b := fun b hb' =>
    edist_eq_zero.1 (edist_naturalParameterization_eq_zero hloc h0 hb')
  have hU : HasUnitSpeedOn g (φ '' Icc (0:ℝ) 1) :=
    has_unit_speed_naturalParameterization f hloc h0
  have hS : Icc (0:ℝ) (eVariationOn f (Icc (0:ℝ) 1)).toReal ⊆ φ '' Icc (0:ℝ) 1 := by
    have := intermediate_value_Icc zero_le_one hφc
    rwa [hφ0, hφ1] at this
  -- `g` is 1-Lipschitz on `[0, length]`
  have hgL : ∀ u ∈ Icc (0:ℝ) (eVariationOn f (Icc (0:ℝ) 1)).toReal,
      ∀ w ∈ Icc (0:ℝ) (eVariationOn f (Icc (0:ℝ) 1)).toReal, dist (g u) (g w) ≤ |u - w| := by
    intro u hu w hw
    rcases le_total u w with huw | hwu
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huw)]
      exact dist_le_of_hasUnitSpeedOn hU (hS hu) (hS hw) huw
    · rw [abs_of_nonneg (sub_nonneg.2 hwu), dist_comm]
      exact dist_le_of_hasUnitSpeedOn hU (hS hw) (hS hu) hwu
  have hc_mem : ∀ s ∈ Icc (0:ℝ) 1,
      (eVariationOn f (Icc (0:ℝ) 1)).toReal * s ∈
        Icc (0:ℝ) (eVariationOn f (Icc (0:ℝ) 1)).toReal := fun s hs =>
    ⟨mul_nonneg hV0 hs.1, mul_le_of_le_one_right hV0 hs.2⟩
  set c : ℝ → X := fun s => g ((eVariationOn f (Icc (0:ℝ) 1)).toReal * s) with hc
  have hdist : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (c s) (c t) ≤ (eVariationOn f (Icc (0:ℝ) 1)).toReal * dist s t := by
    intro s hs t ht
    have key := hgL _ (hc_mem s hs) _ (hc_mem t ht)
    rw [← mul_sub, abs_mul, abs_of_nonneg hV0, ← Real.dist_eq] at key
    exact key
  have hLip : LipschitzOnWith (Real.toNNReal (eVariationOn f (Icc (0:ℝ) 1)).toReal) c
      (Icc (0:ℝ) 1) := LipschitzOnWith.of_dist_le' fun s hs t ht => hdist s hs t ht
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · show g ((eVariationOn f (Icc (0:ℝ) 1)).toReal * 0) = f 0
    rw [mul_zero]
    have := hgφ 0 h0
    rwa [hφ0] at this
  · show g ((eVariationOn f (Icc (0:ℝ) 1)).toReal * 1) = f 1
    rw [mul_one, ← hφ1]
    exact hgφ 1 h1
  · calc eVariationOn c (Icc (0:ℝ) 1)
        ≤ ((Real.toNNReal (eVariationOn f (Icc (0:ℝ) 1)).toReal : ℝ≥0) : ℝ≥0∞) :=
          eVariationOn_le_of_lipschitz hLip
      _ = ENNReal.ofReal (eVariationOn f (Icc (0:ℝ) 1)).toReal := rfl
      _ = eVariationOn f (Icc (0:ℝ) 1) := ENNReal.ofReal_toReal hV
  · intro s hs t ht
    have := hdist s hs t ht
    rwa [Real.dist_eq] at this

/-- **Shortest curves in compact length spaces.** If `X` is compact and for every `ε > 0`
any two points are joined by a continuous curve on `[0, 1]` of length at most `dist x y + ε`,
then any two points `x y` are joined by a curve `γ` on `[0, 1]` of length exactly
`dist x y`. -/
theorem exists_shortest_curve [CompactSpace X]
    (hlen : ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ f : ℝ → X, ContinuousOn f (Icc (0:ℝ) 1) ∧
      f 0 = x ∧ f 1 = y ∧ eVariationOn f (Icc (0:ℝ) 1) ≤ ENNReal.ofReal (dist x y + ε))
    (x y : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      eVariationOn γ (Icc (0:ℝ) 1) = ENNReal.ofReal (dist x y) := by
  -- Step 1: arc-length reparametrized approximants, uniformly Lipschitz with constant dist + 1
  have hseq : ∀ n : ℕ, ∃ c : ℝ → X, c 0 = x ∧ c 1 = y ∧
      eVariationOn c (Icc (0:ℝ) 1) ≤ ENNReal.ofReal (dist x y + 1 / ((n:ℝ) + 1)) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (c s) (c t) ≤ (dist x y + 1) * |s - t| := by
    intro n
    have hn : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    obtain ⟨f, hfc, hf0, hf1, hfv⟩ := hlen x y _ hn
    have hne : eVariationOn f (Icc (0:ℝ) 1) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfv
    obtain ⟨c, hc0, hc1, hcv, hcL⟩ := exists_reparam hfc hne
    have hle1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    refine ⟨c, hc0.trans hf0, hc1.trans hf1, hcv.trans hfv, ?_⟩
    intro s hs t ht
    have hV : (eVariationOn f (Icc (0:ℝ) 1)).toReal ≤ dist x y + 1 :=
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hfv).trans (by linarith)
    exact (hcL s hs t ht).trans (mul_le_mul_of_nonneg_right hV (abs_nonneg _))
  choose c hc0 hc1 hcv hcL using hseq
  -- Step 2: the Lipschitz curves with these endpoints form a compact set
  set K : Set (ℝ → X) := {c : ℝ → X | c 0 = x ∧ c 1 = y ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (c s) (c t) ≤ (dist x y + 1) * |s - t|}
    with hK
  have hKmem : ∀ n, c n ∈ K := fun n => ⟨hc0 n, hc1 n, hcL n⟩
  have hle : Filter.map c atTop ≤ 𝓟 K :=
    Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' hKmem))
  obtain ⟨g, hgK, hmc⟩ := (isClosed_curves x y (dist x y + 1)).isCompact.exists_mapClusterPt
    (f := atTop) (u := c) hle
  refine ⟨g, hgK.1, hgK.2.1, le_antisymm ?_ ?_⟩
  -- Step 3: length is lower semicontinuous, so the limit has length at most dist x y
  · by_contra hcon
    rw [not_le] at hcon
    obtain ⟨t, hDt, htg⟩ := exists_between hcon
    have hev : ∀ᶠ c' in 𝓝 g, t < eVariationOn c' (Icc (0:ℝ) 1) :=
      lowerSemicontinuous_eVariationOn g t htg
    have hfreq := mapClusterPt_iff_frequently.1 hmc _ hev
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (dist x y + 1 / ((n:ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal (dist x y))) := by
      apply ENNReal.tendsto_ofReal
      simpa using (tendsto_const_nhds (x := dist x y)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hev2 := hlim.eventually (gt_mem_nhds hDt)
    obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hev2).exists
    exact (lt_irrefl t) ((hn1.trans_le (hcv n)).trans hn2)
  · have := eVariationOn.edist_le g (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
      (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp)
    rwa [hgK.1, hgK.2.1, edist_dist] at this

end ShortestPaths

end
