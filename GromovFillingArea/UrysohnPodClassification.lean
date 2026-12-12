/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnHemisphere

/-!
# Pod widths of the hemisphere

* `widthInto_pod_two_hemi`: `widthInto Hemi (Pod 2) = π`. The `2`-pod is an interval: it injects
  into `ℝ` by `v ↦ v₀ - v₁`.
* `widthInto_pod_hemi`: `widthInto Hemi (Pod N) = 2π/3` for every `N ≥ 3`. The tripod map
  composed with the inclusion `Pod 3 ↪ Pod N` gives the upper bound.

So a third leg is exactly what lowers the width from `π` to `2π/3`, and more legs do not help.
-/

open Set Metric UrysohnWidth UrysohnStarPod UrysohnHemisphere Hemisphere
open scoped ENNReal

@[expose] public section

noncomputable section

namespace UrysohnPodClassification

/-! ### Two legs: an interval -/

/-- `v ↦ v₀ - v₁` on the `2`-pod. -/
def podTwoCoord (v : Pod 2) : ℝ := v.1 0 - v.1 1

theorem continuous_podTwoCoord : Continuous podTwoCoord :=
  ((continuous_apply 0).comp continuous_subtype_val).sub
    ((continuous_apply 1).comp continuous_subtype_val)

theorem podTwoCoord_injective : Function.Injective podTwoCoord := by
  intro v w h
  simp only [podTwoCoord] at h
  have hv0 := v.2.1 0
  have hv1 := v.2.1 1
  have hw0 := w.2.1 0
  have hw1 := w.2.1 1
  have hv : v.1 0 = 0 ∨ v.1 1 = 0 := by
    by_contra hc; push Not at hc
    exact absurd (v.2.2 0 1 hc.1 hc.2) (by decide)
  have hw : w.1 0 = 0 ∨ w.1 1 = 0 := by
    by_contra hc; push Not at hc
    exact absurd (w.2.2 0 1 hc.1 hc.2) (by decide)
  have e0 : v.1 0 = w.1 0 := by rcases hv with h1 | h1 <;> rcases hw with h2 | h2 <;> linarith
  have e1 : v.1 1 = w.1 1 := by linarith
  refine Subtype.ext (funext fun j => ?_)
  fin_cases j
  · exact e0
  · exact e1

theorem widthInto_pod_two_hemi : widthInto Hemi (Pod 2) = ENNReal.ofReal Real.pi := by
  refine le_antisymm ?_ ?_
  · exact (widthInto_le (ContinuousMap.const Hemi (centre 2))).trans
      ((fibreWidth_const_le _).trans ediam_hemi_le)
  · exact le_widthInto fun f => UrysohnFilling.ofReal_pi_le_fibreWidth_of_injective
      hemiIsometricFilling f.continuous continuous_podTwoCoord podTwoCoord_injective

/-! ### Three or more legs -/

/-- The inclusion `Pod 3 ↪ Pod N` for `N ≥ 3`. -/
def incVec {N : ℕ} (v : Pod 3) : Fin N → ℝ := fun j => if h : j.val < 3 then v.1 ⟨j, h⟩ else 0

theorem incVec_mem {N : ℕ} (v : Pod 3) : incVec (N := N) v ∈ Pod N := by
  refine ⟨fun j => ?_, fun i j hi hj => ?_⟩
  · simp only [incVec]
    split_ifs
    · exact v.2.1 _
    · exact le_rfl
  · simp only [incVec] at hi hj
    split_ifs at hi hj with h1 h2
    · exact Fin.ext (by simpa using congrArg Fin.val (v.2.2 _ _ hi hj))
    · exact absurd rfl hj
    · exact absurd rfl hi
    · exact absurd rfl hi

/-- The inclusion as a map of pods. -/
def inc {N : ℕ} (v : Pod 3) : Pod N := ⟨incVec v, incVec_mem v⟩

theorem continuous_inc {N : ℕ} : Continuous (inc (N := N)) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  simp only [incVec]
  split_ifs
  · exact (continuous_apply _).comp continuous_subtype_val
  · exact continuous_const

theorem inc_injective {N : ℕ} (hN : 3 ≤ N) : Function.Injective (inc (N := N)) := by
  intro v w h
  refine Subtype.ext (funext fun j => ?_)
  have := congrFun (congrArg Subtype.val h) ⟨j.val, by omega⟩
  simpa [inc, incVec, j.2] using this

/-- **`widthInto Hemi (Pod N) = 2π/3` for `N ≥ 3`.** -/
theorem widthInto_pod_hemi {N : ℕ} (hN : 3 ≤ N) :
    widthInto Hemi (Pod N) = ENNReal.ofReal (2 * Real.pi / 3) := by
  refine le_antisymm ?_ (two_pi_div_three_le_widthInto_pod hemiIsometricFilling N)
  refine (widthInto_le ⟨inc ∘ tri, continuous_inc.comp continuous_tri⟩).trans ?_
  change fibreWidth (inc ∘ tri) ≤ _
  rw [fibreWidth_comp_of_injective tri (inc_injective hN)]
  exact fibreWidth_tri_le

end UrysohnPodClassification

end

end
