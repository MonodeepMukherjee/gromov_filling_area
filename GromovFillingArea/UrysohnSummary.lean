/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnHemisphereCircle
public import GromovFillingArea.UrysohnPodClassification
public import GromovFillingArea.UrysohnTreeComplex
public import GromovFillingArea.UrysohnTreeSet

/-!
# Urysohn width: summary theorems

* `filling_width_bounds`: universal lower bounds for every isometric filling of `S¹_{2π}`.
* `hemisphere_width_spectrum`: the sharp values for the round hemisphere.
-/

open Set Metric UrysohnWidth Hemisphere
open scoped ENNReal

@[expose] public section

noncomputable section

namespace UrysohnSummary

/-- **Universal width bounds for fillings.** Interval and discrete targets: `π`. Every finite
tree target (straight-edge tree set in any real inner product space) and tree complexes: `2π/3`. -/
theorem filling_width_bounds {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (F : IsometricFilling M) :
    ENNReal.ofReal Real.pi ≤ widthInto M ℝ ∧ ENNReal.ofReal Real.pi ≤ urysohnWidth 0 M ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : Set E),
        UrysohnTreeSet.IsTreeSet T → ENNReal.ofReal (2 * Real.pi / 3) ≤ widthInto M T) ∧
      (∀ k, ENNReal.ofReal (2 * Real.pi / 3) ≤ UrysohnTreeComplex.treeWidth k M) :=
  ⟨UrysohnFilling.ofReal_pi_le_widthInto_real F, UrysohnFilling.ofReal_pi_le_urysohnWidth_zero F,
    fun _ _ _ _ hT => UrysohnTreeSet.two_pi_div_three_le_widthInto_treeSet F hT,
    UrysohnTreeComplex.two_pi_div_three_le_treeWidth F⟩

/-- **The width spectrum of the round hemisphere.** -/
theorem hemisphere_width_spectrum :
    widthInto Hemi ℝ = ENNReal.ofReal Real.pi ∧
      urysohnWidth 0 Hemi = ENNReal.ofReal Real.pi ∧
      widthInto Hemi Circle2Pi = ENNReal.ofReal Real.pi ∧
      widthInto Hemi (UrysohnStarPod.Pod 2) = ENNReal.ofReal Real.pi ∧
      (∀ N, 3 ≤ N → widthInto Hemi (UrysohnStarPod.Pod N) = ENNReal.ofReal (2 * Real.pi / 3)) ∧
      UrysohnTreeComplex.treeWidth 1 Hemi = ENNReal.ofReal (2 * Real.pi / 3) ∧
      urysohnWidth 1 Hemi ≤ ENNReal.ofReal (2 * Real.pi / 3) :=
  ⟨UrysohnHemisphere.widthInto_real_hemi, UrysohnHemisphere.urysohnWidth_zero_hemi,
    UrysohnHemisphereCircle.widthInto_circle_hemi,
    UrysohnPodClassification.widthInto_pod_two_hemi,
    fun _ hN => UrysohnPodClassification.widthInto_pod_hemi hN,
    UrysohnTreeComplex.treeWidth_one_hemi, UrysohnHemisphereComplex.urysohnWidth_one_hemi_le⟩

end UrysohnSummary

end

end
