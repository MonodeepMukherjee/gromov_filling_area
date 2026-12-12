/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnCover
public import GromovFillingArea.UrysohnHemisphere
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected

/-!
# The hemisphere is simply connected; its circle width is `π`

* `SimplyConnectedSpace Hemi`, `LocallyPathConnectedSpace Hemi`: transported from the closed
  unit disk along `projHomeo`. The disk is convex, hence contractible and locally path-connected.
* `widthInto_circle_hemi`: **`widthInto Hemi S¹ = π`**. Every map from the hemisphere to the
  circle has a fibre of diameter `≥ π` (lift to `ℝ`). This is the first width bound here for
  a target with a cycle; boundary-only arguments cannot give it.
* `two_pi_div_three_le_widthInto_hemi_of_cover`: the `2π/3` bound for every target covered by a
  connected-Helly space, e.g. finite graphs through their universal-cover trees, once Helly for
  those trees is available.
-/

open Set Metric UrysohnWidth UrysohnTree UrysohnCover UrysohnHemisphere Hemisphere Filter
open scoped ENNReal Topology

@[expose] public section

noncomputable section

namespace UrysohnHemisphereCircle

/-- The closed unit disk in `ℂ`. -/
abbrev Disk : Set ℂ := closedBall (0 : ℂ) 1

instance : ContractibleSpace Disk :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

theorem isPathConnected_preimage_ball (x : Disk) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (((↑) : Disk → ℂ) ⁻¹' ball (x : ℂ) r) := by
  have hW : IsPathConnected (ball (x : ℂ) r ∩ Disk) :=
    ((convex_ball _ _).inter (convex_closedBall _ _)).isPathConnected
      ⟨x, mem_ball_self hr, x.2⟩
  have h := hW.preimage_coe inter_subset_right
  convert h using 1
  ext y
  simp only [mem_preimage, mem_inter_iff]
  exact ⟨fun h => ⟨h, y.2⟩, fun h => h.1⟩

instance : LocallyPathConnectedSpace Disk :=
  LocallyPathConnectedSpace.of_bases
    (fun x => by
      rw [nhds_subtype]
      exact (Metric.nhds_basis_ball (x := (x : ℂ))).comap _)
    (fun x _ hr => isPathConnected_preimage_ball x hr)

instance : ContractibleSpace Hemi := projHomeo.contractibleSpace

instance : SimplyConnectedSpace Hemi := inferInstance

instance : LocallyPathConnectedSpace Hemi := projHomeo.symm.locallyPathConnectedSpace

/-- **`widthInto Hemi S¹ = π`.** -/
theorem widthInto_circle_hemi : widthInto Hemi Circle2Pi = ENNReal.ofReal Real.pi :=
  le_antisymm ((widthInto_le (ContinuousMap.const Hemi (0 : Circle2Pi))).trans
      ((fibreWidth_const_le _).trans ediam_hemi_le))
    (ofReal_pi_le_widthInto_circle hemiIsometricFilling)

/-- The `2π/3` bound for every target covered by a connected-Helly space. -/
theorem two_pi_div_three_le_widthInto_hemi_of_cover {E Y : Type*} [TopologicalSpace E]
    [TopologicalSpace Y] {p : E → Y} (cov : IsCoveringMap p) (hsurj : Function.Surjective p)
    (hE : ConnectedHelly E) : ENNReal.ofReal (2 * Real.pi / 3) ≤ widthInto Hemi Y :=
  two_pi_div_three_le_widthInto_of_cover hemiIsometricFilling cov hsurj hE

end UrysohnHemisphereCircle

end

end
