/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnTree
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.AddCircle

/-!
# Width bounds through covering maps (simply connected fillings)

Boundary-only arguments cannot bound the width of maps to targets with cycles: the identity
`S¹ → S¹` has fibres of diameter `0` on the boundary. For **simply connected** fillings
(disk-type, e.g. the hemisphere) the filling topology enters through lifting. Every map
`f : M → Y` lifts through a covering `p : E → Y`, and the fibres of the lift are contained in
those of `f`.

* `UrysohnWidth.fibreWidth_le_comp`: `fibreWidth F ≤ fibreWidth (p ∘ F)`.
* `two_pi_div_three_le_fibreWidth_of_cover`: if `E` is connected-Helly (e.g. the universal-cover
  tree of a finite graph), every `f : M → Y` has fibre width `≥ 2π/3`.
* `ofReal_pi_le_fibreWidth_of_cover_real`: if `E` injects continuously into `ℝ`, the bound is `π`.
* `ofReal_pi_le_fibreWidth_circle`: **every map from a simply connected filling to the circle has
  a fibre of diameter `≥ π`** (lift through `ℝ → S¹`). Here the topology of `M` is essential.
-/

open Set Metric UrysohnWidth UrysohnTree
open scoped ENNReal

@[expose] public section

noncomputable section

namespace UrysohnCover

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
  {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]

/-- A lift of `f` through a surjective covering map exists. -/
theorem exists_lift (F : IsometricFilling M) {p : E → Y} (cov : IsCoveringMap p)
    (hsurj : Function.Surjective p) (f : C(M, Y)) : ∃ G : C(M, E), p ∘ G = f := by
  obtain ⟨e₀, he₀⟩ := hsurj (f (F.ι 0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ := cov.existsUnique_continuousMap_lifts f (F.ι 0) e₀ he₀
  exact ⟨G, hG⟩

/-- **Covering by a connected-Helly space ⇒ width `≥ 2π/3`.** -/
theorem two_pi_div_three_le_fibreWidth_of_cover (F : IsometricFilling M) {p : E → Y}
    (cov : IsCoveringMap p) (hsurj : Function.Surjective p) (hE : ConnectedHelly E)
    (f : C(M, Y)) : ENNReal.ofReal (2 * Real.pi / 3) ≤ fibreWidth f := by
  obtain ⟨G, hG⟩ := exists_lift F cov hsurj f
  have h := two_pi_div_three_le_fibreWidth_of_connectedHelly F hE G.continuous
  calc ENNReal.ofReal (2 * Real.pi / 3) ≤ fibreWidth G := h
    _ ≤ fibreWidth (p ∘ G) := fibreWidth_le_comp G p
    _ = fibreWidth f := by rw [hG]

theorem two_pi_div_three_le_widthInto_of_cover (F : IsometricFilling M) {p : E → Y}
    (cov : IsCoveringMap p) (hsurj : Function.Surjective p) (hE : ConnectedHelly E) :
    ENNReal.ofReal (2 * Real.pi / 3) ≤ widthInto M Y :=
  le_widthInto fun f => two_pi_div_three_le_fibreWidth_of_cover F cov hsurj hE f

/-- **Covering by a space injecting into `ℝ` ⇒ width `≥ π`.** -/
theorem ofReal_pi_le_fibreWidth_of_cover_real (F : IsometricFilling M) {p : E → Y}
    (cov : IsCoveringMap p) (hsurj : Function.Surjective p) {e : E → ℝ} (he : Continuous e)
    (he' : Function.Injective e) (f : C(M, Y)) : ENNReal.ofReal Real.pi ≤ fibreWidth f := by
  obtain ⟨G, hG⟩ := exists_lift F cov hsurj f
  have h := UrysohnFilling.ofReal_pi_le_fibreWidth_of_injective F G.continuous he he'
  calc ENNReal.ofReal Real.pi ≤ fibreWidth G := h
    _ ≤ fibreWidth (p ∘ G) := fibreWidth_le_comp G p
    _ = fibreWidth f := by rw [hG]

/-- **Maps from a simply connected filling to the circle have width `≥ π`.** -/
theorem ofReal_pi_le_fibreWidth_circle (F : IsometricFilling M) (f : C(M, Circle2Pi)) :
    ENNReal.ofReal Real.pi ≤ fibreWidth f :=
  ofReal_pi_le_fibreWidth_of_cover_real F (AddCircle.isCoveringMap_coe (2 * Real.pi))
    QuotientAddGroup.mk_surjective continuous_id Function.injective_id f

theorem ofReal_pi_le_widthInto_circle (F : IsometricFilling M) :
    ENNReal.ofReal Real.pi ≤ widthInto M Circle2Pi :=
  le_widthInto fun f => ofReal_pi_le_fibreWidth_circle F f

end UrysohnCover

end

end
