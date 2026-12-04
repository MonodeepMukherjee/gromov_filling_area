/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ThreePointEmbedding

/-!
# Lipschitz-parametrized isometric fillings

A `LipschitzParamFilling` is an `IsometricFilling` together with a Lipschitz surjection
`param : (Fin 2 → ℝ) → M` from a compact parameter domain. Unlike
`RectifiableIsometricFilling`, it carries **no analytic hypothesis**: Kirchheim's area formula
is not assumed. Every compact Riemannian surface with boundary admits such a parametrization
(finitely many charts on compact pieces, laid side by side in the plane).

This module proves the elementary facts used by the `16π²/27` assembly:

* `threeParam F`: the composite `threePointMap ∘ param`, Lipschitz on the parameter domain;
* `image_threeParam`: its image is `range (threePointMap F)`;
* `exists_lipschitzWith_threeParam`: a global Lipschitz extension to all of `ℝ²` with the
  same image of the parameter domain.
-/

open MeasureTheory Set
open scoped NNReal

@[expose] public section

noncomputable section

/-- An isometric filling with a Lipschitz parametrization by a compact subset of `ℝ²`. -/
structure LipschitzParamFilling (M : Type*) [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] extends IsometricFilling M where
  /-- The parameter domain. -/
  param_dom : Set (Fin 2 → ℝ)
  isCompact_param_dom : IsCompact param_dom
  /-- The parametrization. -/
  param : (Fin 2 → ℝ) → M
  lipschitz_param : ∃ K, LipschitzOnWith K param param_dom
  param_surj : param '' param_dom = univ

namespace LipschitzParamFilling

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The three-anchor map read through the parametrization. -/
def threeParam (F : LipschitzParamFilling M) : (Fin 2 → ℝ) → Fin 3 → ℝ :=
  threePointMap F.toIsometricFilling ∘ F.param

theorem lipschitzOnWith_threeParam (F : LipschitzParamFilling M) :
    ∃ K, LipschitzOnWith K (threeParam F) F.param_dom := by
  obtain ⟨K, hK⟩ := F.lipschitz_param
  refine ⟨1 * K, ?_⟩
  exact (threePointMap_lipschitzWith F.toIsometricFilling).comp_lipschitzOnWith hK

theorem image_threeParam (F : LipschitzParamFilling M) :
    threeParam F '' F.param_dom = range (threePointMap F.toIsometricFilling) := by
  rw [threeParam, image_comp, F.param_surj, image_univ]

/-- A global Lipschitz extension of `threeParam F` with the same image of the domain. -/
theorem exists_lipschitzWith_threeParam (F : LipschitzParamFilling M) :
    ∃ (K : ℝ≥0) (g : (Fin 2 → ℝ) → Fin 3 → ℝ), LipschitzWith K g ∧
      g '' F.param_dom = range (threePointMap F.toIsometricFilling) := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_threeParam F
  obtain ⟨g, hg, heq⟩ := hK.extend_pi
  exact ⟨K, g, hg, by rw [← heq.image_eq, image_threeParam]⟩

end LipschitzParamFilling
