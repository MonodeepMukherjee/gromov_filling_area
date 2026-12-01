/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PlanarProjectionBound

/-!
# The Rectifiable `16π²/27` Bound

For a `RectifiableIsometricFilling` (an isometric filling satisfying the area-formula
hypothesis of `RectifiableFilling`):

* `gromov_rectifiable_sixteen_pi_sq_div_27`: `16π²/27 ≤ μH[2](M)`.

In Riemannian terms (`μH[2] = (4/π) · Area`) this is `Area ≥ 4π³/27 ≈ 0.731 · 2π`, against
`π²/2` (`0.617 · 2π`) for arbitrary isometric fillings.

**Proof.** Let `q = threePointMap`, `S = range q`, and take `ν, n` from the area-formula field
for `q`, which is `1`-Lipschitz into `ℓ^∞_3`.

1. Each coordinate-pair projection of `S` contains `anchorRect (2π/3)`, of area `4π²/9`
   (`ThreeAnchorRectangle`). By the projection half of the field,
   `4π²/9 ≤ ∫⁻_S |n_k| dν` for each `k`.
2. Pointwise, `|n₀| + |n₁| + |n₂| ≤ (9/4) · 4/λ(B_{n})` (`PlanarProjectionBound`).
3. By the density half of the field, `∫⁻_S 4/λ(B_n) dν ≤ μH[2](S) ≤ μH[2](M)`.

So `3 · 4π²/9 ≤ (9/4) · μH[2](M)`, that is `16π²/27 ≤ μH[2](M)`.

The analytic content (Kirchheim's area formula and the projection area formula for
rectifiable sets, steps (c)–(d) of `plans/sixteen_pi_sq_27.md`) is the `area_formula` field of
`RectifiableIsometricFilling`, assumed and not proved here.
-/

open MeasureTheory Set RectifiableFilling PlanarProjection ThreeAnchor

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

namespace ThreeAnchorArea

theorem volume_anchorRect_twoThirds :
    volume (anchorRect (2 * Real.pi / 3)) = ENNReal.ofReal (4 * Real.pi ^ 2 / 9) := by
  rw [volume_anchorRect twoThirds_lt_pi]
  congr 1
  ring

/-- Every coordinate-pair projection of the three-anchor image has area at least `4π²/9`. -/
theorem le_volume_pairProj (F : IsometricFilling M) (k : Fin 3) :
    ENNReal.ofReal (4 * Real.pi ^ 2 / 9) ≤
      volume (pairProj (k + 1) (k + 2) '' range (threePointMap F)) := by
  rw [← volume_anchorRect_twoThirds]
  refine measure_mono ?_
  fin_cases k
  · exact threePointMap_proj_12_superset F
  · exact threePointMap_proj_20_superset F
  · exact threePointMap_proj_01_superset F

/-- Pointwise: `|n₀| + |n₁| + |n₂| ≤ (9/4) · 4/λ(B_n)` for a unit normal. -/
theorem sum_ofReal_abs_le {n : Fin 3 → ℝ} (h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    ENNReal.ofReal |n 0| + ENNReal.ofReal |n 1| + ENNReal.ofReal |n 2| ≤
      ENNReal.ofReal (9 / 4) * ENNReal.ofReal (supDensity n) := by
  have hb := four_ninths_mul_le_supDensity_of_unit h
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem ofReal_arith :
    ENNReal.ofReal (9 / 4) * ENNReal.ofReal (16 * Real.pi ^ 2 / 27) =
      3 * ENNReal.ofReal (4 * Real.pi ^ 2 / 9) := by
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end ThreeAnchorArea

open ThreeAnchorArea in
/-- **The rectifiable `16π²/27` bound.** Every rectifiable isometric filling of the circle of
length `2π` has `μH[2](M) ≥ 16π²/27 ≈ 5.849`. -/
theorem gromov_rectifiable_sixteen_pi_sq_div_27 (F : RectifiableIsometricFilling M) :
    ENNReal.ofReal (16 * Real.pi ^ 2 / 27) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (Set.univ : Set M) := by
  set G := F.toIsometricFilling
  set S := range (threePointMap G)
  obtain ⟨ν, n, hunit, hdens, hproj⟩ := F.area_formula _ (threePointMap_lipschitzWith G)
  have hS : MeasurableSet S :=
    (isCompact_range (threePointMap_lipschitzWith G).continuous).isClosed.measurableSet
  have hP : ∀ k : Fin 3, ENNReal.ofReal (4 * Real.pi ^ 2 / 9) ≤
      ∫⁻ y in S, ENNReal.ofReal |n y k| ∂ν :=
    fun k => (le_volume_pairProj G k).trans (hproj k)
  set c := ENNReal.ofReal (4 * Real.pi ^ 2 / 9)
  have h3 : ENNReal.ofReal (9 / 4) * ENNReal.ofReal (16 * Real.pi ^ 2 / 27) ≤
      ENNReal.ofReal (9 / 4) * Measure.hausdorffMeasure 2 (univ : Set M) := by
    rw [ofReal_arith]
    calc 3 * c = c + c + c := by ring
      _ ≤ ∫⁻ y in S, ENNReal.ofReal |n y 0| ∂ν + ∫⁻ y in S, ENNReal.ofReal |n y 1| ∂ν +
          ∫⁻ y in S, ENNReal.ofReal |n y 2| ∂ν := add_le_add (add_le_add (hP 0) (hP 1)) (hP 2)
      _ ≤ ∫⁻ y in S, (ENNReal.ofReal |n y 0| + ENNReal.ofReal |n y 1|) ∂ν +
          ∫⁻ y in S, ENNReal.ofReal |n y 2| ∂ν := add_le_add (le_lintegral_add _ _) le_rfl
      _ ≤ ∫⁻ y in S, (ENNReal.ofReal |n y 0| + ENNReal.ofReal |n y 1| +
          ENNReal.ofReal |n y 2|) ∂ν := le_lintegral_add _ _
      _ ≤ ∫⁻ y in S, ENNReal.ofReal (9 / 4) * ENNReal.ofReal (supDensity (n y)) ∂ν :=
          setLIntegral_mono' hS fun y hy => sum_ofReal_abs_le (hunit y hy)
      _ = ENNReal.ofReal (9 / 4) * ∫⁻ y in S, ENNReal.ofReal (supDensity (n y)) ∂ν :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (9 / 4) * Measure.hausdorffMeasure 2 S := by gcongr
      _ ≤ ENNReal.ofReal (9 / 4) * Measure.hausdorffMeasure 2 (univ : Set M) := by
          gcongr
          exact threePointMap_hausdorffMeasure_le G
  have hinv : ∀ x : ENNReal,
      x = ENNReal.ofReal (4 / 9) * (ENNReal.ofReal (9 / 4) * x) := by
    intro x
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc ENNReal.ofReal (16 * Real.pi ^ 2 / 27)
      = ENNReal.ofReal (4 / 9) * (ENNReal.ofReal (9 / 4) *
          ENNReal.ofReal (16 * Real.pi ^ 2 / 27)) := hinv _
    _ ≤ ENNReal.ofReal (4 / 9) * (ENNReal.ofReal (9 / 4) *
          Measure.hausdorffMeasure 2 (univ : Set M)) := by gcongr
    _ = Measure.hausdorffMeasure 2 (univ : Set M) := (hinv _).symm

end

end
