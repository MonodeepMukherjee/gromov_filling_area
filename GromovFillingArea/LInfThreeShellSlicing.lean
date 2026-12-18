/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ThreePointEmbedding
public import GromovFillingArea.SliceCoareaBound

/-!
# Sup-sphere slicing of the `L^∞_3` image

Let `S = range (threePointMap F)` and `r(v) = dist threeCenter v`.

## Proved here

* `radial_lipschitzWith`, `radial_comp_threePointMap_lipschitzWith`: `r` and `r ∘ threePointMap F`
  are `1`-Lipschitz.
* `exists_boundary_dist_center_eq`: for `r ∈ [π/3, π/2]` the boundary image meets
  `sphere threeCenter r`; so does `S`.
* `exists_mem_sphere_of_connected`: if `M` is connected and some point of `S` lies within `r` of
  the centre, then `S` meets `sphere threeCenter r` (intermediate value theorem; the boundary
  supplies a point at distance `≥ π/3 ≥ r`).
* `slice_integral_twelve`: `∫₀^{π/3} 12 r dr = 2π²/3 > 16π²/27`.
* `two_pi_sq_div_three_le_of_slices`: the **coarea template**. *Assuming* the Eilenberg inequality
  `∫₀^{π/2} μH[1](S ∩ sphere r) dr ≤ μH[2] S` and the slice bound `12 r ≤ μH[1](S ∩ sphere r)` on
  `[0, π/3]`, conclude `2π²/3 ≤ μH[2] univ`.

## NOT proved here (honest scope)

* **The Eilenberg/coarea inequality for `μH`** is not in Mathlib and is an explicit hypothesis.
* **The slice lower bound `12 r`** is an explicit hypothesis. It does not follow from the
  boundary data: for `r < π/3` the image need not even meet `sphere threeCenter r` unless a point
  of `S` is within `r` of the centre, which needs a topological (degree) argument using
  `no_boundary_retraction`; and a length bound on a slice needs further topology.
  The "6-fold cube symmetry" does not supply it.
-/

open MeasureTheory Metric Set

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The radial sup-distance from the centre. -/
def radial (v : Fin 3 → ℝ) : ℝ := dist threeCenter v

theorem radial_lipschitzWith : LipschitzWith 1 radial :=
  LipschitzWith.dist_right threeCenter

theorem radial_comp_threePointMap_lipschitzWith (F : IsometricFilling M) :
    LipschitzWith 1 (radial ∘ threePointMap F) := by
  simpa using radial_lipschitzWith.comp (threePointMap_lipschitzWith F)

theorem continuous_radial_comp (F : IsometricFilling M) :
    Continuous (radial ∘ threePointMap F) :=
  (radial_comp_threePointMap_lipschitzWith F).continuous

/-- For `r ∈ [π/3, π/2]` some boundary point has sup-distance exactly `r` from the centre. -/
theorem exists_boundary_dist_center_eq (F : IsometricFilling M) {r : ℝ}
    (h1 : Real.pi / 3 ≤ r) (h2 : r ≤ Real.pi / 2) :
    ∃ θ : Circle2Pi, dist threeCenter (threePointMap F (F.ι θ)) = r := by
  have hπ := Real.pi_pos
  refine ⟨((r - Real.pi / 6 : ℝ) : Circle2Pi), ?_⟩
  rw [threePointMap_boundary_dist_center,
    dist_coe_zero_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
    dist_coe_twoThirds_of_mem (by linarith) (by linarith),
    dist_coe_fourThirds_of_mem (by linarith) (by linarith),
    abs_of_nonneg (by linarith : 0 ≤ r - Real.pi / 6)]
  rw [min_eq_left (show r - Real.pi / 6 ≤ 2 * Real.pi / 3 - (r - Real.pi / 6) by linarith),
    min_eq_left (show r - Real.pi / 6 ≤ r - Real.pi / 6 + 2 * Real.pi / 3 by linarith),
    abs_of_nonneg (by linarith : 0 ≤ r - Real.pi / 6 - Real.pi / 6)]
  ring

/-- The image meets `sphere threeCenter r` for `r ∈ [π/3, π/2]`. -/
theorem range_inter_sphere_nonempty (F : IsometricFilling M) {r : ℝ}
    (h1 : Real.pi / 3 ≤ r) (h2 : r ≤ Real.pi / 2) :
    (range (threePointMap F) ∩ sphere threeCenter r).Nonempty := by
  obtain ⟨θ, hθ⟩ := exists_boundary_dist_center_eq F h1 h2
  exact ⟨threePointMap F (F.ι θ), ⟨F.ι θ, rfl⟩, by rw [mem_sphere, dist_comm]; exact hθ⟩

/-- Intermediate value: connected `M` and a point of the image within `r` of the centre force
the image to meet `sphere threeCenter r` for `r ≤ π/3`. -/
theorem exists_mem_sphere_of_connected [ConnectedSpace M] (F : IsometricFilling M) {r : ℝ}
    (hr : r ≤ Real.pi / 3) (hx : ∃ x : M, dist threeCenter (threePointMap F x) ≤ r) :
    (range (threePointMap F) ∩ sphere threeCenter r).Nonempty := by
  obtain ⟨x, hx⟩ := hx
  have hy := pi_div_three_le_threePointMap_boundary_dist_center F 0
  have hmem : r ∈ Icc ((radial ∘ threePointMap F) x) ((radial ∘ threePointMap F) (F.ι 0)) :=
    ⟨hx, hr.trans hy⟩
  obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ (F.ι 0))
    (continuous_radial_comp F).continuousOn hmem
  exact ⟨threePointMap F z, ⟨z, rfl⟩, by rw [mem_sphere, dist_comm]; exact hz⟩

/-- `∫₀^{π/3} 12 r dr = 2π²/3`. -/
theorem slice_integral_twelve :
    (∫ r in (0 : ℝ)..(Real.pi / 3), 12 * r) = 2 * Real.pi ^ 2 / 3 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- `2π²/3` exceeds the coordinate-pair ceiling `16π²/27`. -/
theorem sixteen_pi_sq_div_27_lt : 16 * Real.pi ^ 2 / 27 < 2 * Real.pi ^ 2 / 3 := by
  have := Real.pi_pos
  nlinarith [sq_pos_of_pos this]

/-- **Coarea template.** Under the Eilenberg inequality for the radial map and the slice bound
`12 r ≤ μH[1] (S ∩ sphere r)` on `[0, π/3]`, the area is at least `2π²/3`. -/
theorem two_pi_sq_div_three_le_of_slices (F : IsometricFilling M)
    (h_eil : ∫⁻ r in Icc (0 : ℝ) (Real.pi / 2),
        MeasureTheory.Measure.hausdorffMeasure 1 (range (threePointMap F) ∩ sphere threeCenter r) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (range (threePointMap F)))
    (h_slice : ∀ r ∈ Icc (0 : ℝ) (Real.pi / 3), ENNReal.ofReal (12 * r) ≤
      MeasureTheory.Measure.hausdorffMeasure 1 (range (threePointMap F) ∩ sphere threeCenter r)) :
    ENNReal.ofReal (2 * Real.pi ^ 2 / 3) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  have hπ := Real.pi_pos
  have hint : IntegrableOn (fun r : ℝ => 12 * r) (Icc 0 (Real.pi / 3)) :=
    (continuous_const.mul continuous_id).integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 (Real.pi / 3))] fun r : ℝ => 12 * r :=
    ae_restrict_of_forall_mem measurableSet_Icc fun r hr => by
      simp only [Pi.zero_apply]; linarith [hr.1]
  have h1 : ENNReal.ofReal (2 * Real.pi ^ 2 / 3) =
      ∫⁻ r in Icc (0 : ℝ) (Real.pi / 3), ENNReal.ofReal (12 * r) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity), slice_integral_twelve]
  conv_lhs => rw [h1]
  calc _ ≤ ∫⁻ r in Icc (0 : ℝ) (Real.pi / 3), MeasureTheory.Measure.hausdorffMeasure 1
          (range (threePointMap F) ∩ sphere threeCenter r) :=
        setLIntegral_mono' measurableSet_Icc h_slice
    _ ≤ ∫⁻ r in Icc (0 : ℝ) (Real.pi / 2), MeasureTheory.Measure.hausdorffMeasure 1
          (range (threePointMap F) ∩ sphere threeCenter r) :=
        lintegral_mono_set (Icc_subset_Icc le_rfl (by linarith))
    _ ≤ _ := h_eil.trans (threePointMap_hausdorffMeasure_le F)

end

end
