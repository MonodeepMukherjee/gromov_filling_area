/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.MultiBandAreaBound

/-!
# Nested Multi-Shell Area Decomposition in `Fin K → ℂ`

Continuing `MultiBandAreaBound` (`R₁ = 2/π`, `R₃ = 2/(9π)`, `R₅ = 2/(25π)`):
1. **Strict `4/π` criterion.** If the core band of `S = range (oddHarmonicVectorMap 2 ∘ K_F)`
   has `μH[2] > 4/(81π)`, then `4/π < μH[2] univ`. In particular this holds when the `1`-th
   coordinate (`f̂(3)`) of the core slice covers a closed disk of radius `r > R₃`
   (`two_band_breaks_four_div_pi_of_core_cover`), or covers the disk of radius `R₃` plus a
   disjoint measurable patch of positive area (`two_band_breaks_four_div_pi_of_core_patch`).
2. **Three shells in `Fin 3 → ℂ`.** `shell0 = {R₃ < ‖v 0‖}`, `shell1 = {R₅ < ‖v 0‖ ≤ R₃}` and
   `core2 = {‖v 0‖ ≤ R₅}` split every `S` exactly, and the outer shell of the `3`-mode image
   has `μH[2] ≥ 320/(81π)`.

The covering hypotheses in (1) are **not** proved here; these theorems only show what such a
covering would buy.
-/

open MeasureTheory Metric Set BoundedContinuousFunction AddCircle

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- `π (2 / (9π))² = 4 / (81π)`: the area of the `3`-mode disk. -/
theorem pi_mul_R3_sq : Real.pi * (2 / (9 * Real.pi)) ^ 2 = 4 / (81 * Real.pi) := by
  have := Real.pi_pos
  field_simp
  ring

/-- `4/π = 320/(81π) + 4/(81π)` as extended reals. -/
theorem ofReal_four_div_pi_split :
    ENNReal.ofReal (4 / Real.pi) =
      ENNReal.ofReal (320 / (81 * Real.pi)) + ENNReal.ofReal (4 / (81 * Real.pi)) := by
  have hπ := Real.pi_pos
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- **Strict criterion:** a core band heavier than `4/(81π)` beats the `4/π` barrier. -/
theorem four_div_pi_lt_of_core_gt (F : IsometricFilling M)
    (h_no_retract : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ : Circle2Pi, r (F.ι θ) = θ)
    (h_core : ENNReal.ofReal (4 / (81 * Real.pi)) <
      MeasureTheory.Measure.hausdorffMeasure 2
        (range (oddHarmonicVectorMap 2 ∘ kuratowskiBanach F) ∩ bandCore)) :
    ENNReal.ofReal (4 / Real.pi) <
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  rw [ofReal_four_div_pi_split]
  exact lt_of_lt_of_le (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top h_core)
    (two_band_area_bound F h_no_retract)

/-- The core band dominates the area of its `1`-th coordinate projection. -/
theorem core_hausdorffMeasure_ge_proj (F : IsometricFilling M) (s : Set ℂ)
    (h_cover : s ⊆ (fun v : Fin 2 → ℂ => v 1) ''
      (range (oddHarmonicVectorMap 2 ∘ kuratowskiBanach F) ∩ bandCore)) :
    volume s ≤ MeasureTheory.Measure.hausdorffMeasure 2
      (range (oddHarmonicVectorMap 2 ∘ kuratowskiBanach F) ∩ bandCore) :=
  (volume_le_hausdorffMeasure_two_complex s).trans
    ((measure_mono h_cover).trans (hausdorffMeasure_image_eval_le _ _))

/-- **Theorem 1 (Core-Disk Cover Breaks `4/π`):** if the `f̂(3)`-projection of the core slice
covers a closed disk of radius `r_core > 2/(9π)`, then `4/π < μH[2] univ`. -/
theorem two_band_breaks_four_div_pi_of_core_cover (F : IsometricFilling M)
    (h_no_retract : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ : Circle2Pi, r (F.ι θ) = θ)
    {r_core : ℝ} (hr : 2 / (9 * Real.pi) < r_core)
    (h_cover : Metric.closedBall (0 : ℂ) r_core ⊆ (fun v : Fin 2 → ℂ => v 1) ''
      (range (oddHarmonicVectorMap 2 ∘ kuratowskiBanach F) ∩ bandCore)) :
    ENNReal.ofReal (4 / Real.pi) <
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  have hπ := Real.pi_pos
  have h0 : (0 : ℝ) < 2 / (9 * Real.pi) := by positivity
  refine four_div_pi_lt_of_core_gt F h_no_retract ?_
  refine lt_of_lt_of_le ?_ (core_hausdorffMeasure_ge_proj F _ h_cover)
  rw [volume_closedBall_zero_complex (h0.trans hr).le,
    ENNReal.ofReal_lt_ofReal_iff (by have := h0.trans hr; positivity), ← pi_mul_R3_sq]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr h0.le two_ne_zero) hπ

/-- **Theorem 1' (Core-Disk Plus Patch):** if the `f̂(3)`-projection of the core slice covers
the closed disk of radius `2/(9π)` together with a disjoint measurable patch `P` of positive
area, then `4/π < μH[2] univ`. -/
theorem two_band_breaks_four_div_pi_of_core_patch (F : IsometricFilling M)
    (h_no_retract : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ : Circle2Pi, r (F.ι θ) = θ)
    (P : Set ℂ) (hP_pos : 0 < volume P)
    (hP_disj : Disjoint P (Metric.closedBall (0 : ℂ) (2 / (9 * Real.pi))))
    (h_cover : P ∪ Metric.closedBall (0 : ℂ) (2 / (9 * Real.pi)) ⊆
      (fun v : Fin 2 → ℂ => v 1) ''
        (range (oddHarmonicVectorMap 2 ∘ kuratowskiBanach F) ∩ bandCore)) :
    ENNReal.ofReal (4 / Real.pi) <
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  have hπ := Real.pi_pos
  refine four_div_pi_lt_of_core_gt F h_no_retract ?_
  refine lt_of_lt_of_le ?_ (core_hausdorffMeasure_ge_proj F _ h_cover)
  rw [measure_union hP_disj measurableSet_closedBall,
    volume_closedBall_zero_complex (by positivity), pi_mul_R3_sq, add_comm]
  exact ENNReal.lt_add_right ENNReal.ofReal_ne_top hP_pos.ne'

/-! ### Three radial shells in `Fin 3 → ℂ` -/

/-- Outer shell `2/(9π) < ‖v 0‖`. -/
def shell0 : Set (Fin 3 → ℂ) := {v | 2 / (9 * Real.pi) < ‖v 0‖}

/-- Middle shell `2/(25π) < ‖v 0‖ ≤ 2/(9π)`. -/
def shell1 : Set (Fin 3 → ℂ) :=
  {v | 2 / (25 * Real.pi) < ‖v 0‖ ∧ ‖v 0‖ ≤ 2 / (9 * Real.pi)}

/-- Inner core `‖v 0‖ ≤ 2/(25π)`. -/
def core2 : Set (Fin 3 → ℂ) := {v | ‖v 0‖ ≤ 2 / (25 * Real.pi)}

/-- The closed ball `‖v 0‖ ≤ 2/(9π)` in `Fin 3 → ℂ` (helper). -/
def innerBall3 : Set (Fin 3 → ℂ) := {v | ‖v 0‖ ≤ 2 / (9 * Real.pi)}

theorem R5_le_R3 : 2 / (25 * Real.pi) ≤ 2 / (9 * Real.pi) := by
  have := Real.pi_pos
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)

theorem measurableSet_innerBall3 : MeasurableSet innerBall3 :=
  (isClosed_le (continuous_norm.comp (continuous_apply 0)) continuous_const).measurableSet

theorem measurableSet_core2 : MeasurableSet core2 :=
  (isClosed_le (continuous_norm.comp (continuous_apply 0)) continuous_const).measurableSet

theorem shell0_disjoint_shell1 : Disjoint shell0 shell1 := by
  rw [Set.disjoint_left]
  rintro v (h0 : _ < ‖v 0‖) ⟨_, (h1 : ‖v 0‖ ≤ _)⟩
  exact absurd h1 (not_le.mpr h0)

theorem shell1_disjoint_core2 : Disjoint shell1 core2 := by
  rw [Set.disjoint_left]
  rintro v ⟨(h1 : _ < ‖v 0‖), _⟩ (h2 : ‖v 0‖ ≤ _)
  exact absurd h2 (not_le.mpr h1)

theorem shell0_disjoint_core2 : Disjoint shell0 core2 := by
  rw [Set.disjoint_left]
  intro v (h0 : _ < ‖v 0‖) (h2 : ‖v 0‖ ≤ _)
  exact absurd (h2.trans R5_le_R3) (not_le.mpr h0)

/-- **Theorem 2 (Three-Shell Decomposition):** for every `S ⊆ Fin 3 → ℂ`,
`μH[2] S = μH[2](S ∩ core2) + μH[2](S ∩ shell1) + μH[2](S ∩ shell0)`. -/
theorem three_shell_decomposition (S : Set (Fin 3 → ℂ)) :
    MeasureTheory.Measure.hausdorffMeasure 2 S =
      MeasureTheory.Measure.hausdorffMeasure 2 (S ∩ core2) +
        MeasureTheory.Measure.hausdorffMeasure 2 (S ∩ shell1) +
          MeasureTheory.Measure.hausdorffMeasure 2 (S ∩ shell0) := by
  have e0 : S \ innerBall3 = S ∩ shell0 := by
    ext v
    simp [innerBall3, shell0]
  have e1 : S ∩ innerBall3 ∩ core2 = S ∩ core2 := by
    ext v
    simp only [mem_inter_iff, innerBall3, core2, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans R5_le_R3⟩, h.2⟩⟩
  have e2 : (S ∩ innerBall3) \ core2 = S ∩ shell1 := by
    ext v
    simp only [mem_sdiff, mem_inter_iff, innerBall3, core2, shell1, mem_ofPred_eq, not_le]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  rw [← measure_inter_add_sdiff S measurableSet_innerBall3, e0,
    ← measure_inter_add_sdiff (S ∩ innerBall3) measurableSet_core2, e1, e2]

/-- The `0`-th coordinate of `S₃ ∩ shell0` contains the planar outer annulus. -/
theorem planarOuterAnnulus_subset_image_three (F : IsometricFilling M)
    (h_no_retract : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ : Circle2Pi, r (F.ι θ) = θ) :
    planarOuterAnnulus ⊆ (fun v : Fin 3 → ℂ => v 0) ''
      (range (oddHarmonicVectorMap 3 ∘ kuratowskiBanach F) ∩ shell0) := by
  rintro z ⟨hz3, hz1⟩
  obtain ⟨x, hx⟩ := fundamental_disk_covered F h_no_retract
    (mem_closedBall_zero_iff.mpr hz1)
  have h0 : oddHarmonicVectorMap 3 (kuratowskiBanach F x) 0 = z := by
    simpa [oddHarmonicVectorMap] using hx
  refine ⟨oddHarmonicVectorMap 3 (kuratowskiBanach F x), ⟨⟨x, rfl⟩, ?_⟩, h0⟩
  change 2 / (9 * Real.pi) < ‖oddHarmonicVectorMap 3 (kuratowskiBanach F x) 0‖
  rw [h0]
  exact hz3

/-- **Theorem 2' (Three-Band Annulus Decomposition):** for the `3`-mode image
`S₃ = range (oddHarmonicVectorMap 3 ∘ K_F)`, the three shells split `μH[2] S₃` exactly, and
under the no-retraction hypothesis the outer shell carries at least `320/(81π)`. -/
theorem three_band_annulus_decomposition (F : IsometricFilling M)
    (h_no_retract : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ θ : Circle2Pi, r (F.ι θ) = θ) :
    MeasureTheory.Measure.hausdorffMeasure 2
        (range (oddHarmonicVectorMap 3 ∘ kuratowskiBanach F)) =
      MeasureTheory.Measure.hausdorffMeasure 2
          (range (oddHarmonicVectorMap 3 ∘ kuratowskiBanach F) ∩ core2) +
        MeasureTheory.Measure.hausdorffMeasure 2
          (range (oddHarmonicVectorMap 3 ∘ kuratowskiBanach F) ∩ shell1) +
          MeasureTheory.Measure.hausdorffMeasure 2
            (range (oddHarmonicVectorMap 3 ∘ kuratowskiBanach F) ∩ shell0) ∧
    ENNReal.ofReal (320 / (81 * Real.pi)) ≤
      MeasureTheory.Measure.hausdorffMeasure 2
        (range (oddHarmonicVectorMap 3 ∘ kuratowskiBanach F) ∩ shell0) := by
  refine ⟨three_shell_decomposition _, ?_⟩
  calc ENNReal.ofReal (320 / (81 * Real.pi))
      = volume planarOuterAnnulus := volume_planarOuterAnnulus.symm
    _ ≤ MeasureTheory.Measure.hausdorffMeasure 2 planarOuterAnnulus :=
        volume_le_hausdorffMeasure_two_complex _
    _ ≤ MeasureTheory.Measure.hausdorffMeasure 2 ((fun v : Fin 3 → ℂ => v 0) ''
          (range (oddHarmonicVectorMap 3 ∘ kuratowskiBanach F) ∩ shell0)) :=
        measure_mono (planarOuterAnnulus_subset_image_three F h_no_retract)
    _ ≤ _ := hausdorffMeasure_image_eval_le _ _

end

end
