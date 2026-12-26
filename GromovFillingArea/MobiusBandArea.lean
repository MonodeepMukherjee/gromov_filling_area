/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.EmbeddedAreaFormula
public import GromovFillingArea.MobiusBandFilling
public import Mathlib.MeasureTheory.Function.Floor

/-!
# The area of the flat Möbius band

The area of `Band` is `π²` (`area_eq`). In Mathlib's unnormalized Hausdorff measure, which is
`4 / π` times the area, this reads `μH[2] (univ : Set Band) = 4 π` (`muH_univ`). So the band has
`π / 2` times the area `2π` of the round hemisphere, which has `μH[2] = 8`.

* Upper bound: the quotient map `proj` does not increase distances and maps `[0, π] × [0, π)`
  onto the band (`proj_image_closed`).
* Lower bound: `proj` is injective on the square `[0, π) × [0, π)` (`proj_injOn`), and an isometry
  on every set of width at most `1` in both coordinates (`dist_proj_eq`). Cut the square into such
  cells and add up (`muH_proj_image`).
-/

@[expose] public section

noncomputable section

namespace MobiusBand

open Set MeasureTheory RiemannArea BoxStokes
open scoped ENNReal

/-- The quotient map is an isometry on small sets: another lift is farther away. -/
theorem dist_proj_eq {v w : Pl} (hv : v ∈ strip) (hw : w ∈ strip) (h0 : |v 0 - w 0| ≤ 1)
    (h1 : |v 1 - w 1| ≤ 1) : dist (proj v) (proj w) = dist v w := by
  refine le_antisymm (dist_proj_le hv hw) (le_trans ?_ (infDist_le_dist hv _))
  have hne : (fibre (proj w)).Nonempty := ⟨w, hw, rfl⟩
  refine (Metric.le_infDist hne).2 ?_
  rintro z ⟨hz, hz'⟩
  obtain ⟨k, rfl⟩ := exists_glide hw hz hz'
  by_cases hk : k = 0
  · rw [hk, glide_zero]
  have h2 : dist v w ≤ 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := (sq_le_one_iff_abs_le_one _).2 h0
    have := (sq_le_one_iff_abs_le_one _).2 h1
    linarith
  have h3 := PiLp.dist_apply_le v (glide k w) 1
  have h4 : dist (v 1) (glide k w 1) = |(v 1 - w 1) - k * Real.pi| := by
    rw [Real.dist_eq]
    change |v 1 - (w 1 + k * Real.pi)| = _
    congr 1
    ring
  have h5 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have h6 : Real.pi ≤ |(k : ℝ) * Real.pi| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have h7 := abs_sub_abs_le_abs_sub ((k : ℝ) * Real.pi) (v 1 - w 1)
  rw [abs_sub_comm ((k : ℝ) * Real.pi)] at h7
  rw [h4] at h3
  linarith [Real.pi_gt_three]

/-- A fundamental domain of the glide reflection. -/
def square : Set Pl := {v | v 0 ∈ Ico 0 Real.pi ∧ v 1 ∈ Ico 0 Real.pi}

theorem square_subset : square ⊆ strip := fun _ hv => Ico_subset_Icc_self hv.1

theorem measurable_coord (i : Fin 2) : Measurable fun v : Pl => v i :=
  (by fun_prop : Continuous fun v : Pl => v i).measurable

theorem measurableSet_square : MeasurableSet square :=
  (measurable_coord 0 measurableSet_Ico).inter (measurable_coord 1 measurableSet_Ico)

theorem proj_injOn : InjOn proj square := by
  intro v hv w hw h
  obtain ⟨k, rfl⟩ := exists_glide (square_subset hw) (square_subset hv) h
  have h1 : w 1 + k * Real.pi ∈ Ico 0 Real.pi := hv.2
  have h2 : (k : ℝ) < 1 := by nlinarith [h1.2, hw.2.1, Real.pi_pos]
  have h3 : (-1 : ℝ) < k := by nlinarith [h1.1, hw.2.2, Real.pi_pos]
  have h4 : k < 1 := by exact_mod_cast h2
  have h5 : -1 < k := by exact_mod_cast h3
  rw [show k = 0 by omega, glide_zero]

/-- The square together with the line `s = π` covers the band. -/
theorem proj_image_closed :
    proj '' {v | v 0 ∈ Icc 0 Real.pi ∧ v 1 ∈ Ico 0 Real.pi} = univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨v, hv, -, rfl⟩ := exists_rep y
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.pi_pos (v 1) 0
  rw [zero_add, zsmul_eq_mul] at hk
  exact ⟨glide k v, ⟨glide_mem hv, hk⟩, proj_glide k hv⟩

/-! ### The measure -/

/-- The quotient map preserves `μH[2]` on small sets. -/
theorem muH_proj_image_small {s : Set Pl} (hs : s ⊆ strip)
    (h : ∀ v ∈ s, ∀ w ∈ s, |v 0 - w 0| ≤ 1 ∧ |v 1 - w 1| ≤ 1) :
    μH[2] (proj '' s) = μH[2] s := by
  have hiso : Isometry fun v : s => proj v := Isometry.of_dist_eq fun v w =>
    dist_proj_eq (hs v.2) (hs w.2) (h v v.2 w w.2).1 (h v v.2 w w.2).2
  have h1 := hiso.hausdorffMeasure_image (d := 2) (Or.inl zero_le_two) univ
  have h2 := (isometry_subtype_coe (s := s)).hausdorffMeasure_image (d := 2)
    (Or.inl zero_le_two) univ
  rw [image_univ] at h1 h2
  rw [Subtype.range_coe] at h2
  rw [h2, ← h1, image_eq_range]

/-- The part of a set in one cell of the unit grid. -/
def cell (s : Set Pl) (n : ℤ × ℤ) : Set Pl := s ∩ {v | ⌊v 0⌋ = n.1 ∧ ⌊v 1⌋ = n.2}

theorem iUnion_cell (s : Set Pl) : ⋃ n, cell s n = s := by
  refine Subset.antisymm (iUnion_subset fun n => inter_subset_left) fun v hv => ?_
  exact mem_iUnion.2 ⟨(⌊v 0⌋, ⌊v 1⌋), hv, rfl, rfl⟩

theorem disjoint_cell (s : Set Pl) : Pairwise (Function.onFun Disjoint (cell s)) := by
  refine fun m n hmn => disjoint_left.2 fun v hm hn => hmn ?_
  exact Prod.ext (hm.2.1.symm.trans hn.2.1) (hm.2.2.symm.trans hn.2.2)

theorem measurableSet_cell {s : Set Pl} (hs : MeasurableSet s) (n : ℤ × ℤ) :
    MeasurableSet (cell s n) :=
  hs.inter ((Int.measurable_floor.comp (measurable_coord 0) (measurableSet_singleton n.1)).inter
    (Int.measurable_floor.comp (measurable_coord 1) (measurableSet_singleton n.2)))

theorem abs_sub_le_of_floor {a b : ℝ} (h : ⌊a⌋ = ⌊b⌋) : |a - b| ≤ 1 :=
  (Int.abs_sub_lt_one_of_floor_eq_floor h).le

/-- **The quotient map preserves area** on measurable subsets of the square. -/
theorem muH_proj_image {s : Set Pl} (hs : MeasurableSet s) (hsq : s ⊆ square) :
    μH[2] (proj '' s) = μH[2] s := by
  have hc : ∀ n, cell s n ⊆ s := fun n => inter_subset_left
  have hd : Pairwise (Function.onFun Disjoint fun n => proj '' cell s n) := by
    refine fun m n hmn => disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
    rw [proj_injOn (hsq (hc n hw)) (hsq (hc m hv)) h] at hw
    exact disjoint_left.1 (disjoint_cell s hmn) hv hw
  have hm : ∀ n, MeasurableSet (proj '' cell s n) := fun n =>
    (measurableSet_cell hs n).image_of_continuousOn_injOn continuous_proj.continuousOn
      (proj_injOn.mono ((hc n).trans hsq))
  conv_lhs => rw [← iUnion_cell s, image_iUnion]
  conv_rhs => rw [← iUnion_cell s]
  rw [measure_iUnion hd hm, measure_iUnion (disjoint_cell s) (measurableSet_cell hs)]
  refine tsum_congr fun n => muH_proj_image_small (((hc n).trans hsq).trans square_subset) ?_
  exact fun v hv w hw => ⟨abs_sub_le_of_floor (hv.2.1.trans hw.2.1.symm),
    abs_sub_le_of_floor (hv.2.2.trans hw.2.2.symm)⟩

theorem volume_box (I J : Set ℝ) :
    volume {v : Pl | v 0 ∈ I ∧ v 1 ∈ J} = volume I * volume J := by
  have h : {v : Pl | v 0 ∈ I ∧ v 1 ∈ J} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (univ.pi ![I, J]) := by
    ext v
    simp [Fin.forall_fin_two]
  rw [h, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 2)).measure_preimage_equiv, volume_pi_pi]
  simp [Fin.prod_univ_two]

theorem four_div_pi_mul : ENNReal.ofReal (4 / Real.pi) * (ENNReal.ofReal Real.pi *
    ENNReal.ofReal Real.pi) = ENNReal.ofReal (4 * Real.pi) := by
  rw [← ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **The Hausdorff measure of the flat Möbius band is `4π`.** -/
theorem muH_univ : μH[2] (univ : Set Band) = ENNReal.ofReal (4 * Real.pi) := by
  refine le_antisymm ?_ ?_
  · have hL : LipschitzOnWith 1 proj {v | v 0 ∈ Icc 0 Real.pi ∧ v 1 ∈ Ico 0 Real.pi} :=
      LipschitzOnWith.of_dist_le_mul fun v hv w hw => by
        rw [NNReal.coe_one, one_mul]
        exact dist_proj_le hv.1 hw.1
    have h := hL.hausdorffMeasure_image_le (d := 2) zero_le_two
    rw [proj_image_closed, FourierJordan.hausdorffMeasure_two_E2, volume_box, Real.volume_Icc,
      Real.volume_Ico, sub_zero, four_div_pi_mul] at h
    simpa using h
  · have h := muH_proj_image measurableSet_square Subset.rfl
    rw [FourierJordan.hausdorffMeasure_two_E2, square, volume_box, Real.volume_Ico, sub_zero,
      four_div_pi_mul] at h
    rw [← h]
    exact measure_mono (subset_univ _)

/-- **The area of the flat Möbius band is `π²`.** The Riemannian area is `π / 4` times Mathlib's
unnormalized `μH[2]`. -/
theorem area_eq : ENNReal.ofReal (Real.pi / 4) * μH[2] (univ : Set Band) =
    ENNReal.ofReal (Real.pi ^ 2) := by
  rw [muH_univ, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The band has more area than the round hemisphere, so it satisfies Gromov's bound strictly. -/
theorem eight_lt_muH : (8 : ℝ≥0∞) < μH[2] (univ : Set Band) := by
  rw [muH_univ, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith [Real.pi_gt_three])

end MobiusBand

end

end
