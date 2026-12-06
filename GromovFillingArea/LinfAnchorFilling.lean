/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ThreePointEmbedding

/-!
# The `L^∞_n` anchor embedding of a filling

For `n` anchor points `a : Fin n → Circle2Pi` the map
`x ↦ (d(x, ι (a i)))ᵢ` into the sup-norm space `Fin n → ℝ` is `1`-Lipschitz, so the `2`-dimensional
Hausdorff measure of its image is at most that of `M`. This generalizes `threePointMap`
(`n = 3`) to every `n`, and reduces Gromov's bound to a *planar-surface-in-`ℓ^∞_n`* lower bound:
any `c ≤ μH[2] (range (anchorMap F a))` gives `c ≤ μH[2] univ`.

What is **not** proved here: such a lower bound `c` for `n ≥ 3`. Numerically (README, "`7.5` is out
of reach") the `ℓ^∞_n` filling ceilings are `6.81, 7.16, 7.35, 7.48` for `n = 5, …, 11` in `μH`
units, all below the target `8`, so this route cannot close the conjecture for `n ≤ 11`.
-/

open MeasureTheory Metric Set BoundedContinuousFunction AddCircle

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The `n`-anchor Kuratowski map `x ↦ (d(x, ι (a i)))ᵢ` into `Fin n → ℝ` (sup-norm). -/
def anchorMap {n : ℕ} (F : IsometricFilling M) (a : Fin n → Circle2Pi) (x : M) : Fin n → ℝ :=
  fun i => kuratowskiMap F x (a i)

/-- `anchorMap F a` is `1`-Lipschitz into the sup-norm space. -/
theorem anchorMap_lipschitzWith {n : ℕ} (F : IsometricFilling M) (a : Fin n → Circle2Pi) :
    LipschitzWith 1 (anchorMap F a) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  rw [Real.dist_eq]
  exact kuratowski_nonexpansive F x y (a i)

/-- Area contraction: `μH[2] (range (anchorMap F a)) ≤ μH[2] univ`. -/
theorem anchorMap_hausdorffMeasure_le {n : ℕ} (F : IsometricFilling M) (a : Fin n → Circle2Pi) :
    MeasureTheory.Measure.hausdorffMeasure 2 (range (anchorMap F a)) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) := by
  have h := (anchorMap_lipschitzWith F a).hausdorffMeasure_image_le (d := 2) (by norm_num)
    (univ : Set M)
  rwa [image_univ, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h

/-- **Reduction to `ℓ^∞_n`.** Any lower bound for the area of the image of the filling in
`ℓ^∞_n` is a lower bound for the area of the filling. -/
theorem le_hausdorffMeasure_of_anchorMap {n : ℕ} (F : IsometricFilling M)
    (a : Fin n → Circle2Pi) {c : ENNReal}
    (h : c ≤ MeasureTheory.Measure.hausdorffMeasure 2 (range (anchorMap F a))) :
    c ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  h.trans (anchorMap_hausdorffMeasure_le F a)

/-- On the boundary, `anchorMap F a (F.ι θ) i = d(θ, a i)`. -/
theorem anchorMap_boundary_apply {n : ℕ} (F : IsometricFilling M) (a : Fin n → Circle2Pi)
    (θ : Circle2Pi) (i : Fin n) : anchorMap F a (F.ι θ) i = dist θ (a i) := by
  simp [anchorMap, kuratowskiMap_boundary]

/-- Adding an anchor can only enlarge the image: a coordinate projection is `1`-Lipschitz,
so the image in fewer anchors has no more area. Here: dropping the last anchor. -/
theorem anchorMap_castSucc_hausdorffMeasure_le {n : ℕ} (F : IsometricFilling M)
    (a : Fin (n + 1) → Circle2Pi) :
    MeasureTheory.Measure.hausdorffMeasure 2 (range (anchorMap F (a ∘ Fin.castSucc))) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (range (anchorMap F a)) := by
  have hL : LipschitzWith 1 (fun v : Fin (n + 1) → ℝ => v ∘ Fin.castSucc) := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    exact dist_le_pi_dist v w (Fin.castSucc i)
  have h := hL.hausdorffMeasure_image_le (d := 2) (by norm_num) (range (anchorMap F a))
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, ← range_comp] at h
  exact h

/-- The three-point map is the `n = 3` anchor map. -/
theorem threePointMap_eq_anchorMap (F : IsometricFilling M) :
    threePointMap F = anchorMap F
      ![0, ((2 * Real.pi / 3 : ℝ) : Circle2Pi), ((4 * Real.pi / 3 : ℝ) : Circle2Pi)] := by
  funext x i
  fin_cases i <;> rfl

end

end
