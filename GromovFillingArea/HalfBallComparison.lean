/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.BoundaryBallProjBound

/-!
# Half-Ball Comparison via the Two-Anchor Pair Map

For a boundary anchor `θ₀` and an offset `φ`, the pair map
`pairMap F θ₀ φ x = ![dist x (ι θ₀), dist x (ι (θ₀ + φ))]` is `1`-Lipschitz into `ℓ∞²`,
so the Lebesgue area of the image of the half-ball `B(ι θ₀, π/2)` is at most its `μH[2]`.
We also prove the Haar-averaging step: a uniform lower bound `c` on the image area gives
`c ≤ ∫ μH[2](B(ι θ, π/2)) dθ`. The lower bound on the image area itself (the topological
covering step) is **not** proved here; it is the hypothesis `h_img`.
-/

open MeasureTheory Metric Set AddCircle

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Pair map `x ↦ ![dist x (ι θ₀), dist x (ι (θ₀ + φ))]`. -/
def pairMap (F : IsometricFilling M) (θ₀ : Circle2Pi) (φ : ℝ) (x : M) : Fin 2 → ℝ :=
  ![dist x (F.ι θ₀), dist x (F.ι (θ₀ + (φ : Circle2Pi)))]

/-- `pairMap` is `1`-Lipschitz for the sup metric. -/
theorem pairMap_lipschitzWith (F : IsometricFilling M) (θ₀ : Circle2Pi) (φ : ℝ) :
    LipschitzWith 1 (pairMap F θ₀ φ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · change dist (dist x (F.ι θ₀)) (dist y (F.ι θ₀)) ≤ dist x y
    rw [Real.dist_eq]
    exact abs_dist_sub_le x y _
  · change dist (dist x (F.ι (θ₀ + (φ : Circle2Pi))))
      (dist y (F.ι (θ₀ + (φ : Circle2Pi)))) ≤ dist x y
    rw [Real.dist_eq]
    exact abs_dist_sub_le x y _

/-- Image area of the half-ball under `pairMap` is at most its `μH[2]`. -/
theorem volume_pairMap_ball_le (F : IsometricFilling M) (θ₀ : Circle2Pi) (φ : ℝ) :
    volume (pairMap F θ₀ φ '' Metric.ball (F.ι θ₀) (Real.pi / 2)) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (Metric.ball (F.ι θ₀) (Real.pi / 2)) := by
  have hvol : (volume : Measure (Fin 2 → ℝ)) = MeasureTheory.Measure.hausdorffMeasure 2 := by
    rw [← hausdorffMeasure_pi_real]
    norm_num
  have himg := (pairMap_lipschitzWith F θ₀ φ).hausdorffMeasure_image_le (d := 2)
    (by norm_num) (Metric.ball (F.ι θ₀) (Real.pi / 2))
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at himg
  rw [hvol]
  exact himg

/-- Real-valued version: image area is at most `boundaryBallMeasureReal`. -/
theorem toReal_volume_pairMap_le_boundaryBall (F : IsometricFilling M)
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤)
    (θ₀ : Circle2Pi) (φ : ℝ) :
    (volume (pairMap F θ₀ φ '' Metric.ball (F.ι θ₀) (Real.pi / 2))).toReal ≤
      boundaryBallMeasureReal F θ₀ :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top h_fin (measure_mono (subset_univ _)))
    (volume_pairMap_ball_le F θ₀ φ)

/-- **Haar averaging step.** A uniform lower bound `c` on the image area of every half-ball
under `pairMap F · φ` gives `c ≤ ∫ μH[2](B(ι θ, π/2)) dθ`. -/
theorem le_haar_integral_boundaryBall_of_image (F : IsometricFilling M)
    (h_fin : MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) ≠ ⊤)
    (h_int : Integrable (boundaryBallMeasureReal F) haarAddCircle) (φ c : ℝ)
    (h_img : ∀ θ : Circle2Pi,
      c ≤ (volume (pairMap F θ φ '' Metric.ball (F.ι θ) (Real.pi / 2))).toReal) :
    c ≤ ∫ θ : Circle2Pi, boundaryBallMeasureReal F θ ∂haarAddCircle := by
  have h := integral_mono (integrable_const c) h_int
    (fun θ => (h_img θ).trans (toReal_volume_pairMap_le_boundaryBall F h_fin θ φ))
  rw [intervalIntegral.integral_const, probReal_univ, one_smul] at h
  exact h

end

end
