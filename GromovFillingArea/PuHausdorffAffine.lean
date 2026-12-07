/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PuHausdorffBound
public import GromovFillingArea.PuConformalEight

/-!
# Pu's `2π` to `8 ≤ μH[2]` directly in the affine `RP²` chart

`PuHausdorffBound` reaches `8 ≤ μH[2]` through a conformal parametrization of `M` by the unit
disk, with a Euclidean conformal factor `λ`. This module states the same chain in the language of
`PuCrofton`: a map `Φ : ℂ → M` on the **affine (gnomonic) chart** whose distances are locally
`ρ(z₀)` times the **round** distance. The gnomonic chart is not conformal, so the comparison is
with the great-circle distance of the hemisphere, not with `|z₁ - z₂|`.

* `roundDist z₁ z₂`: the great-circle distance between the hemisphere points with gnomonic
  coordinates `z₁, z₂` (computed through `toDisk` and `PuConformalEight.hemiOf`).
* `diskLam ρ w = ρ(toGnomonic w) · 2 / (1 + |w|²)`: the Euclidean factor of `ρ² g_round` in the
  stereographic disk chart. `gnomonicFactor_diskLam`: its affine factor is `ρ` again.

## Main results

* `coLipschitz_disk`: the local lower bound `(1 - ε) ρ(z₀) · roundDist ≤ dist` in the affine
  chart gives the local lower bound `(1 - ε) λ(w₀) |w₁ - w₂| ≤ dist` in the disk chart.
  `conformal_disk` is the two-sided version.
* `four_div_pi_mul_conformalArea_le_muH`: **`(4/π) · conformalArea ρ ≤ μH[2] univ`** for
  `Φ` continuous and injective with the local lower round bound. The proof transfers to the disk
  chart and applies `ConformalAreaFormula.area_lower_bound` (a cover by small balls plus the
  planar isodiametric inequality `IsodiametricPlane.volume_le_pi_div_four_mul_ediam_sq`).
* `eight_le_muH_of_lineLength`: with Pu's line-length hypothesis, `8 ≤ μH[2] univ`.
* `lineLength_ge_pi_of_antipodal`: if `Φ` extends continuously to the closed hemisphere (in
  disk coordinates) and the extension maps antipodal boundary points `≥ π` apart, every
  projective line has `ρ`-length `≥ π`.
* `eight_le_muH_of_isometricFilling`: **`8 ≤ μH[2] univ` for an `IsometricFilling M` with a
  round-conformal affine parametrization whose boundary trace is `F.ι`.**
-/

open MeasureTheory Set Real Filter Metric
open scoped ENNReal

@[expose] public section

noncomputable section

namespace PuHausdorffAffine

open PuCrofton StereographicPu PuConformalEight

/-! ### Round distance and the disk factor -/

/-- Great-circle distance between the hemisphere points with gnomonic coordinates `z₁`, `z₂`. -/
def roundDist (z₁ z₂ : ℂ) : ℝ := dist (hemiOf (toDisk z₁)) (hemiOf (toDisk z₂))

theorem roundDist_toGnomonic {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ < 1) (h₂ : ‖w₂‖ < 1) :
    roundDist (toGnomonic w₁) (toGnomonic w₂) = dist (hemiOf w₁) (hemiOf w₂) := by
  rw [roundDist, toDisk_toGnomonic h₁, toDisk_toGnomonic h₂]

/-- The Euclidean factor of `ρ² g_round` in the stereographic disk chart. -/
def diskLam (ρ : ℂ → ℝ) (w : ℂ) : ℝ := ρ (toGnomonic w) * roundLam w

theorem diskLam_pos {ρ : ℂ → ℝ} (hρ : ∀ z, 0 < ρ z) (w : ℂ) : 0 < diskLam ρ w :=
  mul_pos (hρ _) (roundLam_pos w)

theorem continuousOn_toGnomonic : ContinuousOn toGnomonic (ball (0 : ℂ) 1) := fun _ hw =>
  (hasFDerivAt_toGnomonic (mem_ball_zero_iff.1 hw)).continuousAt.continuousWithinAt

theorem continuousOn_diskLam {ρ : ℂ → ℝ} (hρc : Continuous ρ) :
    ContinuousOn (diskLam ρ) (ball (0 : ℂ) 1) :=
  (hρc.comp_continuousOn continuousOn_toGnomonic).mul continuous_roundLam.continuousOn

/-- The affine-chart factor of `diskLam ρ` is `ρ`. -/
theorem gnomonicFactor_diskLam (ρ : ℂ → ℝ) :
    gnomonicFactor (diskLam ρ) = fun z => ENNReal.ofReal (ρ z) := by
  funext z
  have hd := den_pos (toDisk z)
  rw [gnomonicFactor, diskLam, toGnomonic_toDisk, roundLam]
  congr 1
  unfold den at hd ⊢
  field_simp

/-- `conformalArea ρ = ∫_𝔻 (diskLam ρ)²`. -/
theorem conformalArea_eq {ρ : ℂ → ℝ} (hρ : ∀ z, 0 < ρ z) :
    conformalArea (fun z => ENNReal.ofReal (ρ z)) =
      ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (diskLam ρ w ^ 2) := by
  rw [← gnomonicFactor_diskLam]
  exact conformalArea_gnomonicFactor _ fun w _ => (diskLam_pos hρ w).le

/-! ### Local comparison of the two charts -/

/-- Around `w₀ ∈ 𝔻`: small balls stay in `𝔻`, are mapped by `toGnomonic` into a given ball
around `toGnomonic w₀`, and the round distance is `roundLam w₀ · |w₁ - w₂|` up to
`ε₂ |w₁ - w₂|`. -/
theorem exists_local_nhd {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) {δ₁ ε₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hε₂ : 0 < ε₂) :
    ∃ δ > 0, (∀ w ∈ ball w₀ δ, ‖w‖ < 1 ∧ toGnomonic w ∈ ball (toGnomonic w₀) δ₁) ∧
      ∀ w₁ ∈ ball w₀ δ, ∀ w₂ ∈ ball w₀ δ,
        |dist (hemiOf w₁) (hemiOf w₂) - roundLam w₀ * ‖w₁ - w₂‖| ≤ ε₂ * ‖w₁ - w₂‖ := by
  obtain ⟨δ₂, hδ₂, hcont⟩ :=
    Metric.continuousAt_iff.1 (hasFDerivAt_toGnomonic hw₀).continuousAt δ₁ hδ₁
  obtain ⟨δ₃, hδ₃, hconf⟩ := hemiOf_conformal w₀ hε₂
  have hδ₄ : 0 < 1 - ‖w₀‖ := by linarith
  refine ⟨min δ₂ (min δ₃ (1 - ‖w₀‖)), by positivity, ?_, ?_⟩
  · have hnorm : ∀ w ∈ ball w₀ (min δ₂ (min δ₃ (1 - ‖w₀‖))), ‖w‖ < 1 := by
      intro w hw
      have h1 : ‖w - w₀‖ < 1 - ‖w₀‖ := by
        rw [← dist_eq_norm]
        exact (mem_ball.1 hw).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := norm_le_insert' w w₀
      linarith
    intro w hw
    refine ⟨hnorm w hw, mem_ball.2 (hcont ?_)⟩
    exact (mem_ball.1 hw).trans_le (min_le_left _ _)
  · intro w₁ hw₁ w₂ hw₂
    have hsub : ball w₀ (min δ₂ (min δ₃ (1 - ‖w₀‖))) ⊆ ball w₀ δ₃ :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
    have hsub' : ball w₀ (min δ₂ (min δ₃ (1 - ‖w₀‖))) ⊆ ball (0 : ℂ) 1 := by
      refine ball_subset_ball' ?_
      rw [dist_zero_right]
      linarith [(min_le_right δ₂ (min δ₃ (1 - ‖w₀‖))).trans (min_le_right δ₃ _)]
    exact hconf w₁ w₂ (mem_ball_zero_iff.1 (hsub' hw₁)).le
      (mem_ball_zero_iff.1 (hsub' hw₂)).le (hsub hw₁) (hsub hw₂)

variable {M : Type*} [MetricSpace M]

/-- **Local lower bound, transferred to the disk chart.** If distances in `M` are locally at
least `(1 - ε) ρ(z₀)` times the round distance in the affine chart, then `Ψ = Φ ∘ toGnomonic` is
locally co-Lipschitz with factor `diskLam ρ` on the disk. -/
theorem coLipschitz_disk {Φ : ℂ → M} {ρ : ℂ → ℝ} (hρ : ∀ z, 0 < ρ z)
    (hco : ∀ z₀ : ℂ, ∀ ε > 0, ∃ δ > 0, ∀ z₁ ∈ ball z₀ δ, ∀ z₂ ∈ ball z₀ δ,
      (1 - ε) * ρ z₀ * roundDist z₁ z₂ ≤ dist (Φ z₁) (Φ z₂))
    {Ψ : ℂ → M} (hΨ : ∀ w ∈ ball (0 : ℂ) 1, Ψ w = Φ (toGnomonic w)) :
    ∀ w₀ ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball w₀ δ, ∀ w₂ ∈ ball w₀ δ,
      (1 - ε) * diskLam ρ w₀ * ‖w₁ - w₂‖ ≤ dist (Ψ w₁) (Ψ w₂) := by
  intro w₀ hw₀ ε hε
  have hw₀' := mem_ball_zero_iff.1 hw₀
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨1, one_pos, fun w₁ _ w₂ _ => ?_⟩
    have h0 : (1 - ε) * diskLam ρ w₀ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (diskLam_pos hρ w₀).le
    exact (mul_nonpos_of_nonpos_of_nonneg h0 (norm_nonneg _)).trans dist_nonneg
  set P := ρ (toGnomonic w₀) with hP_def
  set R := roundLam w₀ with hR_def
  have hP : 0 < P := hρ _
  have hR : 0 < R := roundLam_pos w₀
  obtain ⟨δ₁, hδ₁, h1⟩ := hco (toGnomonic w₀) (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hloc, hhemi⟩ := exists_local_nhd hw₀' hδ₁ (show 0 < ε / 2 * R by positivity)
  refine ⟨δ, hδ, fun w₁ hw₁ w₂ hw₂ => ?_⟩
  obtain ⟨n₁, g₁⟩ := hloc w₁ hw₁
  obtain ⟨n₂, g₂⟩ := hloc w₂ hw₂
  have hD := h1 _ g₁ _ g₂
  rw [roundDist_toGnomonic n₁ n₂] at hD
  have hd := (abs_le.1 (hhemi w₁ hw₁ w₂ hw₂)).1
  rw [hΨ w₁ (mem_ball_zero_iff.2 n₁), hΨ w₂ (mem_ball_zero_iff.2 n₂)]
  set n := ‖w₁ - w₂‖
  set d := dist (hemiOf w₁) (hemiOf w₂)
  have hn : 0 ≤ n := norm_nonneg _
  have hPRn : 0 ≤ P * R * n := by positivity
  have hd' : (1 - ε / 2) * R * n ≤ d := by linarith
  have hc : 0 ≤ (1 - ε / 2) * P := mul_nonneg (by linarith) hP.le
  calc (1 - ε) * diskLam ρ w₀ * n = (1 - ε) * (P * R * n) := by rw [diskLam]; ring
    _ ≤ (1 - ε / 2) * P * ((1 - ε / 2) * R * n) := by
        have : (1 - ε / 2) * P * ((1 - ε / 2) * R * n) =
            (1 - ε) * (P * R * n) + ε ^ 2 / 4 * (P * R * n) := by ring
        rw [this]
        nlinarith [mul_nonneg (sq_nonneg ε) hPRn]
    _ ≤ (1 - ε / 2) * P * d := mul_le_mul_of_nonneg_left hd' hc
    _ ≤ dist (Φ (toGnomonic w₁)) (Φ (toGnomonic w₂)) := hD

/-- **Two-sided version.** Local round conformality in the affine chart gives local Euclidean
conformality of `Ψ = Φ ∘ toGnomonic` with factor `diskLam ρ` on the disk. -/
theorem conformal_disk {Φ : ℂ → M} {ρ : ℂ → ℝ} (hρ : ∀ z, 0 < ρ z)
    (hconf : ∀ z₀ : ℂ, ∀ ε > 0, ∃ δ > 0, ∀ z₁ ∈ ball z₀ δ, ∀ z₂ ∈ ball z₀ δ,
      |dist (Φ z₁) (Φ z₂) - ρ z₀ * roundDist z₁ z₂| ≤ ε * roundDist z₁ z₂)
    {Ψ : ℂ → M} (hΨ : ∀ w ∈ ball (0 : ℂ) 1, Ψ w = Φ (toGnomonic w)) :
    ∀ w₀ ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball w₀ δ, ∀ w₂ ∈ ball w₀ δ,
      |dist (Ψ w₁) (Ψ w₂) - diskLam ρ w₀ * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖ := by
  intro w₀ hw₀ ε hε
  have hw₀' := mem_ball_zero_iff.1 hw₀
  set P := ρ (toGnomonic w₀) with hP_def
  set R := roundLam w₀ with hR_def
  have hP : 0 < P := hρ _
  have hR : 0 < R := roundLam_pos w₀
  set ε₁ := ε / (2 * (R + 1)) with hε₁_def
  set ε₂ := min 1 (ε / (2 * (P + 1))) with hε₂_def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := lt_min one_pos (by positivity)
  have hε₂1 : ε₂ ≤ 1 := min_le_left _ _
  have hε₁R : ε₁ * (R + 1) = ε / 2 := by rw [hε₁_def]; field_simp
  have hPε₂ : P * ε₂ ≤ ε / 2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / (2 * (P + 1)))) hP.le
    refine h.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  obtain ⟨δ₁, hδ₁, h1⟩ := hconf (toGnomonic w₀) ε₁ hε₁
  obtain ⟨δ, hδ, hloc, hhemi⟩ := exists_local_nhd hw₀' hδ₁ hε₂
  refine ⟨δ, hδ, fun w₁ hw₁ w₂ hw₂ => ?_⟩
  obtain ⟨n₁, g₁⟩ := hloc w₁ hw₁
  obtain ⟨n₂, g₂⟩ := hloc w₂ hw₂
  have hD := h1 _ g₁ _ g₂
  rw [roundDist_toGnomonic n₁ n₂] at hD
  have hd := abs_le.1 (hhemi w₁ hw₁ w₂ hw₂)
  rw [hΨ w₁ (mem_ball_zero_iff.2 n₁), hΨ w₂ (mem_ball_zero_iff.2 n₂)]
  have hDD := abs_le.1 hD
  set n := ‖w₁ - w₂‖
  set d := dist (hemiOf w₁) (hemiOf w₂)
  set D := dist (Φ (toGnomonic w₁)) (Φ (toGnomonic w₂))
  have hn : 0 ≤ n := norm_nonneg _
  have hdR : d ≤ (R + 1) * n := by nlinarith [hd.2]
  have a1 : ε₁ * d ≤ ε / 2 * n := by
    rw [← hε₁R, mul_assoc]
    exact mul_le_mul_of_nonneg_left hdR hε₁.le
  have a2 : P * (ε₂ * n) ≤ ε / 2 * n := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hPε₂ hn
  have b1 : P * (d - R * n) ≤ P * (ε₂ * n) :=
    mul_le_mul_of_nonneg_left (by linarith [hd.2]) hP.le
  have b2 : P * (-(ε₂ * n)) ≤ P * (d - R * n) :=
    mul_le_mul_of_nonneg_left (by linarith [hd.1]) hP.le
  rw [diskLam, abs_le]
  constructor <;> nlinarith

/-! ### The lower area bound in the affine chart -/

variable [MeasurableSpace M] [BorelSpace M]

/-- **`(4/π) · conformalArea ρ ≤ μH[2] univ`.** Let `Φ : ℂ → M` be continuous and injective on
the affine chart, `ρ` continuous and positive, with distances locally at least
`(1 - ε) ρ(z₀)` times the round distance. Then the Hausdorff measure of `M` dominates the
conformal area of `ρ² g_round`. -/
theorem four_div_pi_mul_conformalArea_le_muH {Φ : ℂ → M} {ρ : ℂ → ℝ}
    (hΦc : Continuous Φ) (hΦi : Function.Injective Φ) (hρc : Continuous ρ)
    (hρ : ∀ z, 0 < ρ z)
    (hco : ∀ z₀ : ℂ, ∀ ε > 0, ∃ δ > 0, ∀ z₁ ∈ ball z₀ δ, ∀ z₂ ∈ ball z₀ δ,
      (1 - ε) * ρ z₀ * roundDist z₁ z₂ ≤ dist (Φ z₁) (Φ z₂)) :
    ENNReal.ofReal (4 / π) * conformalArea (fun z => ENNReal.ofReal (ρ z)) ≤
      μH[2] (univ : Set M) := by
  have h := ConformalAreaFormula.area_lower_bound (Φ := Φ ∘ toGnomonic) isOpen_ball
    (hΦc.comp_continuousOn continuousOn_toGnomonic) (hΦi.comp_injOn injOn_toGnomonic)
    (continuousOn_diskLam hρc) (fun w _ => diskLam_pos hρ w)
    (coLipschitz_disk hρ hco fun _ _ => rfl)
  rw [conformalArea_eq hρ]
  exact h.trans (measure_mono (subset_univ _))

/-- **`8 ≤ μH[2]` from Pu's line-length hypothesis**, in the affine chart. -/
theorem eight_le_muH_of_lineLength {Φ : ℂ → M} {ρ : ℂ → ℝ}
    (hΦc : Continuous Φ) (hΦi : Function.Injective Φ) (hρc : Continuous ρ)
    (hρ : ∀ z, 0 < ρ z)
    (hco : ∀ z₀ : ℂ, ∀ ε > 0, ∃ δ > 0, ∀ z₁ ∈ ball z₀ δ, ∀ z₂ ∈ ball z₀ δ,
      (1 - ε) * ρ z₀ * roundDist z₁ z₂ ≤ dist (Φ z₁) (Φ z₂))
    (hlen : ∀ p φ, ENNReal.ofReal π ≤ lineLength (fun z => ENNReal.ofReal (ρ z)) p φ) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  (ConformalMetricHausdorff.eight_le_of_two_pi_le (conformal_hemisphere_area_ge_two_pi _
    (ENNReal.measurable_ofReal.comp hρc.measurable) hlen)).trans
    (four_div_pi_mul_conformalArea_le_muH hΦc hΦi hρc hρ hco)

/-! ### The antipodal boundary condition and `IsometricFilling` -/

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Antipodal boundary distance `≥ π` gives Pu's line-length hypothesis.** `Φbar` is the
parametrization in disk coordinates, continuous up to the boundary circle, agreeing with
`Φ ∘ toGnomonic` on the open disk. -/
theorem lineLength_ge_pi_of_antipodal {Φ : ℂ → M} {ρ : ℂ → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ z, 0 < ρ z)
    (hconf : ∀ z₀ : ℂ, ∀ ε > 0, ∃ δ > 0, ∀ z₁ ∈ ball z₀ δ, ∀ z₂ ∈ ball z₀ δ,
      |dist (Φ z₁) (Φ z₂) - ρ z₀ * roundDist z₁ z₂| ≤ ε * roundDist z₁ z₂)
    {Φbar : ℂ → M} (hbar_c : ContinuousOn Φbar (closedBall 0 1))
    (hbar : ∀ w ∈ ball (0 : ℂ) 1, Φbar w = Φ (toGnomonic w))
    (hanti : ∀ φ : ℝ,
      π ≤ dist (Φbar (Circle.exp (φ - π / 2))) (Φbar (Circle.exp (φ + π / 2))))
    (p φ : ℝ) :
    ENNReal.ofReal π ≤ lineLength (fun z => ENNReal.ofReal (ρ z)) p φ := by
  rw [← gnomonicFactor_diskLam]
  exact ConformalHausdorffBridge.lineLength_ge_of_antipodal hbar_c (continuousOn_diskLam hρc)
    (fun w _ => diskLam_pos hρ w) (conformal_disk hρ hconf hbar) hanti p φ

/-- **`8 ≤ μH[2]` for an `IsometricFilling` with a round-conformal affine parametrization.**
`Φ : ℂ → M` is continuous, injective and round-conformal with factor `ρ` on the affine chart;
in disk coordinates it extends continuously to the closed hemisphere (`Φbar`) with boundary
values `Φbar (e^{iθ}) = F.ι θ`. -/
theorem eight_le_muH_of_isometricFilling [CompactSpace M] (F : IsometricFilling M)
    {Φ : ℂ → M} {ρ : ℂ → ℝ} (hΦi : Function.Injective Φ) (hρc : Continuous ρ)
    (hρ : ∀ z, 0 < ρ z)
    (hconf : ∀ z₀ : ℂ, ∀ ε > 0, ∃ δ > 0, ∀ z₁ ∈ ball z₀ δ, ∀ z₂ ∈ ball z₀ δ,
      |dist (Φ z₁) (Φ z₂) - ρ z₀ * roundDist z₁ z₂| ≤ ε * roundDist z₁ z₂)
    {Φbar : ℂ → M} (hbar_c : ContinuousOn Φbar (closedBall 0 1))
    (hbar : ∀ w ∈ ball (0 : ℂ) 1, Φbar w = Φ (toGnomonic w))
    (hbdry : ∀ θ : ℝ, Φbar (Circle.exp θ) = F.ι (θ : Circle2Pi)) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  have hinj : InjOn Φbar (ball 0 1) := by
    intro v hv w hw h
    rw [hbar v hv, hbar w hw] at h
    exact injOn_toGnomonic hv hw (hΦi h)
  exact ConformalHemisphereFilling.eight_le_muH_of_conformal_hemisphere F Φbar (diskLam ρ)
    hbar_c hinj (continuousOn_diskLam hρc) (fun w _ => diskLam_pos hρ w)
    (conformal_disk hρ hconf hbar) hbdry

end PuHausdorffAffine
