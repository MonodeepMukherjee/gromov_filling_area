/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ConformalHausdorffBridge

/-!
# From Pu's `2π` to `8 ≤ μH[2]` through any conformal chart

`PuCrofton.conformal_hemisphere_area_ge_two_pi` bounds the *real-valued* conformal area
`conformalArea ρ = ∫ ρ² dA_round` of a metric `ρ² g_round` on the hemisphere from below by `2π`.
This module turns such an area bound into Gromov's bound `8 ≤ μH[2] (univ : Set M)` for a metric
space `M`, for *any* chart `Φ : U → M` (`U ⊆ ℂ` open) whose distance is locally bounded below by
a conformal factor `λ`, as soon as `∫_U λ²` dominates `conformalArea ρ`. The stereographic chart
of `ConformalHausdorffBridge` is one instance (`eight_le_muH_of_conformal_antipodal'`).

## Lower-distance area bounds

* `four_div_pi_mul_sq_mul_volume_le_muH_image`: the **global** form, with no loss. If
  `c |a - b| ≤ dist (Φ a) (Φ b)` on `S ⊆ ℂ`, then `(4/π) c² λ(S) ≤ μH[2] (Φ '' S)`. The inverse of
  `Φ` on `Φ '' S` is `c⁻¹`-Lipschitz, so `μH[2] S ≤ c⁻² μH[2] (Φ '' S)`, and
  `IsodiametricPlane.planarIsodiametricInequality` gives `(4/π) λ(S) ≤ μH[2] S`. No continuity
  or injectivity hypothesis is needed (injectivity follows from `c > 0`).
* `four_div_pi_mul_lintegral_le_muH_of_conformal`: the **local** form. If `Φ` is continuous,
  injective and locally conformally bi-Lipschitz on `U` with factor `λ`
  (`|dist (Φ w₁) (Φ w₂) - λ(z) |w₁ - w₂|| ≤ ε |w₁ - w₂|` near `z`), then
  `(4/π) ∫_U λ² ≤ μH[2] (Φ '' U)`. Only the lower-distance half is used; it is fed to
  `ConformalAreaFormula.area_lower_bound`, which rests on the same planar isodiametric
  inequality applied on small pieces.

## Pu's inequality on the Hausdorff side

* `four_div_pi_mul_conformalArea_le_muH`: `(4/π) · conformalArea ρ ≤ μH[2] univ` whenever
  `conformalArea ρ ≤ ∫_U λ²`.
* `eight_le_muH_of_lineLength_of_conformal`: **every projective line of `ρ` of length `≥ π`
  (Pu's hypothesis) and `conformalArea ρ ≤ ∫_U λ²` give `8 ≤ μH[2] (univ : Set M)`.**
* `eight_le_muH_of_lineLength_of_coLipschitz`: the same with the single global lower-distance
  constant `c` on a set `S`, in place of a local conformal factor.
* `eight_le_muH_of_conformal_antipodal'`: non-vacuity. The stereographic chart with
  `ρ = gnomonicFactor λ` satisfies the area hypothesis with equality, recovering
  `ConformalHausdorffBridge.eight_le_muH_of_conformal_antipodal` through this bridge.
-/

open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace ConformalMetricHausdorff

open PuCrofton

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-! ### The global lower-distance bound -/

omit [MeasurableSpace M] [BorelSpace M] in
/-- A positive lower-distance constant makes `Φ` injective on `S`. -/
theorem injOn_of_lowerDist {S : Set ℂ} {Φ : ℂ → M} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ a ∈ S, ∀ b ∈ S, c * ‖a - b‖ ≤ dist (Φ a) (Φ b)) : InjOn Φ S := by
  intro a ha b hb hab
  have h := hlow a ha b hb
  rw [hab, dist_self] at h
  have h0 : ‖a - b‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The inverse of a `c`-co-Lipschitz map is `c⁻¹`-Lipschitz on the image. -/
theorem lipschitzOnWith_invFunOn {S : Set ℂ} {Φ : ℂ → M} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ a ∈ S, ∀ b ∈ S, c * ‖a - b‖ ≤ dist (Φ a) (Φ b)) :
    LipschitzOnWith (Real.toNNReal c⁻¹) (Function.invFunOn Φ S) (Φ '' S) := by
  have hinv := (injOn_of_lowerDist hc hlow).leftInvOn_invFunOn
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [hinv ha, hinv hb, Real.coe_toNNReal _ (inv_nonneg.2 hc.le), dist_eq_norm,
    inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact hlow a ha b hb

/-- `μH[2] S ≤ c⁻² μH[2] (Φ '' S)` for a `c`-co-Lipschitz `Φ` on `S`. -/
theorem muH_le_of_lowerDist {S : Set ℂ} {Φ : ℂ → M} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ a ∈ S, ∀ b ∈ S, c * ‖a - b‖ ≤ dist (Φ a) (Φ b)) :
    μH[2] S ≤ ENNReal.ofReal c⁻¹ ^ 2 * μH[2] (Φ '' S) := by
  have h := (lipschitzOnWith_invFunOn hc hlow).hausdorffMeasure_image_le (d := 2) zero_le_two
  rwa [(injOn_of_lowerDist hc hlow).leftInvOn_invFunOn.image_image, ENNReal.rpow_two] at h

/-- **Global lower-distance area bound.** If `c |a - b| ≤ dist (Φ a) (Φ b)` on `S`, then
`(4/π) c² λ(S) ≤ μH[2] (Φ '' S)`. -/
theorem four_div_pi_mul_sq_mul_volume_le_muH_image {S : Set ℂ} {Φ : ℂ → M} {c : ℝ}
    (hc : 0 < c) (hlow : ∀ a ∈ S, ∀ b ∈ S, c * ‖a - b‖ ≤ dist (Φ a) (Φ b)) :
    ENNReal.ofReal (4 / π * c ^ 2) * volume S ≤ μH[2] (Φ '' S) := by
  have hiso := IsodiametricPlane.planarIsodiametricInequality S
  have hS := muH_le_of_lowerDist hc hlow
  have hone : ENNReal.ofReal (c ^ 2) * ENNReal.ofReal c⁻¹ ^ 2 = 1 := by
    rw [← ENNReal.ofReal_pow (inv_nonneg.2 hc.le), ← ENNReal.ofReal_mul (by positivity),
      inv_pow, mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  calc ENNReal.ofReal (4 / π * c ^ 2) * volume S
      = ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal (4 / π) * volume S) := by
        rw [ENNReal.ofReal_mul (by positivity [pi_pos]), mul_comm (ENNReal.ofReal (4 / π)),
          mul_assoc]
    _ ≤ ENNReal.ofReal (c ^ 2) * μH[2] S := by gcongr
    _ ≤ ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal c⁻¹ ^ 2 * μH[2] (Φ '' S)) := by gcongr
    _ = μH[2] (Φ '' S) := by rw [← mul_assoc, hone, one_mul]

/-! ### The local conformal bound -/

/-- **Local conformal area bound.** A continuous injective chart that is locally conformally
bi-Lipschitz with continuous factor `λ > 0` on the open set `U` has
`(4/π) ∫_U λ² ≤ μH[2] (Φ '' U)`. -/
theorem four_div_pi_mul_lintegral_le_muH_of_conformal {U : Set ℂ} (hU : IsOpen U)
    {Φ : ℂ → M} {lam : ℂ → ℝ} (hΦc : ContinuousOn Φ U) (hΦi : InjOn Φ U)
    (hlc : ContinuousOn lam U) (hlp : ∀ z ∈ U, 0 < lam z)
    (hconf : ∀ z ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖) :
    ENNReal.ofReal (4 / π) * ∫⁻ z in U, ENNReal.ofReal (lam z ^ 2) ≤ μH[2] (Φ '' U) :=
  ConformalAreaFormula.area_lower_bound hU hΦc hΦi hlc hlp
    (ConformalHemisphereFilling.coLipschitz_of_conformal hlp hconf)

/-! ### Pu's inequality on the Hausdorff side -/

/-- **Conformal area below Hausdorff area.** If `conformalArea ρ ≤ ∫_U λ²` for a locally
conformal chart with factor `λ`, then `(4/π) · conformalArea ρ ≤ μH[2] univ`. -/
theorem four_div_pi_mul_conformalArea_le_muH {U : Set ℂ} (hU : IsOpen U)
    {Φ : ℂ → M} {lam : ℂ → ℝ} (hΦc : ContinuousOn Φ U) (hΦi : InjOn Φ U)
    (hlc : ContinuousOn lam U) (hlp : ∀ z ∈ U, 0 < lam z)
    (hconf : ∀ z ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖)
    {ρ : ℂ → ℝ≥0∞} (harea : conformalArea ρ ≤ ∫⁻ z in U, ENNReal.ofReal (lam z ^ 2)) :
    ENNReal.ofReal (4 / π) * conformalArea ρ ≤ μH[2] (univ : Set M) :=
  calc ENNReal.ofReal (4 / π) * conformalArea ρ
      ≤ ENNReal.ofReal (4 / π) * ∫⁻ z in U, ENNReal.ofReal (lam z ^ 2) := by gcongr
    _ ≤ μH[2] (Φ '' U) :=
        four_div_pi_mul_lintegral_le_muH_of_conformal hU hΦc hΦi hlc hlp hconf
    _ ≤ μH[2] (univ : Set M) := measure_mono (subset_univ _)

/-- `ofReal (4/π) · ofReal (2π) = 8`, read as `8 ≤ (4/π) · A` from `2π ≤ A`. -/
theorem eight_le_of_two_pi_le {A : ℝ≥0∞} (hA : ENNReal.ofReal (2 * π) ≤ A) :
    (8 : ℝ≥0∞) ≤ ENNReal.ofReal (4 / π) * A := by
  rw [eight_eq_four_div_pi_mul_two_pi]
  gcongr

/-- **Pu's inequality gives `8 ≤ μH[2]`.** Let `ρ² g_round` be a conformal metric on the
hemisphere (affine chart) all of whose great semicircles have `ρ`-length `≥ π`, and let
`Φ : U → M` be a continuous injective chart, locally conformal with factor `λ`, such that
`conformalArea ρ ≤ ∫_U λ²`. Then `8 ≤ μH[2] (univ : Set M)`. -/
theorem eight_le_muH_of_lineLength_of_conformal {U : Set ℂ} (hU : IsOpen U)
    {Φ : ℂ → M} {lam : ℂ → ℝ} (hΦc : ContinuousOn Φ U) (hΦi : InjOn Φ U)
    (hlc : ContinuousOn lam U) (hlp : ∀ z ∈ U, 0 < lam z)
    (hconf : ∀ z ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖)
    {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) (hlen : ∀ p φ, ENNReal.ofReal π ≤ lineLength ρ p φ)
    (harea : conformalArea ρ ≤ ∫⁻ z in U, ENNReal.ofReal (lam z ^ 2)) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  (eight_le_of_two_pi_le (conformal_hemisphere_area_ge_two_pi ρ hρ hlen)).trans
    (four_div_pi_mul_conformalArea_le_muH hU hΦc hΦi hlc hlp hconf harea)

/-- **Pu's inequality gives `8 ≤ μH[2]`, global lower-distance form.** If `Φ` is
`c`-co-Lipschitz on `S ⊆ ℂ` and `conformalArea ρ ≤ c² λ(S)` for a metric `ρ² g_round` whose
great semicircles all have `ρ`-length `≥ π`, then `8 ≤ μH[2] univ`. -/
theorem eight_le_muH_of_lineLength_of_coLipschitz
    {S : Set ℂ} {Φ : ℂ → M} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ a ∈ S, ∀ b ∈ S, c * ‖a - b‖ ≤ dist (Φ a) (Φ b))
    {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) (hlen : ∀ p φ, ENNReal.ofReal π ≤ lineLength ρ p φ)
    (harea : conformalArea ρ ≤ ENNReal.ofReal (c ^ 2) * volume S) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  calc (8 : ℝ≥0∞) ≤ ENNReal.ofReal (4 / π) * conformalArea ρ :=
        eight_le_of_two_pi_le (conformal_hemisphere_area_ge_two_pi ρ hρ hlen)
    _ ≤ ENNReal.ofReal (4 / π) * (ENNReal.ofReal (c ^ 2) * volume S) := by gcongr
    _ = ENNReal.ofReal (4 / π * c ^ 2) * volume S := by
        rw [ENNReal.ofReal_mul (by positivity [pi_pos]), mul_assoc]
    _ ≤ μH[2] (Φ '' S) := four_div_pi_mul_sq_mul_volume_le_muH_image hc hlow
    _ ≤ μH[2] (univ : Set M) := measure_mono (subset_univ _)

/-! ### Non-vacuity: the stereographic chart -/

/-- **The stereographic instance.** A chart of the closed disk, conformal on the open disk with
factor `λ` and with antipodal boundary points `≥ π` apart, satisfies the hypotheses of
`eight_le_muH_of_lineLength_of_conformal` with `U = 𝔻` and `ρ = gnomonicFactor λ` (with equality
in the area hypothesis). This re-derives
`ConformalHausdorffBridge.eight_le_muH_of_conformal_antipodal` through the bridge. -/
theorem eight_le_muH_of_conformal_antipodal' (Φ : ℂ → M) (lam : ℂ → ℝ)
    (hΦc : ContinuousOn Φ (closedBall 0 1)) (hΦi : InjOn Φ (ball 0 1))
    (hlc : ContinuousOn lam (ball 0 1)) (hlp : ∀ w ∈ ball (0 : ℂ) 1, 0 < lam w)
    (hconf : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖)
    (hanti : ∀ φ : ℝ, π ≤ dist (Φ (Circle.exp (φ - π / 2))) (Φ (Circle.exp (φ + π / 2)))) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  eight_le_muH_of_lineLength_of_conformal isOpen_ball (hΦc.mono ball_subset_closedBall) hΦi
    hlc hlp hconf (ConformalHemisphereFilling.measurable_gnomonicFactor hlc)
    (ConformalHausdorffBridge.lineLength_ge_of_antipodal hΦc hlc hlp hconf hanti)
    (StereographicPu.conformalArea_gnomonicFactor lam fun w hw => (hlp w hw).le).le

end ConformalMetricHausdorff
