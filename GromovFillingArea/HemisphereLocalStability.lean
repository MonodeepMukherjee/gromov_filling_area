/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PuHausdorffBound

/-!
# Local stability of the round hemisphere: a quasiconformal Pu inequality

`PuCrofton` proves, for a conformal metric `ρ² g_round` on the hemisphere whose great semicircles
have length `≥ π`,

* `conformal_hemisphere_stability`: `2π + ∫ (ρ - 1)² dA_round ≤ ∫ ρ² dA_round`;
* `quasiconformal_hemisphere_area`: area `≥ 2π / K` when the dilatation is `≤ K`.

This module turns both into statements about the Hausdorff measure `μH[2] (univ : Set M)` of a
metric space `M` that is *parametrized* by the closed unit disk `Φ : 𝔻̄ → M` (the inverse of a
diffeomorphism `M → Hemisphere`, read in the stereographic disk chart).

## Modelling

The first-order data of `Φ` are two functions `smax ≥ smin > 0` on the open disk, the principal
stretches (singular values of `dΦ` against the Euclidean disk metric), recorded as one-sided
metric inequalities, with no differentiability or manifold structure:

* `upper`: `dist (Φ z) (Φ w) ≤ (smax z + ε) |z - w|` for `w` near `z`;
* `lower`: `(1 - ε) smin z |w₁ - w₂| ≤ dist (Φ w₁) (Φ w₂)` for `w₁, w₂` near `z`.

The Beltrami coefficient `μ = ∂̄Φ / ∂Φ` of such a map has `|μ| = (smax - smin) / (smax + smin)`
(`beltramiNorm`), and `|μ| ≤ k < 1` is the same as dilatation `smax ≤ K smin` with
`K = (1 + k) / (1 - k)` (`le_dilatation_mul_iff`). Dilatation is conformally invariant, so it is
the same in the disk chart and against the round hemisphere. The boundary condition is that
antipodal boundary points are `≥ π` apart, i.e. the boundary map is the identity on `Circle2Pi`
up to the `ι θ ↦ ι (θ + π)` distance `π` (it is all that the argument uses).

## Main results

* `QuasiconformalDiskParam`, `beltramiNorm`, `dilatation`, `le_dilatation_mul_iff`.
* `QuasiconformalDiskParam.two_pi_add_deviation_le`: `2π + D ≤ ∫_𝔻 smax²`, where
  `D = ∫ (ρmax - 1)² dA_round` is the squared `L²` deviation of the maximal stretch from the
  round hemisphere (`ρmax = gnomonicFactor smax`).
* `QuasiconformalDiskParam.quantitative_lower_bound`: with dilatation `≤ K`,
  `(4/π) (2π + D) ≤ K² μH[2] univ`.
* `QuasiconformalDiskParam.eight_le_muH_of_dilatation`: `8 ≤ K² μH[2] univ`, proved from
  `quasiconformal_hemisphere_area` and `IsodiametricPlane.planarIsodiametricInequality` (through
  `ConformalAreaFormula.area_lower_bound`).
* `QuasiconformalDiskParam.eight_add_deviation_le_muH`: at `K = 1`,
  `8 + (4/π) D ≤ μH[2] univ`, hence `8 ≤ μH[2] univ`.
* `QuasiconformalDiskParam.smax_eq_round_of_muH_le_eight`: at `K = 1`, `μH[2] univ ≤ 8` forces
  the metric to be exactly round: `smax w = 2 / (1 + |w|²)` for every `w` in the open disk.
-/

open MeasureTheory Set Real Filter Metric
open scoped ENNReal

@[expose] public section

noncomputable section

namespace HemisphereLocalStability

open PuCrofton StereographicPu

/-! ### Beltrami coefficient and dilatation -/

/-- Modulus of the Beltrami coefficient of a linear map with singular values `smax ≥ smin`. -/
def beltramiNorm (smax smin : ℝ) : ℝ := (smax - smin) / (smax + smin)

/-- Dilatation `K = (1 + k) / (1 - k)` attached to a Beltrami modulus `k`. -/
def dilatation (k : ℝ) : ℝ := (1 + k) / (1 - k)

theorem beltramiNorm_nonneg {smax smin : ℝ} (hmin : 0 < smin) (h : smin ≤ smax) :
    0 ≤ beltramiNorm smax smin :=
  div_nonneg (by linarith) (by linarith)

theorem beltramiNorm_lt_one {smax smin : ℝ} (hmin : 0 < smin) (h : smin ≤ smax) :
    beltramiNorm smax smin < 1 := by
  rw [beltramiNorm, div_lt_one (by linarith)]
  linarith

theorem dilatation_zero : dilatation 0 = 1 := by simp [dilatation]

theorem one_le_dilatation {k : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) : 1 ≤ dilatation k := by
  rw [dilatation, le_div_iff₀ (by linarith)]
  linarith

/-- **Beltrami bound ⇔ dilatation bound.** For `0 < smin` and `k < 1`,
`smax ≤ K smin` with `K = (1 + k)/(1 - k)` exactly when `|μ| = (smax - smin)/(smax + smin) ≤ k`. -/
theorem le_dilatation_mul_iff {smax smin k : ℝ} (hmin : 0 < smin) (hmax : 0 < smax)
    (hk : k < 1) : smax ≤ dilatation k * smin ↔ beltramiNorm smax smin ≤ k := by
  rw [beltramiNorm, dilatation, div_le_iff₀ (by linarith), div_mul_eq_mul_div,
    le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- **Round deviation.** The squared `L²(dA_round)` distance from `ρ` to the round factor `1`. -/
def roundDeviation (ρ : ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (((ρ z).toReal - 1) ^ 2) * ENNReal.ofReal (roundDensity z)

/-! ### Quasiconformal disk parametrizations -/

/-- A parametrization `Φ` of `M` by the closed unit disk with principal stretches
`smin ≤ smax` (see the module docstring). -/
structure QuasiconformalDiskParam (M : Type*) [MetricSpace M] where
  /-- The parametrization. -/
  Φ : ℂ → M
  /-- Maximal stretch. -/
  smax : ℂ → ℝ
  /-- Minimal stretch. -/
  smin : ℂ → ℝ
  continuousOn_Φ : ContinuousOn Φ (closedBall 0 1)
  injOn_Φ : InjOn Φ (ball 0 1)
  continuousOn_smax : ContinuousOn smax (ball 0 1)
  continuousOn_smin : ContinuousOn smin (ball 0 1)
  smin_pos : ∀ w ∈ ball (0 : ℂ) 1, 0 < smin w
  smin_le : ∀ w ∈ ball (0 : ℂ) 1, smin w ≤ smax w
  upper : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w ∈ ball z δ,
    dist (Φ z) (Φ w) ≤ (smax z + ε) * ‖z - w‖
  lower : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
    (1 - ε) * smin z * ‖w₁ - w₂‖ ≤ dist (Φ w₁) (Φ w₂)

namespace QuasiconformalDiskParam

variable {M : Type*} [MetricSpace M] (P : QuasiconformalDiskParam M)

/-- Antipodal boundary condition: opposite points of the unit circle are `≥ π` apart. -/
def Antipodal : Prop :=
  ∀ φ : ℝ, π ≤ dist (P.Φ (Circle.exp (φ - π / 2))) (P.Φ (Circle.exp (φ + π / 2)))

/-- Dilatation `≤ K`: `smax ≤ K smin` on the open disk. -/
def DilatationLE (K : ℝ) : Prop := ∀ w ∈ ball (0 : ℂ) 1, P.smax w ≤ K * P.smin w

/-- The maximal-stretch factor in the affine (gnomonic) chart. -/
def ρmax : ℂ → ℝ≥0∞ := gnomonicFactor P.smax

/-- The minimal-stretch factor in the affine (gnomonic) chart. -/
def ρmin : ℂ → ℝ≥0∞ := gnomonicFactor P.smin

/-- The squared `L²` deviation of the maximal stretch from the round hemisphere. -/
def deviation : ℝ≥0∞ := roundDeviation P.ρmax

theorem smax_pos {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 0 < P.smax w :=
  (P.smin_pos w hw).trans_le (P.smin_le w hw)

/-- A Beltrami modulus bound `|μ| ≤ k < 1` gives dilatation `≤ (1 + k)/(1 - k)`. -/
theorem dilatationLE_of_beltrami {k : ℝ} (hk : k < 1)
    (h : ∀ w ∈ ball (0 : ℂ) 1, beltramiNorm (P.smax w) (P.smin w) ≤ k) :
    P.DilatationLE (dilatation k) := fun w hw =>
  (le_dilatation_mul_iff (P.smin_pos w hw) (P.smax_pos hw) hk).2 (h w hw)

theorem measurable_ρmax : Measurable P.ρmax :=
  ConformalHemisphereFilling.measurable_gnomonicFactor P.continuousOn_smax

theorem measurable_ρmin : Measurable P.ρmin :=
  ConformalHemisphereFilling.measurable_gnomonicFactor P.continuousOn_smin

/-- **Boundary condition ⇒ Pu's line-length hypothesis** for the maximal stretch. -/
theorem lineLength_ge_pi (hanti : P.Antipodal) (p φ : ℝ) :
    ENNReal.ofReal π ≤ lineLength P.ρmax p φ :=
  ConformalHausdorffBridge.lineLength_ge_of_antipodal_of_upper P.continuousOn_Φ
    P.continuousOn_smax (fun _ hw => P.smax_pos hw) P.upper hanti p φ

/-- The maximal-stretch conformal area is the disk integral `∫_𝔻 smax²`. -/
theorem conformalArea_ρmax :
    conformalArea P.ρmax = ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.smax w ^ 2) :=
  conformalArea_gnomonicFactor P.smax fun _ hw => (P.smax_pos hw).le

/-- The minimal-stretch conformal area is the disk integral `∫_𝔻 smin²`. -/
theorem conformalArea_ρmin :
    conformalArea P.ρmin = ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.smin w ^ 2) :=
  conformalArea_gnomonicFactor P.smin fun w hw => (P.smin_pos w hw).le

/-- **Pu's stability, in the disk chart.** `2π + D ≤ ∫_𝔻 smax²`. -/
theorem two_pi_add_deviation_le (hanti : P.Antipodal) :
    ENNReal.ofReal (2 * π) + P.deviation ≤
      ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.smax w ^ 2) := by
  rw [← P.conformalArea_ρmax]
  exact conformal_hemisphere_stability P.ρmax P.measurable_ρmax (P.lineLength_ge_pi hanti)

/-- **Hausdorff measure bounds `∫_𝔻 smin²`.** This is the isodiametric step: it rests on
`IsodiametricPlane.planarIsodiametricInequality` through `ConformalAreaFormula.area_lower_bound`
and uses only the lower distance bound. -/
theorem four_div_pi_mul_lintegral_smin_le_muH [MeasurableSpace M] [BorelSpace M] :
    ENNReal.ofReal (4 / π) * ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.smin w ^ 2) ≤
      μH[2] (univ : Set M) :=
  (ConformalAreaFormula.area_lower_bound isOpen_ball
    (P.continuousOn_Φ.mono ball_subset_closedBall) P.injOn_Φ P.continuousOn_smin P.smin_pos
    P.lower).trans (measure_mono (subset_univ _))

/-- Dilatation `≤ K` compares the two disk areas: `∫ smax² ≤ K² ∫ smin²`. -/
theorem lintegral_smax_le {K : ℝ} (hK : P.DilatationLE K) :
    ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.smax w ^ 2) ≤
      ENNReal.ofReal (K ^ 2) * ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.smin w ^ 2) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
  have h0 : 0 ≤ P.smax w := (P.smax_pos hw).le
  have h1 : P.smax w ^ 2 ≤ K ^ 2 * P.smin w ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ h0 (hK w hw) 2
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h1

/-- **Quantitative local stability.** If the dilatation is `≤ K` and antipodal boundary points
are `≥ π` apart, then
`(4/π) (2π + ∫ (ρmax - 1)² dA_round) ≤ K² μH[2] univ`. -/
theorem quantitative_lower_bound [MeasurableSpace M] [BorelSpace M] {K : ℝ}
    (hK : P.DilatationLE K) (hanti : P.Antipodal) :
    ENNReal.ofReal (4 / π) * (ENNReal.ofReal (2 * π) + P.deviation) ≤
      ENNReal.ofReal (K ^ 2) * μH[2] (univ : Set M) := by
  calc ENNReal.ofReal (4 / π) * (ENNReal.ofReal (2 * π) + P.deviation)
      ≤ ENNReal.ofReal (4 / π) * ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.smax w ^ 2) := by
        gcongr
        exact P.two_pi_add_deviation_le hanti
    _ ≤ ENNReal.ofReal (4 / π) * (ENNReal.ofReal (K ^ 2) *
          ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.smin w ^ 2)) := by
        gcongr
        exact P.lintegral_smax_le hK
    _ = ENNReal.ofReal (K ^ 2) * (ENNReal.ofReal (4 / π) *
          ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.smin w ^ 2)) := by ring
    _ ≤ ENNReal.ofReal (K ^ 2) * μH[2] (univ : Set M) := by
        gcongr
        exact P.four_div_pi_mul_lintegral_smin_le_muH

/-- Pointwise product comparison in the affine chart: `ρmax ρmin ≤ K ρmin²`. -/
theorem ρmax_le {K : ℝ} (hK : P.DilatationLE K) (z : ℂ) :
    P.ρmax z ≤ ENNReal.ofReal K * P.ρmin z := by
  have hz := toDisk_mem_ball z
  have hc : 0 ≤ (1 + ‖toDisk z‖ ^ 2) / 2 := by positivity
  have hK0 : 0 ≤ K := by
    by_contra hneg
    replace hneg := not_le.1 hneg
    have := hK _ hz
    nlinarith [P.smin_pos _ hz, P.smax_pos hz]
  simp only [ρmax, ρmin, gnomonicFactor]
  rw [← ENNReal.ofReal_mul hK0]
  refine ENNReal.ofReal_le_ofReal ?_
  have := hK _ hz
  calc P.smax (toDisk z) * (1 + ‖toDisk z‖ ^ 2) / 2
      = P.smax (toDisk z) * ((1 + ‖toDisk z‖ ^ 2) / 2) := by ring
    _ ≤ (K * P.smin (toDisk z)) * ((1 + ‖toDisk z‖ ^ 2) / 2) := by gcongr
    _ = K * (P.smin (toDisk z) * (1 + ‖toDisk z‖ ^ 2) / 2) := by ring

/-- **Quasiconformal Pu bound.** Under dilatation `≤ K`, the round area density
`∫ ρmax ρmin dA_round` is at least `2π / K` (this is `quasiconformal_hemisphere_area`). -/
theorem two_pi_le_mul_area {K : ℝ} (hK : P.DilatationLE K) (hanti : P.Antipodal) :
    ENNReal.ofReal (2 * π) ≤
      ENNReal.ofReal K * ∫⁻ z, P.ρmax z * P.ρmin z * ENNReal.ofReal (roundDensity z) :=
  quasiconformal_hemisphere_area P.ρmax P.ρmin P.measurable_ρmax (K := K) (P.ρmax_le hK)
    (P.lineLength_ge_pi hanti)

/-- The round area density is at most `K ∫_𝔻 smin²`. -/
theorem area_le {K : ℝ} (hK : P.DilatationLE K) :
    ∫⁻ z, P.ρmax z * P.ρmin z * ENNReal.ofReal (roundDensity z) ≤
      ENNReal.ofReal K * ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.smin w ^ 2) := by
  rw [← P.conformalArea_ρmin, PuCrofton.conformalArea,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  calc P.ρmax z * P.ρmin z * ENNReal.ofReal (roundDensity z)
      ≤ (ENNReal.ofReal K * P.ρmin z) * P.ρmin z * ENNReal.ofReal (roundDensity z) := by
        gcongr
        exact P.ρmax_le hK z
    _ = ENNReal.ofReal K * (P.ρmin z ^ 2 * ENNReal.ofReal (roundDensity z)) := by ring

/-- **`8 ≤ K² μH[2]`.** Dilatation `≤ K` and the antipodal boundary condition give
`μH[2] univ ≥ 8 / K²`, by `quasiconformal_hemisphere_area` (area `≥ 2π/K`) and the planar
isodiametric inequality (`μH[2] ≥ (4/π) ∫ smin²`, with `smin ≥ smax / K`). -/
theorem eight_le_muH_of_dilatation [MeasurableSpace M] [BorelSpace M] {K : ℝ}
    (hK : P.DilatationLE K) (hanti : P.Antipodal) :
    (8 : ℝ≥0∞) ≤ ENNReal.ofReal (K ^ 2) * μH[2] (univ : Set M) := by
  have hK0 : 0 ≤ K := by
    by_contra hneg
    replace hneg := not_le.1 hneg
    have hz := mem_ball_self (zero_lt_one : (0 : ℝ) < 1) (x := (0 : ℂ))
    have := hK _ hz
    nlinarith [P.smin_pos _ hz, P.smax_pos hz]
  calc (8 : ℝ≥0∞) ≤ ENNReal.ofReal (4 / π) * ENNReal.ofReal (2 * π) :=
        eight_eq_four_div_pi_mul_two_pi.le
    _ ≤ ENNReal.ofReal (4 / π) * (ENNReal.ofReal K *
          (ENNReal.ofReal K * ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.smin w ^ 2))) := by
        gcongr
        exact (P.two_pi_le_mul_area hK hanti).trans (by gcongr; exact P.area_le hK)
    _ = ENNReal.ofReal (K ^ 2) * (ENNReal.ofReal (4 / π) *
          ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.smin w ^ 2)) := by
        rw [ENNReal.ofReal_pow hK0]
        ring
    _ ≤ ENNReal.ofReal (K ^ 2) * μH[2] (univ : Set M) := by
        gcongr
        exact P.four_div_pi_mul_lintegral_smin_le_muH

/-! ### The case `K = 1` -/

/-- `K = 1` means `smax = smin`: the metric is conformal. -/
theorem smax_eq_smin_of_dilatationLE_one (h : P.DilatationLE 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : P.smax w = P.smin w :=
  le_antisymm (by simpa using h w hw) (P.smin_le w hw)

/-- **Sharp `L²` stability for `K = 1`.** `8 + (4/π) ∫ (ρ - 1)² dA_round ≤ μH[2] univ`. -/
theorem eight_add_deviation_le_muH [MeasurableSpace M] [BorelSpace M] (h : P.DilatationLE 1)
    (hanti : P.Antipodal) :
    (8 : ℝ≥0∞) + ENNReal.ofReal (4 / π) * P.deviation ≤ μH[2] (univ : Set M) := by
  have := P.quantitative_lower_bound h hanti
  rwa [show (1 : ℝ) ^ 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul, mul_add,
    ← eight_eq_four_div_pi_mul_two_pi] at this

/-- **`K = 1` recovers `8 ≤ μH[2] univ`.** -/
theorem eight_le_muH [MeasurableSpace M] [BorelSpace M] (h : P.DilatationLE 1)
    (hanti : P.Antipodal) : (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  le_trans le_self_add (P.eight_add_deviation_le_muH h hanti)

/-- **Rigidity at `K = 1`.** If `μH[2] univ ≤ 8` (and `K = 1`), the deviation vanishes. -/
theorem deviation_eq_zero [MeasurableSpace M] [BorelSpace M] (h : P.DilatationLE 1)
    (hanti : P.Antipodal) (hμ : μH[2] (univ : Set M) ≤ 8) : P.deviation = 0 := by
  have h1 := (P.eight_add_deviation_le_muH h hanti).trans hμ
  have h2 : (8 : ℝ≥0∞) + ENNReal.ofReal (4 / π) * P.deviation ≤ 8 + 0 := by rwa [add_zero]
  have h3 := (ENNReal.add_le_add_iff_left (by simp)).1 h2
  have h4 : ENNReal.ofReal (4 / π) * P.deviation = 0 := le_antisymm h3 bot_le
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact absurd h5 (by simp [pi_pos])
  · exact h5

/-- **Rigidity at `K = 1`: the metric is exactly round.** If `K = 1`, antipodal boundary points
are `≥ π` apart, and `μH[2] univ ≤ 8`, then `smax w = 2 / (1 + |w|²)` for every `w` in the open
disk, i.e. the disk metric is the round hemisphere metric (stereographic chart). Together with
`eight_le_muH` this gives `μH[2] univ = 8` exactly in that case. -/
theorem smax_eq_round_of_muH_le_eight [MeasurableSpace M] [BorelSpace M] (h : P.DilatationLE 1)
    (hanti : P.Antipodal) (hμ : μH[2] (univ : Set M) ≤ 8) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    P.smax w = 2 / (1 + ‖w‖ ^ 2) := by
  have h4 : (ENNReal.ofReal (4 / π)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity [pi_pos])).ne'
  have harea : conformalArea P.ρmax ≤ ENNReal.ofReal (2 * π) := by
    have h1 : ENNReal.ofReal (4 / π) * conformalArea P.ρmax ≤
        ENNReal.ofReal (4 / π) * ENNReal.ofReal (2 * π) := by
      rw [← eight_eq_four_div_pi_mul_two_pi]
      calc ENNReal.ofReal (4 / π) * conformalArea P.ρmax
          ≤ ENNReal.ofReal (4 / π) * ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (P.smin w ^ 2) := by
            rw [P.conformalArea_ρmax]
            exact mul_le_mul_right (by simpa using P.lintegral_smax_le h) _
        _ ≤ μH[2] (univ : Set M) := P.four_div_pi_mul_lintegral_smin_le_muH
        _ ≤ 8 := hμ
    exact (ENNReal.mul_le_mul_iff_right h4 ENNReal.ofReal_ne_top).1 h1
  have hrig := conformal_hemisphere_rigidity P.ρmax P.measurable_ρmax
    (P.lineLength_ge_pi hanti) harea
  set g : ℂ → ℝ := fun z => P.smax (toDisk z) * (1 + ‖toDisk z‖ ^ 2) / 2 with hg
  have hgc : Continuous g :=
    ((P.continuousOn_smax.comp_continuous continuous_toDisk toDisk_mem_ball).mul
      (continuous_const.add ((continuous_norm.comp continuous_toDisk).pow 2))).div_const 2
  have hae : g =ᵐ[volume] fun _ => 1 := by
    filter_upwards [hrig] with z hz
    simp only [ρmax, gnomonicFactor] at hz
    have hpos : 0 ≤ g z := by
      have := toDisk_mem_ball z
      have := P.smax_pos this
      simp only [hg]
      positivity
    exact (ENNReal.ofReal_eq_one.1 hz)
  have hg1 : ∀ z, g z = 1 := fun z =>
    congr_fun ((hgc.ae_eq_iff_eq volume continuous_const).1 hae) z
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have := hg1 (toGnomonic w)
  simp only [hg, toDisk_toGnomonic hw'] at this
  have hpos : 0 < 1 + ‖w‖ ^ 2 := by positivity
  field_simp
  linarith

end QuasiconformalDiskParam

end HemisphereLocalStability
