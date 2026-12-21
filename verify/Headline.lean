/-
Headline results of the repository, restated in full so a reviewer can read every hypothesis
without opening the library. Each `example` is closed by the library theorem; the
`#print axioms` lines must list only `propext`, `Classical.choice` and `Quot.sound`.

Run: `scripts/verify_headline.sh`
-/
import GromovFillingArea.DiamondAreaBound
import GromovFillingArea.NAnchorBound
import GromovFillingArea.ConformalHemisphereFilling
import GromovFillingArea.LipschitzSixteenPiSq
import GromovFillingArea.BrouwerDiskFilling
import GromovFillingArea.IsodiametricPlane
import GromovFillingArea.PuCrofton
import GromovFillingArea.CLZUnconditional
import GromovFillingArea.IvanovPolarDisk
import GromovFillingArea.IvanovAreaFromPaths

open MeasureTheory Set Metric
open scoped ENNReal

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-! ### What an `IsometricFilling M` is (see `GromovFillingArea/Basic.lean`)

A compact metric space `M` with an isometric embedding `ι` of the circle of length `2π`
that admits no continuous retraction `M → circle`. No surface or smoothness assumption is
used, so the bounds below hold for a strictly larger class than Gromov's surfaces.
In Mathlib's unnormalized `μH[2]` the round hemisphere has measure `8`. -/

/-- **(1) Every isometric filling:** `π²/2 ≤ μH[2](M)`. -/
example (F : IsometricFilling M) :
    ENNReal.ofReal (Real.pi ^ 2 / 2) ≤ μH[2] (univ : Set M) :=
  gromov_universal_pi_sq_div_two_bound F

/-- **(2) Lipschitz-parametrized fillings:** `2π²/3 ≤ μH[2](M)`. -/
example (F : LipschitzParamFilling M) :
    ENNReal.ofReal (2 * Real.pi ^ 2 / 3) ≤ μH[2] (univ : Set M) :=
  NAnchor.gromov_lipschitz_two_pi_sq_div_three F

/-- **(3) Sharp bound for fillings conformal to the round disk:** `8 ≤ μH[2](M)`. -/
example (F : IsometricFilling M) (Φ : ℂ → M) (lam : ℂ → ℝ)
    (hΦc : ContinuousOn Φ (closedBall 0 1)) (hΦi : InjOn Φ (ball 0 1))
    (hlc : ContinuousOn lam (ball 0 1)) (hlp : ∀ w ∈ ball (0 : ℂ) 1, 0 < lam w)
    (hconf : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖)
    (hbdry : ∀ θ : ℝ, Φ (Circle.exp θ) = F.ι (θ : Circle2Pi)) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  ConformalHemisphereFilling.eight_le_muH_of_conformal_hemisphere F Φ lam hΦc hΦi hlc hlp
    hconf hbdry

#print axioms gromov_universal_pi_sq_div_two_bound
#print axioms NAnchor.gromov_lipschitz_two_pi_sq_div_three
#print axioms ConformalHemisphereFilling.eight_le_muH_of_conformal_hemisphere

/-- **(4) Ivanov's sharp bound for disk models, conditional on shortest-path fans.** A metric
`‖A(z) ·‖` on the unit disk in polar box coordinates `chart (θ, r) = (1 - r) e^{iθ}`: if the
Lipschitz functions `f n i` take circle-distance boundary values and at a.e. point admit a
`ShortestFan` (disjoint unit-speed shortest arcs to `n` boundary points in cyclic order), then
the area `∫ det A · (1 - r)` is at least `2π`. The fan is a hypothesis, not proved. -/
example (A : ℂ → (ℂ →L[ℝ] ℂ))
    (hA : ∀ᵐ x ∂(volume.restrict IvanovPolar.box),
      IvanovFrameOrder.IsPositive (A (IvanovPolarChart.chart x)))
    {K : NNReal} (f : ℕ → ℕ → ℂ → ℝ)
    (hL : ∀ n, 2 ≤ n → ∀ i ≤ n, LipschitzWith K (f n i))
    (hb : ∀ n, 2 ≤ n → ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * Real.pi),
      f n i (Complex.exp (θ * Complex.I)) =
        IvanovPeriodic.cdist (θ - i * (2 * Real.pi / n)))
    (hfn : ∀ n, 2 ≤ n → f n n = f n 0)
    (hfan : ∀ n, 2 ≤ n → ∀ᵐ x ∂(volume.restrict IvanovPolar.box), x.2 ∈ Ioo (0 : ℝ) 1 →
      ∃ Ae : ℂ ≃L[ℝ] ℂ, (Ae : ℂ →L[ℝ] ℂ) = A (IvanovPolarChart.chart x) ∧
        IvanovAreaFromPaths.ShortestFan n Ae (f n) (IvanovPolarChart.chart x))
    (hρ : IntegrableOn (fun x : ℝ × ℝ =>
      IvanovCyclicAssembly.detC (A (IvanovPolarChart.chart x)) * (1 - x.2)) IvanovPolar.box) :
    2 * Real.pi ≤ ∫ x in IvanovPolar.box,
      IvanovCyclicAssembly.detC (A (IvanovPolarChart.chart x)) * (1 - x.2) :=
  IvanovAreaFromPaths.two_pi_le_area_of_paths A hA f hL hb hfn hfan hρ

#print axioms IvanovAreaFromPaths.two_pi_le_area_of_paths

/-! ### Further milestones (statements printed by `#check`, audited by `#print axioms`) -/

#check @gromov_lipschitz_sixteen_pi_sq_div_27
#check @disk_filling_area_ge_pi_sq_div_two
#check @IsodiametricPlane.planarIsodiametricInequality
#check @PuCrofton.conformal_hemisphere_area_ge_two_pi
#check @PuCrofton.conformal_hemisphere_rigidity
#check @FourierJordan.clz_hausdorff_bound
#check @IvanovPolarDisk.two_pi_le_area

#print axioms gromov_lipschitz_sixteen_pi_sq_div_27
#print axioms disk_filling_area_ge_pi_sq_div_two
#print axioms IsodiametricPlane.planarIsodiametricInequality
#print axioms PuCrofton.conformal_hemisphere_area_ge_two_pi
#print axioms PuCrofton.conformal_hemisphere_rigidity
#print axioms FourierJordan.clz_hausdorff_bound
#print axioms IvanovPolarDisk.two_pi_le_area
