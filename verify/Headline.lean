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
import GromovFillingArea.FinslerPLFilling
import GromovFillingArea.SquareHemisphere
import GromovFillingArea.CalibrationGapN7
import GromovFillingArea.CrossPolytopeFloor
import GromovFillingArea.CrossPolytopeTargets
import GromovFillingArea.TorusBound

open MeasureTheory Set Metric
open scoped ENNReal Manifold Bundle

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

/-! ### Finsler metrics and square-celled surfaces, in every genus

`FinslerPL.PLFinsler F` puts a norm on every triangle of an oriented PL filling `F`, and `htArea`
is its Holmes–Thompson area. `OrientedSquareFilling n` is an oriented square-celled filling of the
cycle of length `2n` without shortcuts. Neither definition mentions the genus. -/

/-- **(5) Reversible Finsler metrics, every genus:** Holmes–Thompson area at least `3π/2`, which is
75% of the conjectured `2π`. `hlip` says that the distances to the boundary points at `0`, `π/4`,
`π/2` and `3π/4` are `1`-Lipschitz for the face norms after affine extension from the vertices.
The other hypotheses say that the boundary polygon runs once round the circle, with a vertex at
each multiple of `π/4`. -/
example (F : OrientedPLFilling M) (m : FinslerPL.PLFinsler F)
    (hlip : ∀ k, m.OneLipschitz (FinslerPL.anchor F k)) (t : ℕ → ℝ)
    (hbdry : ∀ k < F.N, F.bdry (k : ZMod F.N) = (t k : Circle2Pi))
    (hmono : ∀ k < F.N, t k ≤ t (k + 1)) (hper : t F.N = t 0 + 2 * Real.pi)
    (hkink : ∀ k < F.N, BoundaryCirculation.NoMultiple 4 (t k) (t (k + 1))) :
    3 * Real.pi / 2 ≤ m.htArea :=
  FinslerPL.htArea_ge F m hlip t hbdry hmono hper hkink

/-- **(6) The discrete filling area of short cycles is sharp in every genus:** for `n ≤ 7` the
least number of squares in an even oriented filling of the cycle of length `2n` is
`n (n - 1) / 2`. -/
example {n : ℕ} (h1 : 1 ≤ n) (h7 : n ≤ 7) :
    IsLeast {c | ∃ F : OrientedSquareFilling n, F.graph.Colorable 2 ∧ Fintype.card F.Cell = c}
      (n * (n - 1) / 2) :=
  SquareHemisphere.isLeast_card h1 h7

/-- **(7) Calibrations stop short of the discrete conjecture at `n = 7`:** an edge function on the
hull of the cycle of length `14` with flux at most `1` around every square has flux at most
`41 / 2 < 21` along the cycle. -/
example (α : (Fin 7 → ℤ) → (Fin 7 → ℤ) → ℝ) (hα : ∀ f g, α g f = -α f g)
    (hflux : ∀ q : Fin 4 → Fin 7 → ℤ, (∀ i, CalibrationGapN7.IsHull (q i)) →
      (∀ i, CalibrationGapN7.HullAdj (q i) (q (i + 1))) → ∑ i, α (q i) (q (i + 1)) ≤ 1) :
    ∑ k, α (CalibrationGapN7.cyc k) (CalibrationGapN7.cyc (k + 1)) ≤ 41 / 2 :=
  CalibrationGapN7.calibration_le α hα hflux

#print axioms FinslerPL.htArea_ge
#print axioms SquareHemisphere.isLeast_card
#print axioms CalibrationGapN7.calibration_le

/-! ### Surfaces that map to `ℓ¹ⁿ`, and the values `π` and `π³/8` -/

/-- **(8) Fillings over the cube curve in `ℓ¹ⁿ`, every genus:** Holmes–Thompson area at least
`2π (1 - 1/n)`. `hlip` says that the map `x` to `ℓ¹ⁿ`, affine on faces, does not increase lengths:
the unit ball of each face lies in the slice `∑ᵢ |⟨u, dxᵢ⟩| ≤ 1` of the cross-polytope. `hN` and
`hrim` say that the rim has `2n` corners, and that coordinate `i` of corner `k` is `π/n` for
`i < k ≤ i + n` and `0` otherwise. -/
example (F : OrientedPLFilling M) (m : FinslerPL.PLFinsler F) {n : ℕ} (hn : 0 < n)
    (x : Fin n → M → ℝ)
    (hlip : ∀ f, ∀ u ∈ m.ball f, ∑ i, |PlanarPolar.dot u (FinslerPL.cov F (x i) f)| ≤ 1)
    (hN : F.N = 2 * n)
    (hrim : ∀ i : Fin n, ∀ k ≤ F.N, x i (F.ι (F.bdry (k : ZMod F.N))) =
      if (i : ℕ) < k ∧ k ≤ i + n then Real.pi / n else 0) :
    2 * Real.pi * (1 - 1 / n) ≤ m.htArea :=
  CrossPolytope.htArea_ge_floor m hn x hlip ⟨hN, hrim⟩

/-- **(9) No filling has Busemann–Hausdorff area `π`:** this area is `(π/4) μH[2]`. -/
example (F : IsometricFilling M) :
    ENNReal.ofReal Real.pi < ENNReal.ofReal (Real.pi / 4) * μH[2] (univ : Set M) :=
  CrossPolytope.pi_lt_bh_area F

#print axioms CrossPolytope.htArea_ge_floor
#print axioms CrossPolytope.floor_tendsto
#print axioms CrossPolytope.floor_repaired
#print axioms CrossPolytope.pi_lt_bh_area
#print axioms CrossPolytope.flat_disc_area
/-- **(8) Riemannian surfaces of every genus:** a compact orientable `C¹` surface with a continuous
Riemannian metric (`dist` is the Riemannian distance) whose boundary is an isometric image of the
circle of length `2π` has area at least `5.917`, where area is `π/4 · μH[2]`. Orientable means:
a family `𝒜` of `C¹` charts covers `M` and all coordinate changes in `𝒜` have positive Jacobian.
The coordinate change is differentiated within the closed half-plane. -/
example {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M]
    (hor : ∃ 𝒜 ⊆ IsManifold.maximalAtlas (𝓡∂ 2) 1 M, (∀ x : M, ∃ e ∈ 𝒜, x ∈ e.source) ∧
      ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, ∀ x ∈ e.source ∩ e'.source,
        0 < (fderivWithin ℝ (e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm) (range (𝓡∂ 2))
          (e.extend (𝓡∂ 2) x)).det)
    (ι : Circle2Pi → M) (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι) :
    ENNReal.ofReal (4 / Real.pi * 5.917) ≤ μH[2] (univ : Set M) :=
  TorusBound.filling_area_ge hor hι hbd

#print axioms TorusBound.filling_area_ge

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
