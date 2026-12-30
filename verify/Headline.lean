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
import GromovFillingArea.PetrieBound
import GromovFillingArea.Petrie21Bound
import GromovFillingArea.PlanarSantalo
import GromovFillingArea.RiemannianCellPrice
import GromovFillingArea.RhombusDisk
import GromovFillingArea.RandersBusemannCollapse
import GromovFillingArea.SphericalFilling
import GromovFillingArea.OrientableSurface
import GromovFillingArea.SU2Filling
import GromovFillingArea.SU2AreaBound
import GromovFillingArea.GimbalLock
import GromovFillingArea.CompactSurfaceSU2
import GromovFillingArea.HemisphereArea
import GromovFillingArea.RoundSurfaceSU2
import GromovFillingArea.CatOneFilling
import GromovFillingArea.ShortLoop
import GromovFillingArea.SphericalDisk
import GromovFillingArea.VertexAngles
import GromovFillingArea.YauLawsonTori
import GromovFillingArea.MetricStructures
import GromovFillingArea.DeltaLipschitzFilling
import GromovFillingArea.DeltaSurfaceBound
import GromovFillingArea.DehnFunction
import GromovFillingArea.DehnSurface
import GromovFillingArea.CapFilling
import GromovFillingArea.FillingRadius
import GromovFillingArea.HemisphereStability
import GromovFillingArea.StabilitySlab
import GromovFillingArea.StabilitySmall
import GromovFillingArea.StabilityOptimal
import GromovFillingArea.IvanovRiemannianDisk
import GromovFillingArea.IsospectralFilling

open MeasureTheory Set Metric
open scoped ENNReal Manifold Bundle

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-! ### What an `IsometricFilling M` is (see `GromovFillingArea/Basic.lean`)

A compact metric space `M` with an isometric embedding `ι` of the circle of length `2π`
that admits no continuous retraction `M → circle`. No surface or smoothness assumption is
used, so the bounds below hold for a strictly larger class than Gromov's surfaces.
In Mathlib's unnormalized `μH[2]` the round hemisphere has measure `8`. -/

/-- **(0) Gromov's surfaces are isometric fillings:** let `M` be a compact `C¹` surface, of
any genus, orientable or not, with a continuous Riemannian metric (`dist` is the Riemannian
distance), whose boundary is an isometric image of the circle of length `2π`. Then the circle is
not a retract of `M`. So the bounds for `IsometricFilling` apply to `M`. -/
example [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M]
    (ι : Circle2Pi → M) (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι) :
    ∃ F : IsometricFilling M, F.ι = ι :=
  ⟨CompactSurface.isometricFilling hι hbd, rfl⟩

#print axioms OrientableSurface.isometricFilling
#print axioms CompactSurface.no_retraction
#print axioms CompactSurface.isometricFilling

/-- **(0a) A non-orientable example:** the flat Möbius band, the strip `[0, π] × ℝ` modulo
`(s, x) ↦ (π - s, x + π)` with its Riemannian distance. It is not orientable, its boundary is an
isometric copy of the circle of length `2π`, and it is an isometric filling of that circle. -/
example : ¬ SurfaceOrientation.IsOrientable MobiusBand.Band ∧ Isometry MobiusBand.rim ∧
    (𝓡∂ 2).boundary MobiusBand.Band = range MobiusBand.rim ∧
    ∃ F : IsometricFilling MobiusBand.Band, F.ι = MobiusBand.rim :=
  ⟨MobiusBand.not_isOrientable, MobiusBand.isometry_rim, MobiusBand.boundary_eq,
    MobiusBand.filling, rfl⟩

#print axioms MobiusBand.not_isOrientable
#print axioms MobiusBand.isometry_rim
#print axioms MobiusBand.boundary_eq
#print axioms MobiusBand.no_retraction
#print axioms MobiusBand.filling

/-- **(0b) The area of the flat Möbius band is `π²`,** so `μH[2] = 4π`, more than the `8` of the
round hemisphere. -/
example : μH[2] (univ : Set MobiusBand.Band) = ENNReal.ofReal (4 * Real.pi) ∧
    ENNReal.ofReal (Real.pi / 4) * μH[2] (univ : Set MobiusBand.Band) =
      ENNReal.ofReal (Real.pi ^ 2) ∧
    (8 : ℝ≥0∞) < μH[2] (univ : Set MobiusBand.Band) :=
  ⟨MobiusBand.muH_univ, MobiusBand.area_eq, MobiusBand.eight_lt_muH⟩

#print axioms MobiusBand.muH_univ
#print axioms MobiusBand.area_eq
#print axioms MobiusBand.eight_lt_muH

/-- **(0c) `(π / 4) μH[2]` is the integral of the area density `√(det Gram)`:** cut a `C¹`
Riemannian surface, boundary allowed, into countably many measurable pieces, each inside one
chart. The density integrals over the pieces add up to `(π / 4) μH[2](M)`. -/
example [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (z : ℕ → M) (A : ℕ → Set M)
    (hA : ∀ k, MeasurableSet (A k)) (hAz : ∀ k, A k ⊆ (extChartAt (𝓡∂ 2) (z k)).source)
    (hd : Pairwise (Function.onFun Disjoint A)) (hU : ⋃ k, A k = univ) :
    ∑' k, ∫⁻ x in (extChartAt (𝓡∂ 2) (z k)).target ∩ (extChartAt (𝓡∂ 2) (z k)).symm ⁻¹' A k,
        ENNReal.ofReal (RiemannArea.areaDens (z k) ((extChartAt (𝓡∂ 2) (z k)).symm x)) =
      ENNReal.ofReal (Real.pi / 4) * μH[2] (univ : Set M) :=
  RiemannAreaIntegral.tsum_lintegral_areaDens z hA hAz hd hU

#print axioms RiemannAreaIntegral.lintegral_areaDens_eq
#print axioms RiemannAreaIntegral.tsum_lintegral_areaDens
#print axioms RiemannAreaIntegral.exists_chart_partition
#print axioms MobiusBand.areaDens_eq_one
#print axioms MobiusBand.tsum_lintegral_areaDens

/-- **(0d) Area does not depend on the charts:** cut `M` into countably many measurable pieces in
two ways, each piece inside a chart of the maximal `C¹` atlas. The integrals of the area density
`√(det Gram)` add up to the same total. -/
example [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M]
    (e e' : ℕ → OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (A A' : ℕ → Set M)
    (he : ∀ k, e k ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M)
    (he' : ∀ k, e' k ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M)
    (hA : ∀ k, MeasurableSet (A k)) (hA' : ∀ k, MeasurableSet (A' k))
    (hAe : ∀ k, A k ⊆ (e k).source) (hAe' : ∀ k, A' k ⊆ (e' k).source)
    (hd : Pairwise (Function.onFun Disjoint A)) (hd' : Pairwise (Function.onFun Disjoint A'))
    (hU : ⋃ k, A k = univ) (hU' : ⋃ k, A' k = univ) :
    ∑' k, ∫⁻ x in (e k).extend (𝓡∂ 2) '' A k,
        ENNReal.ofReal (ChartIndependentArea.chartDens (e k) x) =
      ∑' k, ∫⁻ x in (e' k).extend (𝓡∂ 2) '' A' k,
        ENNReal.ofReal (ChartIndependentArea.chartDens (e' k) x) :=
  ChartIndependentArea.tsum_chartDens_eq_tsum he hA hAe hd hU he' hA' hAe' hd' hU'

#print axioms ChartIndependentArea.chartDens_change
#print axioms ChartIndependentArea.setLIntegral_change
#print axioms ChartIndependentArea.lintegral_chartDens_eq
#print axioms ChartIndependentArea.tsum_chartDens_eq_tsum

/-- **(0e) The Riemannian area of every filling surface is at least `π³ / 6`:** `M` is a compact
`C¹` Riemannian surface, of any genus, orientable or not, whose boundary is an isometric circle of
length `2π`. Moreover `8 ≤ μH[2](M)` holds exactly when the area is at least `2π`. -/
example [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M]
    (ι : Circle2Pi → M) (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι) :
    ENNReal.ofReal (Real.pi ^ 3 / 6) ≤ RiemannianArea.riemannianArea M ∧
      ((8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) ↔
        ENNReal.ofReal (2 * Real.pi) ≤ RiemannianArea.riemannianArea M) :=
  ⟨RiemannianArea.pi_cube_div_six_le hι hbd, RiemannianArea.eight_le_muH_iff⟩

#print axioms RiemannianArea.riemannianArea_eq
#print axioms RiemannianArea.tsum_eq_riemannianArea
#print axioms RiemannianArea.eight_le_muH_iff
#print axioms RiemannianArea.pi_cube_div_six_le
#print axioms RiemannianArea.two_pi_le_of_great_circle
#print axioms RiemannianArea.riemannianArea_mobiusBand

/-- **(0f) A non-orientable filling inside `SU(2)`:** the flat Möbius band has a map to the round
`SU(2)` that does not increase distances and takes the boundary to a great circle, keeping its
distances. The image has at least the measure of a hemisphere. -/
example : LipschitzWith 1 MobiusBand.fold ∧
    (∀ θ φ, dist (MobiusBand.fold (MobiusBand.rim θ)) (MobiusBand.fold (MobiusBand.rim φ)) =
      dist θ φ) ∧ (8 : ℝ≥0∞) ≤ μH[2] (range MobiusBand.fold) :=
  ⟨MobiusBand.lipschitz_fold, MobiusBand.dist_fold_rim, MobiusBand.eight_le_muH_range_fold⟩

#print axioms MobiusBand.lipschitz_fold
#print axioms MobiusBand.fold_rim
#print axioms MobiusBand.dist_fold_rim
#print axioms MobiusBand.two_pi_le_riemannianArea
#print axioms MobiusBand.eight_le_muH_range_fold

/-- **(0g) Gromov's constant is attained:** the round hemisphere is an isometric filling of the
circle of length `2π` with `μH[2] = 8`. It is also the exact image of the folded Möbius band. -/
example : (∃ F : IsometricFilling Hemisphere.Hemi,
      F.ι = Hemisphere.ι ∧ μH[2] (univ : Set Hemisphere.Hemi) = 8) ∧
    range MobiusBand.fold = HemisphereArea.hemi ∧ μH[2] HemisphereArea.hemi = 8 :=
  ⟨HemisphereArea.exists_filling_muH_eq_eight, HemisphereArea.range_fold, HemisphereArea.muH_hemi⟩

#print axioms HemisphereArea.range_fold
#print axioms HemisphereArea.muH_hemi
#print axioms HemisphereArea.muH_univ_hemi
#print axioms HemisphereArea.exists_filling_muH_eq_eight
#print axioms HemisphereArea.le_eight_of_forall_filling

open LeftInvariantSU2 LeftInvariantSU2.SU2 SU2Filling in
open scoped Manifold Bundle in
/-- **(0h) Every great circle of the round `SU(2)`, every genus, orientable or not:** a compact
surface filling it, mapped without a distance condition, has area at least `2π`. -/
example {M : Type} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] {ι : Circle2Pi → M} (hι : Isometry ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) {x : Round} {u : V3} (hu : ‖u‖ = 1) {f : M → Round}
    (hf : LipschitzWith 1 f) (hbdf : ∀ θ, f (ι θ) = greatCircle x hu θ) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  RoundSurfaceSU2.eight_le_muH_of_round_great_circle hι hbd hu hf hbdf

#print axioms RoundSurfaceSU2.eight_le_muH_of_round_great_circle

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

/-- **(4b) Ivanov's sharp bound for Riemannian disks, no cyclic-family or fan hypothesis.**
`N` is a metric space with a global chart `Φ` from the closed unit disk (`lip`, `inj`, `surj`).
In the open disk its distance is infinitesimally `‖A z ·‖` for a continuous positive frame `A`
(so `g = AᵀA`), any two points are joined by a shortest path (assumed, not derived), and the
boundary circle carries the distance of the circle of length `2π` (`cdist`). Then the
coordinate area `∫ det A` is at least `2π`. Not covered: topological disks without such a
chart and metric. Not proved here: `∫ det A` equals the Hausdorff area of `N`. -/
example {N : Type*} [MetricSpace N] (Φ : ℂ → N) (A : ℂ → (ℂ →L[ℝ] ℂ)) (K : NNReal)
    (lip : LipschitzOnWith K Φ (closedBall 0 1))
    (inj : InjOn Φ (closedBall 0 1)) (surj : SurjOn Φ (closedBall 0 1) univ)
    (posA : ∀ z ∈ ball (0 : ℂ) 1, ∀ u : ℂ, u ≠ 0 → 0 < (A z u * (starRingEnd ℂ) u).re)
    (contA : ContinuousOn A (ball 0 1))
    (infinitesimal : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0,
      ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
        |dist (Φ w₁) (Φ w₂) - ‖A z (w₁ - w₂)‖| ≤ ε * ‖w₁ - w₂‖)
    (geodesic : ∀ x y : N, ∃ γ : ℝ → N,
      (∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|) ∧
        γ 0 = x ∧ γ (dist x y) = y)
    (boundary : ∀ θ φ : ℝ, dist (Φ (Complex.exp (θ * Complex.I)))
      (Φ (Complex.exp (φ * Complex.I))) = IvanovPeriodic.cdist (θ - φ)) :
    2 * Real.pi ≤ ∫ z in ball (0 : ℂ) 1,
      ((A z 1).re * (A z Complex.I).im - (A z Complex.I).re * (A z 1).im) :=
  IvanovDisk.RiemannianDisk.two_pi_le_area
    ⟨Φ, A, K, lip, inj, surj, posA, contA, infinitesimal, geodesic, boundary⟩

#print axioms IvanovDisk.RiemannianDisk.two_pi_le_area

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

/-- **(8b) The bound rises to `6`:** the same surfaces, of every genus, have area at least `6`,
where area is `π/4 · μH[2]`. The hypotheses are those of (8), written out again. -/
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
    ENNReal.ofReal (4 / Real.pi * 6) ≤ μH[2] (univ : Set M) :=
  PetrieBound.filling_area_ge_six hor hι hbd

#print axioms PetrieBound.filling_area_ge_six

/-- **(8c) The bound rises to `6.0289`:** the same surfaces, of every genus, have area at least
`6.0289`, where area is `π/4 · μH[2]`. The hypotheses are those of (8), written out again. -/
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
    ENNReal.ofReal (4 / Real.pi * 6.0289) ≤ μH[2] (univ : Set M) :=
  Petrie21Bound.filling_area_ge hor hι hbd

#print axioms Petrie21Bound.filling_area_ge

/-! ### Other definitions of area for Finsler metrics

In a plane whose norm has the unit ball `B`, Holmes–Thompson area has the density `|B°| / π`,
Busemann–Hausdorff area `π / |B|`, and Gromov's mass `1 / max |v ∧ w|` with `v, w` in `B`. The
four statements below say which of them respect the bound `2π` for reversible metrics, for
one-way metrics and for Riemannian surfaces that imitate a norm. The write-up is
`visualizations/finsler_areas/README.md`. -/

/-- **(8) Blaschke–Santaló in the plane, for every set.** For reversible norms this says that
Busemann–Hausdorff area is never below Holmes–Thompson area. -/
example (B : Set (Fin 2 → ℝ)) :
    volume B * volume {w : Fin 2 → ℝ | ∀ v ∈ B, |v 0 * w 0 + v 1 * w 1| ≤ 1} ≤
      ENNReal.ofReal (Real.pi ^ 2) :=
  PlanarSantalo.santalo B

/-- **(9) One-way metrics can have as little Busemann–Hausdorff area as we like.** On the round
hemisphere (`θ` longitude, `φ` latitude) take the norm `√(cos² φ θ'² + φ'²) + s φ'`. Its
Busemann–Hausdorff area is below any `ε > 0` for a suitable `s < 1`. The length of a path between
rim points does not depend on `s` (`RandersCollapse.length_eq_of_rim`). -/
example {ε : ℝ} (hε : 0 < ε) : ∃ s, 0 < s ∧ s < 1 ∧
    ∫ φ in (0 : ℝ)..(Real.pi / 2), ∫ _θ in (0 : ℝ)..(2 * Real.pi),
      Real.pi / (volume {v : Fin 2 → ℝ |
        √(Real.cos φ ^ 2 * v 0 ^ 2 + 1 * v 1 ^ 2) + s * v 1 ≤ 1}).toReal < ε :=
  let ⟨s, h0, h1, h, _⟩ := RandersCollapse.exists_busemannAreaLat_lt hε
  ⟨s, h0, h1, h⟩

/-- **(10) Gromov's mass goes below `2π` on reversible disks.** The rhombus disk has `2n` rim
edges and `n (n + 1) / 2` unit cells with the `ℓ¹` norm. Scaled to rim length `2π` its mass is
`π² / 2 (1 + 1 / n) < 2π` for `n ≥ 4`. It has no shortcuts: before scaling, every path between the
rim points `s` and `t` is at least as long as the arc between them. -/
example {n : ℕ} (hn : 4 ≤ n) :
    RhombusDisk.massArea n (by omega) = Real.pi ^ 2 / 2 * (1 + 1 / n) ∧
      RhombusDisk.massArea n (by omega) < 2 * Real.pi ∧
      ∀ s ∈ Icc (0 : ℝ) (2 * n), ∀ t ∈ Icc (0 : ℝ) (2 * n), ∀ L,
        RhombusDisk.Path n (.inl (s, 1 / 2)) (.inl (t, 1 / 2)) L →
          min |s - t| (2 * n - |s - t|) ≤ L :=
  ⟨RhombusDisk.massArea_eq n _, RhombusDisk.massArea_lt_two_pi hn, fun _ hs _ ht _ h =>
    RhombusDisk.arc_le_of_path hs.1 hs.2 ht.1 ht.2 h⟩

/-- **(11) Handles do not help a Riemannian surface to imitate the `ℓ¹` plane.** `S` is an oriented
triangulated surface of any genus with a piecewise flat metric `m`, and `P` is a polygon in the
plane. `hu`–`hvb` say that the boundary values `x + y` and `x - y` of `P` extend to `1`-Lipschitz
functions on `S`. They do if boundary points are at least as far apart in `S` as in the `ℓ¹` norm.
Then `S` has at least twice the area of `P`. A flat disk attains this. -/
example {V : Type*} {S : RiemannianCell.OrientedSurface V} (m : RiemannianCell.FlatMetric S)
    (P : ZMod S.N → ℂ) (u v : V → ℝ) (hu : m.OneLipschitz u) (hv : m.OneLipschitz v)
    (hub : ∀ k, u (S.bdry k) = (P k).re + (P k).im)
    (hvb : ∀ k, v (S.bdry k) = (P k).re - (P k).im) :
    2 * |RiemannianCell.polyArea P| ≤ m.area :=
  RiemannianCell.two_mul_abs_polyArea_le_area m P u v hu hv hub hvb

#print axioms PlanarSantalo.santalo
#print axioms RandersCollapse.exists_busemannAreaLat_lt
#print axioms RandersCollapse.length_eq_of_rim
#print axioms RhombusDisk.massArea_lt_two_pi
#print axioms RhombusDisk.arc_le_of_path
#print axioms RiemannianCell.two_mul_abs_polyArea_le_area

/-- **Sharp bound for fillings inside a round hypersphere, any genus and any dimension:** a filling
with a `1`-Lipschitz map to the unit sphere of a real inner product space `E` that takes the
boundary to the great circle through the orthonormal vectors `e₁, e₂` has `8 ≤ μH[2](M)`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : IsometricFilling M)
    {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0) {f : M → E}
    (hf : LipschitzWith 1 f) (hS : ∀ x, ‖f x‖ = 1)
    (hbd : ∀ t : ℝ, f (F.ι (t : Circle2Pi)) = Real.cos t • e₁ + Real.sin t • e₂) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  SphericalFilling.eight_le_muH_of_sphere_map F h₁ h₂ h hf hS hbd

#print axioms SphericalFilling.eight_le_muH_of_sphere_map
#print axioms SphericalFilling.eight_le_muH_of_mem_squares

/-! ### Fillings inside `SU(2)` with a left-invariant metric, every genus

`SU2 A` is the group of unit quaternions with the left-invariant Riemannian metric
`⟪A (q⁻¹ v), A (q⁻¹ w)⟫`. Here `A` is a linear automorphism of the Lie algebra `ℝ³`, and `imVec a`
is the imaginary part of a quaternion `a`. Every left-invariant metric has this form
(`exists_forall_inner_eq`). -/

open LeftInvariantSU2 LeftInvariantSU2.SU2 in
open scoped Quaternion in
/-- What the distance of `SU2 A` means: the infimum of the lengths `∫₀¹ ‖A (c⁻¹ c')‖ dt` over the
`C¹` curves `c` of unit quaternions from `x` to `y`. -/
example (A : V3 ≃L[ℝ] V3) (x y : SU2 A) : edist x y =
    ⨅ (c : ℝ → ℍ) (_ : ContDiffOn ℝ 1 c (Icc 0 1)) (_ : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ = 1)
      (_ : c 0 = x) (_ : c 1 = y),
      ∫⁻ t in Icc (0 : ℝ) 1, ‖A (imVec (star (c t) * derivWithin c (Icc 0 1) t))‖ₑ :=
  edist_eq_iInf x y

open LeftInvariantSU2 LeftInvariantSU2.SU2 in
open scoped Quaternion in
/-- **Sharp bound inside `SU(2)`, any genus, any left-invariant metric:** let the great circle `c`
through the orthonormal quaternions `e₁, e₂` keep the distances of the circle of length `2π`. If a
compact space `S` has a circle `ι` that is not a retract of `S`, for example the boundary of a
compact surface, then every continuous `f : S → SU(2)` with boundary values `c` has
`8 ≤ μH[2](f(S))`. -/
example {A : V3 ≃L[ℝ] V3} {S : Type*} [TopologicalSpace S] [CompactSpace S] {e₁ e₂ : ℍ}
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0) {c : Circle2Pi → SU2 A}
    (hc : ∀ t : ℝ, (c (t : Circle2Pi) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hd : ∀ θ φ, dist θ φ ≤ dist (c θ) (c φ)) {f : S → SU2 A} (hf : Continuous f)
    (ι : Circle2Pi → S) (hbd : ∀ θ, f (ι θ) = c θ)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    (8 : ℝ≥0∞) ≤ μH[2] (range f) :=
  SU2Filling.eight_le_muH_range_of_great_circle h₁ h₂ h hc hd hf ι hbd hr

open LeftInvariantSU2 LeftInvariantSU2.SU2 in
open scoped Quaternion in
/-- **The same bound for Riemannian surfaces of every genus:** `M` is a compact `C¹`
surface as in (0), orientable or not, its boundary is an isometric image of the circle, and
`f : M → SU(2)` does not increase distances. If `f` takes the boundary to a great circle that
keeps its distances in `SU(2)`, then `8 ≤ μH[2](M)`. -/
example [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M]
    (ι : Circle2Pi → M) (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι)
    {A : V3 ≃L[ℝ] V3} {f : M → SU2 A} (hf : LipschitzWith 1 f)
    {e₁ e₂ : ℍ} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0)
    (hc : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hd : ∀ θ φ, dist θ φ ≤ dist (f (ι θ)) (f (ι φ))) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  CompactSurfaceSU2.eight_le_muH_of_great_circle hι hbd hf h₁ h₂ h hc hd

open LeftInvariantSU2 LeftInvariantSU2.SU2 in
/-- The squashed metric `l₀² ω₀² + l₁² ω₁² + l₂² ω₂²` in Euler angles: the squared speed of the
curve with angles `α, β, γ`. -/
example {l : Fin 3 → ℝ} {hl : ∀ i, 0 < l i} {α β γ : ℝ → ℝ} (hα : ContDiff ℝ 1 α)
    (hβ : ContDiff ℝ 1 β) (hγ : ContDiff ℝ 1 γ) (t : ℝ) :
    ‖mfderiv 𝓘(ℝ) (𝓡 3)
      (fun s => (SU2Filling.euler (α s) (β s) (γ s) : SU2 (SU2Filling.squash l hl))) t 1‖ ^ 2 =
      l 0 ^ 2 * ((Real.sin (γ t) * deriv β t -
        Real.sin (β t) * Real.cos (γ t) * deriv α t) / 2) ^ 2 +
      l 1 ^ 2 * ((Real.cos (γ t) * deriv β t +
        Real.sin (β t) * Real.sin (γ t) * deriv α t) / 2) ^ 2 +
      l 2 ^ 2 * ((deriv γ t + Real.cos (β t) * deriv α t) / 2) ^ 2 :=
  SU2Filling.norm_sq_mfderiv_euler hα hβ hγ t

open LeftInvariantSU2 LeftInvariantSU2.SU2 in
/-- For squashed metrics the hypothesis is explicit: the loop `α ↦ (α, π/2, 0)` in Euler angles is
isometric exactly when `l₀ = 1`, `l₁ ≥ 1` and `l₂ ≥ 1`. -/
example {l : Fin 3 → ℝ} {hl : ∀ i, 0 < l i} :
    Isometry (SU2Filling.eulerLoop (Real.pi / 2) : Circle2Pi → SU2 (SU2Filling.squash l hl)) ↔
      l 0 = 1 ∧ 1 ≤ l 1 ∧ 1 ≤ l 2 :=
  SU2Filling.isometry_eulerLoop_pi_div_two_iff

open LeftInvariantSU2 LeftInvariantSU2.SU2 in
open scoped Quaternion in
/-- **Any squashed metric, any genus, no condition on distances:** let `SU(2)` carry the metric
`l₀² ω₀² + l₁² ω₁² + l₂² ω₂²` with `l₀, l₁, l₂ > 0`. If a space `S` has a circle `ι` that is not a
retract of `S`, for example the boundary of a compact surface, then every continuous
`f : S → SU(2)` that takes `ι` to a great circle satisfies
`8 min (l₀ l₁, l₀ l₂, l₁ l₂) ≤ μH[2](f(S))`, that is `Area ≥ 2π min (l₀ l₁, l₀ l₂, l₁ l₂)`. -/
example {l : Fin 3 → ℝ} {hl : ∀ i, 0 < l i} {S : Type*} [TopologicalSpace S] {e₁ e₂ : ℍ}
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0)
    {f : S → SU2 (SU2Filling.squash l hl)} (hf : Continuous f) (ι : Circle2Pi → S)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    ENNReal.ofReal (8 * min (l 0 * l 1) (min (l 0 * l 2) (l 1 * l 2))) ≤ μH[2] (range f) :=
  SU2AreaBound.ofReal_min_le_muH_range_squash h₁ h₂ h hf ι hbd hr

open LeftInvariantSU2 LeftInvariantSU2.SU2 in
open scoped Quaternion in
/-- **The same bound for Riemannian surfaces of every genus:** `M` is a compact `C¹`
surface, orientable or not, whose boundary is an isometric image of the circle, `f : M → SU(2)`
does not increase distances and takes the boundary to a great circle, which may have shortcuts in
`SU(2)`. In particular `8 ≤ μH[2](M)` if `l i * l j ≥ 1` for all `i ≠ j`. -/
example [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M]
    (ι : Circle2Pi → M) (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι)
    {l : Fin 3 → ℝ} {hl : ∀ i, 0 < l i} {f : M → SU2 (SU2Filling.squash l hl)}
    (hf : LipschitzWith 1 f) {e₁ e₂ : ℍ} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0)
    (hc : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂) :
    ENNReal.ofReal (8 * min (l 0 * l 1) (min (l 0 * l 2) (l 1 * l 2))) ≤ μH[2] (univ : Set M) ∧
      ((∀ i j, i ≠ j → 1 ≤ l i * l j) → (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M)) :=
  ⟨CompactSurfaceSU2.ofReal_min_le_muH hι hbd h₁ h₂ h hf hc, fun hl1 =>
    CompactSurfaceSU2.eight_le_muH hι hbd hl1 h₁ h₂ h hf hc⟩

#print axioms LeftInvariantSU2.SU2.exists_forall_inner_eq
#print axioms SU2Filling.eight_le_muH_range_of_great_circle
#print axioms SU2Filling.eight_le_muH_of_orientable_surface
#print axioms SU2Filling.eight_le_muH_range_of_mem_squares
#print axioms SU2Filling.eight_le_muH_of_isometricFilling
#print axioms SU2Filling.eight_le_muH_range_euler
#print axioms SU2Filling.isometry_eulerLoop_pi_div_two_iff
#print axioms SU2AreaBound.ofReal_le_muH_range
#print axioms SU2AreaBound.ofReal_min_le_muH_range_squash
#print axioms SU2AreaBound.ofReal_min_le_muH_range_euler
#print axioms SU2AreaBound.ofReal_min_le_muH_of_orientable_surface
#print axioms SU2AreaBound.eight_le_muH_of_orientable_surface
#print axioms SU2AreaBound.exists_unit_speed_loop_with_shortcuts
#print axioms CompactSurfaceSU2.eight_le_muH_of_great_circle
#print axioms CompactSurfaceSU2.ofReal_min_le_muH
#print axioms CompactSurfaceSU2.eight_le_muH

/-! ### Every filling inside `SU(2)` crosses gimbal lock

`SU2Filling.euler α β γ` is the unit quaternion `exp (α k / 2) exp (β j / 2) exp (γ k / 2)` with
Euler angles `α, β, γ`. The metric `A` plays no role here. -/

open LeftInvariantSU2 LeftInvariantSU2.SU2 in
/-- **What gimbal lock is:** the Euler map is injective near `(α, β, γ)` exactly when
`sin β ≠ 0`. -/
example {A : V3 ≃L[ℝ] V3} {α β γ : ℝ} :
    (∃ U ∈ nhds (α, β, γ), InjOn (fun a : ℝ × ℝ × ℝ =>
      (SU2Filling.euler a.1 a.2.1 a.2.2 : SU2 A)) U) ↔ Real.sin β ≠ 0 :=
  GimbalLock.exists_injOn_iff

open LeftInvariantSU2 LeftInvariantSU2.SU2 in
open scoped Quaternion in
/-- **Every value of `β` occurs, any genus:** if a space `S` has a circle `ι` that is not a retract
of `S`, for example the boundary of a compact surface, then every continuous `f : S → SU(2)` that
takes `ι` to a great circle takes every value of `β` in `[0, π]`. For `β = 0` and `β = π` this says
that `f(S)` meets both circles where the Euler angles degenerate. -/
example {A : V3 ≃L[ℝ] V3} {S : Type*} [TopologicalSpace S] {e₁ e₂ : ℍ} {f : S → SU2 A}
    (hf : Continuous f) (ι : Circle2Pi → S)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    ∀ β ∈ Icc 0 Real.pi, ∃ s α γ, f s = SU2Filling.euler α β γ :=
  fun _ hβ => GimbalLock.exists_eq_euler_of_mem_Icc hf hbd hr hβ

open LeftInvariantSU2 LeftInvariantSU2.SU2 in
/-- **Riemannian surfaces of every genus:** `M` is a compact `C¹` surface, orientable or not,
whose boundary is an isometric image of the circle, and `f : M → SU(2)` is continuous with the loop
`α ↦ (α, β₀, 0)` as boundary values. Then `f(M)` meets both circles `β = 0` and `β = π`. So no
Euler chart covers `f(M)`: it does not lie in the image of an open set `U` of angles on which the
Euler map is injective. Other axes, given by `p` and `q`, do not help. -/
example [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M]
    (ι : Circle2Pi → M) (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι)
    {A : V3 ≃L[ℝ] V3} {β₀ : ℝ} {f : M → SU2 A} (hf : Continuous f)
    (hc : ∀ t : ℝ, f (ι (t : Circle2Pi)) = SU2Filling.euler (2 * t) β₀ 0) :
    ((∃ s α γ, f s = SU2Filling.euler α 0 γ) ∧ ∃ s α γ, f s = SU2Filling.euler α Real.pi γ) ∧
      ∀ (p q : SU2 A) (U : Set (ℝ × ℝ × ℝ)), IsOpen U →
        InjOn (fun a : ℝ × ℝ × ℝ => (SU2Filling.euler a.1 a.2.1 a.2.2 : SU2 A)) U →
          ¬ range f ⊆ (fun a : ℝ × ℝ × ℝ => p * SU2Filling.euler a.1 a.2.1 a.2.2 * q) '' U :=
  ⟨CompactSurfaceSU2.crosses_gimbal_lock hι hbd hf hc, fun p q _ hU hinj =>
    CompactSurfaceSU2.not_range_subset_image_euler hι hbd hf hc p q hU hinj⟩

#print axioms GimbalLock.exists_injOn_iff
#print axioms GimbalLock.injective_fderiv_euler_iff
#print axioms GimbalLock.exists_eq_euler_of_mem_Icc
#print axioms GimbalLock.crosses_gimbal_lock_of_mem_squares
#print axioms GimbalLock.crosses_gimbal_lock_of_orientable_surface
#print axioms GimbalLock.not_range_subset_image_euler_of_orientable_surface
#print axioms CompactSurfaceSU2.crosses_gimbal_lock
#print axioms CompactSurfaceSU2.not_range_subset_image_euler
#print axioms GimbalLock.exists_eq_greatCircle
#print axioms GimbalLock.linking_eulerLoop
#print axioms GimbalLock.exists_apply_eq_zero_of_odd_linking
#print axioms GimbalLock.exists_apply_eq_zero_of_linking_ne_zero

/-! ### CAT(1) fillings, every genus -/

open GromovFillingArea.CatOneFilling in
/-- `IsGeod p γ a`: a shortest path from `p`, parametrized by arc length on `[0, a]`. -/
example (p : M) (γ : ℝ → M) (a : ℝ) : IsGeod p γ a ↔
    γ 0 = p ∧ ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a, dist (γ s) (γ t) = |s - t| :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

open GromovFillingArea.CatOneFilling in
/-- What `CatOneAt p` means: points at distance less than `π` are joined to `p` by a shortest path,
and in triangles of perimeter less than `2 π` the comparison angle at `p` on the unit sphere does
not grow when the other two corners move towards `p`. -/
example (p : M) : CatOneAt p ↔
    (∀ x, dist p x < Real.pi → ∃ γ : ℝ → M, IsGeod p γ (dist p x) ∧
      γ (dist p x) = x) ∧
    ∀ γ η : ℝ → M, ∀ a b : ℝ, IsGeod p γ a → IsGeod p η b →
      a < Real.pi → b < Real.pi → a + b + dist (γ a) (η b) < 2 * Real.pi →
      ∀ s ∈ Ioc 0 a, ∀ t ∈ Ioc 0 b,
        (Real.cos (dist (γ a) (η b)) - Real.cos a * Real.cos b) / (Real.sin a * Real.sin b) ≤
        (Real.cos (dist (γ s) (η t)) - Real.cos s * Real.cos t) / (Real.sin s * Real.sin t) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

open GromovFillingArea.CatOneFilling in
/-- **Sharp bound for CAT(1) fillings, any genus:** if the CAT(1) condition holds for triangles
with a corner at one rim point, then `8 ≤ μH[2](M)`. -/
example (F : IsometricFilling M)
    (hp : CatOneAt (F.ι ((0 : ℝ) : Circle2Pi))) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  eight_le_muH_of_catOne F hp

#print axioms GromovFillingArea.CatOneFilling.eight_le_muH_of_catOne

/-! ### Short loops: from small triangles to large ones -/

open GromovFillingArea.CatOneFilling in
/-- `LocallyCatOne`: near every point, short triangles satisfy the CAT(1) comparison. -/
example (X : Type*) [MetricSpace X] : GromovFillingArea.ShortLoop.LocallyCatOne X ↔
    ∀ q : X, ∃ r > 0, ∀ x ∈ ball q r, ∀ (γ η : ℝ → X) (a b : ℝ), IsGeod x γ a →
      IsGeod x η b → a ≤ r → b ≤ r → ∀ s ∈ Ioc 0 a, ∀ t ∈ Ioc 0 b,
        compCos γ η a b ≤ compCos γ η s t := Iff.rfl

/-- `Geodesic`: every two points are joined by a shortest path. -/
example (X : Type*) [MetricSpace X] : GromovFillingArea.ShortLoop.Geodesic X ↔
    ∀ x y : X, ∃ γ, GromovFillingArea.CatOneFilling.IsGeod x γ (dist x y) ∧ γ (dist x y) = y :=
  forall₂_congr fun _ _ => exists_congr fun _ =>
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2, dist_nonneg⟩⟩

/-- **Local to global:** a compact geodesic space that is locally CAT(1) is CAT(1) at every point,
or contains an isometric circle shorter than `2 π`. -/
example {X : Type*} [MetricSpace X] [CompactSpace X]
    (geo : GromovFillingArea.ShortLoop.Geodesic X)
    (hloc : GromovFillingArea.ShortLoop.LocallyCatOne X) :
    (∀ p : X, GromovFillingArea.CatOneFilling.CatOneAt p) ∨
      ∃ ℓ ∈ Ioo 0 (2 * Real.pi), ∃ e : AddCircle ℓ → X, Isometry e :=
  GromovFillingArea.ShortLoop.catOneAt_or_circle geo hloc

/-- **Curvature at most `1` and no short loops, any genus.** `hGB` is an assumption, not proved
here: a contractible isometric circle shorter than `2 π` bounds a region `D` on which some function
`K ≤ 1` (the curvature) has integral at least `2 π`. For surfaces this is the disk theorem together
with Gauss-Bonnet. -/
example (F : IsometricFilling M) (geo : GromovFillingArea.ShortLoop.Geodesic M)
    (hloc : GromovFillingArea.ShortLoop.LocallyCatOne M)
    (hloop : ∀ ℓ ∈ Ioo 0 (2 * Real.pi), ∀ (e : AddCircle ℓ → M) (he : Isometry e),
      ContinuousMap.Nullhomotopic ⟨e, he.continuous⟩)
    (hGB : ∀ ℓ ∈ Ioo 0 (2 * Real.pi), ∀ (e : AddCircle ℓ → M) (he : Isometry e),
      ContinuousMap.Nullhomotopic ⟨e, he.continuous⟩ →
      ∃ (D : Set M) (K : M → ℝ), MeasurableSet D ∧ frontier D ⊆ range e ∧
        IntegrableOn K D (ENNReal.ofReal (Real.pi / 4) • μH[2]) ∧
        (∀ᵐ x ∂((ENNReal.ofReal (Real.pi / 4) • μH[2]).restrict D), K x ≤ 1) ∧
        2 * Real.pi ≤ ∫ x in D, K x ∂(ENNReal.ofReal (Real.pi / 4) • μH[2])) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  GromovFillingArea.ShortLoop.eight_le_muH_of_locallyCatOne F geo hloc hloop hGB

#print axioms GromovFillingArea.ShortLoop.catOneAt_or_circle
#print axioms GromovFillingArea.ShortLoop.eight_le_muH_of_locallyCatOne

/-! ### Gauss-Bonnet for triangulated surfaces, and Girard's theorem -/

/-- **Gauss-Bonnet for a triangulated surface with boundary**, for any angles `ang f v`. `faces` are
three-element sets of vertices; every edge lies in at most two of them, and every boundary vertex on
exactly two boundary edges (edges in exactly one face). -/
example {V : Type*} [DecidableEq V] (K : GromovFillingArea.Triangulated.Triangulation V)
    (ang : Finset V → V → ℝ) :
    ∑ f ∈ K.faces, (∑ v ∈ f, ang f v - Real.pi) +
      ∑ v ∈ K.verts, ((if v ∈ K.bdryVerts then Real.pi else 2 * Real.pi) -
        ∑ f ∈ K.faces.filter (v ∈ ·), ang f v) =
    2 * Real.pi * ((K.verts.card - K.edges.card + K.faces.card : ℤ) : ℝ) :=
  K.gaussBonnet ang

open GromovFillingArea.Girard in
/-- **Girard's theorem:** the area of the spherical triangle with corners `x, y, z` is its angle
excess, in units where the whole sphere has area `4 π`. -/
example {x y z : Hemisphere.E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hd : 0 < inner ℝ x (cr y z)) :
    (μH[2] : Measure Hemisphere.E3).real (tri x y z) =
      (μH[2] : Measure Hemisphere.E3).real (sphere 0 1) / (4 * Real.pi) *
        (corner x y z + corner y z x + corner z x y - Real.pi) := by
  rw [girard hx hy hz hd, sph, measureReal_restrict_apply_univ]

open GromovFillingArea.Girard in
/-- **A disk glued from spherical triangles** with total angle at least `2 π` at interior vertices
and at least `π` at boundary vertices has at least the area of the hemisphere. -/
example {V : Type*} [DecidableEq V] (D : SphericalDisk M V) : (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) :=
  D.eight_le

#print axioms GromovFillingArea.Triangulated.Triangulation.gaussBonnet
#print axioms GromovFillingArea.Girard.girard
#print axioms GromovFillingArea.Girard.SphericalDisk.eight_le
#print axioms GromovFillingArea.Girard.octDisk
#print axioms GromovFillingArea.Girard.eight_le_muH_of_triangulated

/-! ### Vertex angles from the curvature condition -/

open GromovFillingArea GromovFillingArea.Girard GromovFillingArea.ShortLoop in
/-- **Interior vertices.** `n` spherical sectors with angles `θ i` close up around `v` and fill a
neighbourhood of it. If small triangles satisfy the CAT(1) condition, the total angle is at least
`2 π`. -/
example {M : Type*} [MetricSpace M] {v : M} {n : ℕ} {θ : ℕ → ℝ} {δ r : ℝ} {C : ℝ → ℝ → M}
    (F : ClosedFan v n θ δ C) (hl : LocCat M r) (hr : 0 < r) (hr1 : r ≤ 1) (geo : Geodesic M) :
    2 * Real.pi ≤ ∑ i ∈ Finset.range n, θ i :=
  F.two_pi_le hl hr hr1 geo

open GromovFillingArea GromovFillingArea.Girard GromovFillingArea.ShortLoop in
/-- **Boundary vertices.** If the two outer rays form a shortest path, the total angle is at least
`π`. -/
example {M : Type*} [MetricSpace M] {v : M} {n : ℕ} {θ : ℕ → ℝ} {δ r ε : ℝ} {C : ℝ → ℝ → M}
    (F : Fan v n θ δ C) (hn : 0 < n) (hl : LocCat M r) (hr : 0 < r) (hε : 0 < ε)
    (h : ∀ s ∈ Set.Ioc 0 ε, ∀ t ∈ Set.Ioc 0 ε,
      dist (C s 0) (C t (∑ i ∈ Finset.range n, θ i)) = s + t) :
    Real.pi ≤ ∑ i ∈ Finset.range n, θ i :=
  F.pi_le hn hl hr hε h

#print axioms GromovFillingArea.Girard.ClosedFan.two_pi_le
#print axioms GromovFillingArea.Girard.Fan.pi_le
#print axioms GromovFillingArea.Girard.closedFan_pole
#print axioms GromovFillingArea.Girard.DiskAlong.eight_le
#print axioms GromovFillingArea.Girard.eight_le_muH_of_disks

/-- **Rims with shortcuts of size `ε`, every genus, any metric:** `ι` is an injective curve in `M`
whose distances fall short of the circle's by at most `ε`. If the rim is not a retract of `M`, then
`(π - 2 ε)² / 2 ≤ μH[2](M)`. -/
example {ι : Circle2Pi → M} (hinj : Function.Injective ι) {ε : ℝ} (hε : 0 ≤ ε)
    (hε' : ε < Real.pi / 2) (hup : ∀ a b, dist (ι a) (ι b) ≤ dist a b)
    (hlo : ∀ a b, dist a b - ε ≤ dist (ι a) (ι b))
    (hr : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ y, r (ι y) = y) :
    ENNReal.ofReal ((Real.pi - 2 * ε) ^ 2 / 2) ≤ μH[2] (univ : Set M) :=
  MetricStructures.rim_defect_bound hinj hε hε' hup hlo hr

#print axioms MetricStructures.rim_defect_bound
#print axioms MetricStructures.eight_le_sq_mul_muH_of_sphere_map
#print axioms MetricStructures.mem_range_of_segments
#print axioms MetricStructures.sum_volume_le_muH

/-! ### `δ`-Lipschitz fillings -/

/-- **The relaxed problem is exactly as hard as Gromov's.** Allow the rim shortcuts by a factor
`δ ∈ (0, 1]`. Then the conjecture is equivalent to the bound `8 δ²`, for each single `δ`. -/
example {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    GromovFillingAreaConjecture ↔
      ∀ (N : Type) [MetricSpace N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
        (ι : Circle2Pi → N), DeltaLipschitzFilling.IsDeltaFilling δ ι →
        ENNReal.ofReal (δ ^ 2) * 8 ≤ μH[2] (univ : Set N) :=
  DeltaLipschitzFilling.conjecture_iff hδ hδ1

/-- **Every `δ`-Lipschitz filling, any compact metric space:** `δ² π² / 2 ≤ μH[2](M)`. -/
example {ι : Circle2Pi → M} {δ : ℝ} (hδ : 0 < δ) (hup : ∀ a b, dist (ι a) (ι b) ≤ dist a b)
    (hlo : ∀ a b, δ * dist a b ≤ dist (ι a) (ι b))
    (hr : ¬ ∃ r : M → Circle2Pi, Continuous r ∧ ∀ y, r (ι y) = y) :
    ENNReal.ofReal (δ ^ 2 * (Real.pi ^ 2 / 2)) ≤ μH[2] (univ : Set M) :=
  DeltaLipschitzFilling.pi_sq_div_two_le hδ ⟨hup, hlo, hr⟩

section DeltaSurface

variable [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M]

/-- **Compact orientable surfaces with a `δ`-Lipschitz rim, any genus:** `6.0289 δ² ≤ area`. -/
example (hor : SurfaceOrientation.IsOrientable M) {ι : Circle2Pi → M} {δ : ℝ} (hδ : 0 < δ)
    (hup : ∀ a b, dist (ι a) (ι b) ≤ dist a b) (hlo : ∀ a b, δ * dist a b ≤ dist (ι a) (ι b))
    (hbd : (𝓡∂ 2).boundary M = range ι) :
    ENNReal.ofReal (δ ^ 2 * 6.0289) ≤ RiemannianArea.riemannianArea M :=
  DeltaSurfaceBound.riemannianArea_ge hor hδ hup hlo hbd

/-- **Every compact surface with a `δ`-Lipschitz rim**, orientable or not: `π³/6 δ² ≤ area`. -/
example {ι : Circle2Pi → M} {δ : ℝ} (hδ : 0 < δ)
    (hup : ∀ a b, dist (ι a) (ι b) ≤ dist a b) (hlo : ∀ a b, δ * dist a b ≤ dist (ι a) (ι b))
    (hbd : (𝓡∂ 2).boundary M = range ι) :
    ENNReal.ofReal (δ ^ 2 * (Real.pi ^ 3 / 6)) ≤ RiemannianArea.riemannianArea M :=
  DeltaSurfaceBound.riemannianArea_ge_pi_cube hδ hup hlo hbd

end DeltaSurface

/-- **Filling the rim of a spherical cap, any genus.** If the rim points of a compact oriented
surface are at least as far apart as on the rim of the cap of radius `ρ`, its area is at least the
area `2π (1 - cos ρ)` of the cap, minus `(47 / 64) π sin⁶ ρ`. -/
example {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] {ι : Circle2Pi → M} {ρ : ℝ}
    (hor : SurfaceOrientation.IsOrientable M) (h0 : 0 < ρ) (h1 : ρ ≤ Real.pi / 2)
    (hle : ∀ a b, dist (ι a) (ι b) ≤ dist a b)
    (hcap : ∀ a b, 2 * Real.arcsin (Real.sin ρ * Real.sin (dist a b / 2)) ≤ dist (ι a) (ι b))
    (hbd : (𝓡∂ 2).boundary M = range ι) :
    ENNReal.ofReal (2 * Real.pi * (1 - Real.cos ρ) - 47 / 64 * Real.pi * Real.sin ρ ^ 6) ≤
      RiemannianArea.riemannianArea M :=
  CapFilling.riemannianArea_ge_cap hor h0 h1 ⟨hle, hcap⟩ hbd

#print axioms CapFilling.riemannianArea_ge_cap
#print axioms CapFilling.riemannianArea_ge
#print axioms CapFilling.three_function_bound

/-- **Filling radius, any metric space**: a compact set that contains an isometric circle of length
`2π` and does not retract onto it has a point at distance at least `π / 3` from the circle. -/
example {X : Type*} [MetricSpace X] {c : Circle2Pi → X} (hc : Isometry c) {S : Set X}
    (hS : IsCompact S) (hm : ∀ θ, c θ ∈ S)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r ⟨c θ, hm θ⟩ = θ) :
    ∃ x ∈ S, ∀ θ, Real.pi / 3 ≤ dist x (c θ) :=
  FillingRadius.exists_far_point hc ⟨hS, hm, hr⟩

/-- **Filling radius in normed spaces**: between `π / 3` and `4π / 9`. -/
example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : Circle2Pi → V}
    (hc : Isometry c) : FillingRadius.fillRad c ∈ Icc (Real.pi / 3) (4 * Real.pi / 9) :=
  FillingRadius.fillRad_mem_Icc hc

#print axioms FillingRadius.exists_far_point
#print axioms FillingRadius.fillRad_mem_Icc
#print axioms FillingRadius.fillRad_distCircle
#print axioms IsometricFilling.exists_far_point

/-- **Loops without large shortcuts are expensive to fill, in every metric space.** -/
example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {κ : ℝ} (hκ : 0 < κ)
    {c : Circle2Pi → X} (h : ∀ a b, κ * dist a b ≤ dist (c a) (c b)) :
    ENNReal.ofReal (κ ^ 2 * (Real.pi ^ 2 / 2)) ≤ DehnFunction.fillArea c :=
  DehnFunction.le_fillArea hκ h

#print axioms DehnFunction.le_fillArea
#print axioms DehnFunction.exists_uniform_shortcut
#print axioms DehnFunction.conjecture_iff_fillArea
#print axioms DehnSurface.riemannianArea_ge
#print axioms DeltaSurfaceBound.riemannianArea_ge
#print axioms DeltaSurfaceBound.riemannianArea_ge_pi_cube
#print axioms Petrie21Bound.filling_area_ge_of_map
#print axioms DeltaLipschitzFilling.conjecture_iff
#print axioms DeltaLipschitzFilling.exists_isometricFilling
#print axioms DeltaLipschitzFilling.exists_isDeltaFilling
#print axioms DeltaLipschitzFilling.not_conjecture_of_lt
#print axioms DeltaLipschitzFilling.pi_sq_div_two_le
#print axioms DeltaLipschitzFilling.pi_cube_div_six_le

/-! ### Stability of the hemisphere, every genus

`ProfileClose F ε`: every point has a partner on the round hemisphere with the same distances to
the rim, up to `ε`. -/

example (F : IsometricFilling M) (ε : ℝ) : Stability.ProfileClose F ε ↔
    ∀ p : M, ∃ a : Hemisphere.Hemi, ∀ x : Circle2Pi,
      |dist (F.ι x) p - dist (Hemisphere.ι x) a| ≤ ε := Iff.rfl

/-- **Compact metric fillings:** `2π - 45 ε^(2/3) ≤ μH[2](M)`. -/
example (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε) (h : Stability.ProfileClose F ε) :
    ENNReal.ofReal (2 * Real.pi - 45 * ε ^ (2 / 3 : ℝ)) ≤ μH[2] (univ : Set M) :=
  Stability.metric_stability F hε h

/-- **Riemannian surfaces of any genus:** `Area(M) ≥ 2π - 45 ε^(2/3)`. -/
example [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (F : IsometricFilling M)
    (hbd : (𝓡∂ 2).boundary M = range F.ι) {ε : ℝ} (hε : 0 ≤ ε)
    (h : Stability.ProfileClose F ε) :
    ENNReal.ofReal (4 / Real.pi * (2 * Real.pi - 45 * ε ^ (2 / 3 : ℝ))) ≤
      μH[2] (univ : Set M) :=
  Stability.riemannian_stability F hbd hε h

/-- **Better exponent, compact metric fillings:** `2π - 31 ε^(4/5) ≤ μH[2](M)`. -/
example (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε) (h : Stability.ProfileClose F ε) :
    ENNReal.ofReal (2 * Real.pi - 31 * ε ^ (4 / 5 : ℝ)) ≤ μH[2] (univ : Set M) :=
  Stability.metric_stability_four_fifths F hε h

/-- **Better exponent, Riemannian surfaces of any genus:** `Area(M) ≥ 2π - 31 ε^(4/5)`. -/
example [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (F : IsometricFilling M)
    (hbd : (𝓡∂ 2).boundary M = range F.ι) {ε : ℝ} (hε : 0 ≤ ε)
    (h : Stability.ProfileClose F ε) :
    ENNReal.ofReal (4 / Real.pi * (2 * Real.pi - 31 * ε ^ (4 / 5 : ℝ))) ≤
      μH[2] (univ : Set M) :=
  Stability.riemannian_stability_four_fifths F hbd hε h

/-- **Small `ε`, compact metric fillings:** `2π - 11.2 ε^(4/5) - 24 ε^(9/10) ≤ μH[2](M)`. -/
example (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 100000)
    (h : Stability.ProfileClose F ε) :
    ENNReal.ofReal (2 * Real.pi - 11.2 * ε ^ (4 / 5 : ℝ) - 24 * ε ^ (9 / 10 : ℝ)) ≤
      μH[2] (univ : Set M) :=
  Stability.metric_stability_small F hε hε1 h

/-- **Two terms, every `ε`:** `2π - 11.2 ε^(4/5) - 63 ε^(9/10) ≤ μH[2](M)`. -/
example (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε) (h : Stability.ProfileClose F ε) :
    ENNReal.ofReal (2 * Real.pi - 11.2 * ε ^ (4 / 5 : ℝ) - 63 * ε ^ (9 / 10 : ℝ)) ≤
      μH[2] (univ : Set M) :=
  Stability.metric_stability_two_terms F hε h

/-- **Small `ε`, Riemannian surfaces of any genus:**
`Area(M) ≥ 2π - 11.2 ε^(4/5) - 24 ε^(9/10)`. -/
example [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (F : IsometricFilling M)
    (hbd : (𝓡∂ 2).boundary M = range F.ι) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 100000)
    (h : Stability.ProfileClose F ε) :
    ENNReal.ofReal (4 / Real.pi *
      (2 * Real.pi - 11.2 * ε ^ (4 / 5 : ℝ) - 24 * ε ^ (9 / 10 : ℝ))) ≤
      μH[2] (univ : Set M) :=
  Stability.riemannian_stability_small F hbd hε hε1 h

/-- **Cuts that depend on the level, compact metric fillings:**
`2π - 10.1 ε^(4/5) - 72 ε ≤ μH[2](M)`. -/
example (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 100000)
    (h : Stability.ProfileClose F ε) :
    ENNReal.ofReal (2 * Real.pi - 10.1 * ε ^ (4 / 5 : ℝ) - 72 * ε) ≤ μH[2] (univ : Set M) :=
  Stability.metric_stability_level F hε hε1 h

/-- **Two terms, every `ε`:** `2π - 10.1 ε^(4/5) - 209 ε ≤ μH[2](M)`. -/
example (F : IsometricFilling M) {ε : ℝ} (hε : 0 ≤ ε) (h : Stability.ProfileClose F ε) :
    ENNReal.ofReal (2 * Real.pi - 10.1 * ε ^ (4 / 5 : ℝ) - 209 * ε) ≤ μH[2] (univ : Set M) :=
  Stability.metric_stability_level_all F hε h

/-- **Cuts that depend on the level, Riemannian surfaces of any genus:**
`Area(M) ≥ 2π - 10.1 ε^(4/5) - 72 ε`. -/
example [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
    [IsRiemannianManifold (𝓡∂ 2) M] (F : IsometricFilling M)
    (hbd : (𝓡∂ 2).boundary M = range F.ι) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 100000)
    (h : Stability.ProfileClose F ε) :
    ENNReal.ofReal (4 / Real.pi * (2 * Real.pi - 10.1 * ε ^ (4 / 5 : ℝ) - 72 * ε)) ≤
      μH[2] (univ : Set M) :=
  Stability.riemannian_stability_level F hbd hε hε1 h

#print axioms Stability.metric_stability
#print axioms Stability.metric_stability_four_fifths
#print axioms Stability.riemannian_stability_four_fifths
#print axioms Stability.metric_stability_small
#print axioms Stability.metric_stability_two_terms
#print axioms Stability.riemannian_stability_small
#print axioms Stability.metric_stability_level
#print axioms Stability.metric_stability_level_all
#print axioms Stability.riemannian_stability_level
#print axioms Stability.riemannian_stability
#print axioms Stability.riemannian_of_exact_profiles
#print axioms Stability.profileClose_hemisphere

/-! ### Yau's first eigenvalue conjecture (side study, not about fillings)

Yau conjectured that a closed embedded minimal surface in the round `S³` has first eigenvalue `2`.
The theorems below settle single families, not the conjecture. First, what the terms mean, for a
doubly `2π`-periodic map `X : Fin 4 → ℝ → ℝ → ℝ` into `ℝ⁴`. Each line fails if a definition in
`GromovFillingArea/YauClifford.lean` changes. -/

section Yau

open Yau Function Real

variable (X : Fin 4 → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ)

/-- Partial derivatives. -/
example : px f x y = deriv (fun s => f s y) x ∧ py f x y = deriv (fun t => f x t) y := ⟨rfl, rfl⟩

/-- The induced metric `E, F, G` and its area element. -/
example : gE X x y = ∑ i, px (X i) x y ^ 2 ∧ gF X x y = ∑ i, px (X i) x y * py (X i) x y ∧
    gG X x y = ∑ i, py (X i) x y ^ 2 ∧
    areaDensity X x y = √(gE X x y * gG X x y - gF X x y ^ 2) := ⟨rfl, rfl, rfl, rfl⟩

/-- Mass `∫ f²` and Dirichlet energy `∫ |∇f|²`, both with respect to area. -/
example : mass X f =
      (∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, f x y ^ 2 * areaDensity X x y) ∧
    energy X f = ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π,
      (gG X x y * px f x y ^ 2 - 2 * gF X x y * (px f x y * py f x y) + gE X x y * py f x y ^ 2) /
        areaDensity X x y ^ 2 * areaDensity X x y := ⟨rfl, rfl⟩

/-- Test functions: `C¹`, doubly periodic, integral zero. -/
example : IsTest X f ↔ ContDiff ℝ 1 (uncurry f) ∧ (∀ x y, f (x + 2 * π) y = f x y) ∧
    (∀ x y, f x (y + 2 * π) = f x y) ∧
    ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, f x y * areaDensity X x y = 0 :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- The first eigenvalue is the minimum of energy over mass among test functions. -/
example (c : ℝ) : IsFirstEigenvalue X c ↔ (∀ f, IsTest X f → c * mass X f ≤ energy X f) ∧
    ∃ f, IsTest X f ∧ 0 < mass X f ∧ energy X f = c * mass X f := Iff.rfl

/-- The Laplace–Beltrami operator. -/
example : laplacian X f x y =
    (deriv (fun s => (gG X s y * px f s y - gF X s y * py f s y) / areaDensity X s y) x +
      deriv (fun t => (gE X x t * py f x t - gF X x t * px f x t) / areaDensity X x t) y) /
        areaDensity X x y := rfl

/-- Minimality in `S³`: on the unit sphere, immersed, and `Δ X = -2 X` (Takahashi's criterion). -/
example : IsMinimalInSphere X ↔ (∀ x y, ∑ i, X i x y ^ 2 = 1) ∧ (∀ x y, 0 < areaDensity X x y) ∧
    ∀ i x y, laplacian X (X i) x y = -2 * X i x y := Iff.rfl

/-- **The Clifford torus has first eigenvalue exactly `2`**, as Yau's conjecture says. -/
example : IsFirstEigenvalue ![fun x _ => cos x / √2, fun x _ => sin x / √2,
    fun _ y => cos y / √2, fun _ y => sin y / √2] 2 :=
  clifford_isFirstEigenvalue

/-- **Embeddedness is needed in Yau's conjecture.** For all `m > k ≥ 1` Lawson's torus `τ(m, k)` is
minimal in `S³`, takes the same value at `(0, 0)` and `(π / m, π)`, and its first eigenvalue is
not `2`. -/
example {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m) (T : Fin 4 → ℝ → ℝ → ℝ)
    (hT : T = ![fun x y => cos (m * x) * cos y, fun x y => sin (m * x) * cos y,
      fun x y => cos (k * x) * sin y, fun x y => sin (k * x) * sin y]) :
    IsMinimalInSphere T ∧ (∀ i, T i 0 0 = T i (π / m) π) ∧ ¬ IsFirstEigenvalue T 2 := by
  subst hT
  exact yau_needs_embeddedness hk hkm

end Yau

#print axioms Yau.clifford_isFirstEigenvalue
#print axioms Yau.yau_needs_embeddedness

/-! ### Isospectral fillings: a method ceiling

These two results limit a method. Neither gives a lower bound for the area of a filling. -/

section Isospectral

open IsospectralFilling

/-- **The Steklov spectrum alone gives no lower bound for the area.** For every `ε > 0` the unit
disk has a smooth conformal metric `w |dz|²` with the boundary length element `dθ` and the Steklov
min-max values of the round hemisphere, and area below `ε`. The min-max values are taken over `C¹`
functions; that they are the eigenvalues of the Dirichlet-to-Neumann operator is not proved.
Nothing is claimed about boundary distances, so this does not contradict the conjecture. -/
example {ε : ℝ} (hε : 0 < ε) : ∃ w : ℂ → ℝ, ContDiff ℝ ⊤ w ∧ (∀ z, 0 < w z) ∧
    (∀ z, ‖z‖ = 1 → w z = 1) ∧
    (∀ k, steklovMinMax w k = steklovMinMax (fun z => SphericalFilling.factor z ^ 2) k) ∧
    ∫ z in ball (0 : ℂ) 1, w z < ε :=
  steklov_ceiling hε

/-- The Euler number in the next statement is a count of permutation cycles. -/
example (L : List (Equiv.Perm (Fin 7))) :
    Fano.coverEuler L = 7 * (1 - L.length) + (L.map Fano.numCycles).sum := rfl

/-- Equivalence of the two covers over the base: a relabelling of the sheets. -/
example (T : List Fano.Collineation) : Fano.Equivalent T ↔
    ∃ e : Equiv.Perm (Fin 7), ∀ s ∈ T, ∀ x, e (Fano.onPoints s x) = Fano.onLines s (e x) :=
  Iff.rfl

/-- **Monodromy of Sunada pairs in every genus `n`:** `n + 3` involutive collineations of the Fano
plane whose product is one `7`-cycle on points and on lines, with the Riemann-Hurwitz number
`1 - 2 n` for both covers, which are not equivalent over the base. This is a statement about
permutations. No surface, metric or spectrum is constructed, and it is not proved that the
surfaces are not isometric. -/
example (n : ℕ) : ∃ T : List Fano.Collineation, T.length = n + 3 ∧
    (∀ s ∈ T, s * s = 1 ∧ s ≠ 1) ∧
    Fano.numCycles (Fano.onPoints T.prod) = 1 ∧ Fano.numCycles (Fano.onLines T.prod) = 1 ∧
    Fano.coverEuler (T.map Fano.onPoints) = 1 - 2 * n ∧
    Fano.coverEuler (T.map Fano.onLines) = 1 - 2 * n ∧ ¬ Fano.Equivalent T :=
  Fano.exists_sunada_tuple n

end Isospectral

#print axioms IsospectralFilling.steklov_ceiling
#print axioms IsospectralFilling.Fano.exists_sunada_tuple

/-! ### Further milestones (statements printed by `#check`, audited by `#print axioms`) -/

#check @gromov_lipschitz_sixteen_pi_sq_div_27
#check @disk_filling_area_ge_pi_sq_div_two
#check @IsodiametricPlane.planarIsodiametricInequality
#check @PuCrofton.conformal_hemisphere_area_ge_two_pi
#check @PuCrofton.conformal_hemisphere_rigidity
#check @FourierJordan.clz_hausdorff_bound
#check @IvanovDisk.RiemannianDisk.two_pi_le_area
-- Conditional form, with `CyclicFamily` as a hypothesis; (4b) discharges it for Riemannian disks.
#check @IvanovPolarDisk.two_pi_le_area
#check @FinslerAreaComparison.busemannArea_ge
#check @FinslerAreaComparison.massArea_ge
#check @RiemannianCell.abs_polyArea_le_area

#print axioms gromov_lipschitz_sixteen_pi_sq_div_27
#print axioms disk_filling_area_ge_pi_sq_div_two
#print axioms IsodiametricPlane.planarIsodiametricInequality
#print axioms PuCrofton.conformal_hemisphere_area_ge_two_pi
#print axioms PuCrofton.conformal_hemisphere_rigidity
#print axioms FourierJordan.clz_hausdorff_bound
#print axioms IvanovPolarDisk.two_pi_le_area
#print axioms FinslerAreaComparison.busemannArea_ge
#print axioms FinslerAreaComparison.massArea_ge
#print axioms RiemannianCell.abs_polyArea_le_area
