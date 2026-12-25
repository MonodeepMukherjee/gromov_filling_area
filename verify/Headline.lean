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
import GromovFillingArea.IvanovGeodesicFan
import GromovFillingArea.IvanovHemisphere
import GromovFillingArea.IvanovShortestPaths
import GromovFillingArea.IvanovDiskBoundary
import GromovFillingArea.FinslerPLFilling
import GromovFillingArea.SquareHemisphere
import GromovFillingArea.CalibrationGapN7
import GromovFillingArea.CrossPolytopeFloor
import GromovFillingArea.CrossPolytopeTargets
import GromovFillingArea.TorusBound
import GromovFillingArea.PlanarSantalo
import GromovFillingArea.RiemannianCellPrice
import GromovFillingArea.RhombusDisk
import GromovFillingArea.RandersBusemannCollapse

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
Lipschitz functions `f n i` take circle-distance boundary values and at a.e. point `z` admit a
`GeodesicFan`, then the area `∫ det A · (1 - r)` is at least `2π`.

The fan is a hypothesis, not proved. It consists of a path from `z` to each of `n` equally spaced
boundary points `pᵢ`, in the closed disk, with initial velocity `vᵢ` of length `‖A(z) vᵢ‖ = 1`,
along which `f n i` drops at unit rate. Paths with `vᵢ ≠ vⱼ` meet only at `z`, and `f n i` has
dual norm at most one at `z`. -/
example (A : ℂ → (ℂ ≃L[ℝ] ℂ))
    (hA : ∀ᵐ x ∂(volume.restrict IvanovPolar.box),
      IvanovFrameOrder.IsPositive (A (IvanovPolarChart.chart x) : ℂ →L[ℝ] ℂ))
    {K : NNReal} (f : ℕ → ℕ → ℂ → ℝ)
    (hL : ∀ n, 2 ≤ n → ∀ i ≤ n, LipschitzWith K (f n i))
    (hb : ∀ n, 2 ≤ n → ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * Real.pi),
      f n i (Complex.exp (θ * Complex.I)) =
        IvanovPeriodic.cdist (θ - i * (2 * Real.pi / n)))
    (hfn : ∀ n, 2 ≤ n → f n n = f n 0)
    (hfan : ∀ n, 2 ≤ n → ∀ᵐ x ∂(volume.restrict IvanovPolar.box), x.2 ∈ Ioo (0 : ℝ) 1 →
      Nonempty (IvanovGeodesicFan.GeodesicFan n (A (IvanovPolarChart.chart x)) (f n)
        (IvanovPolarChart.chart x)))
    (hρ : IntegrableOn (fun x : ℝ × ℝ =>
      IvanovCyclicAssembly.detC (A (IvanovPolarChart.chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2))
      IvanovPolar.box) :
    2 * Real.pi ≤ ∫ x in IvanovPolar.box,
      IvanovCyclicAssembly.detC (A (IvanovPolarChart.chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2) :=
  IvanovGeodesicFan.two_pi_le_area_of_geodesics A hA f hL hb hfn hfan hρ

/-- **The hypotheses of (4) can all hold at once, and its bound can be an equality.** The example
is the round hemisphere in the stereographic chart: `A z` is multiplication by `2 / (1 + |z|²)`,
`f n i` is the great-circle distance to `pᵢ` (`IvanovHemisphere.distTo_eq_dist`), and the paths
are great-circle arcs. -/
example : ∃ (A : ℂ → (ℂ ≃L[ℝ] ℂ)) (K : NNReal) (f : ℕ → ℕ → ℂ → ℝ),
    (∀ᵐ x ∂(volume.restrict IvanovPolar.box),
      IvanovFrameOrder.IsPositive (A (IvanovPolarChart.chart x) : ℂ →L[ℝ] ℂ)) ∧
    (∀ n, 2 ≤ n → ∀ i ≤ n, LipschitzWith K (f n i)) ∧
    (∀ n, 2 ≤ n → ∀ i ≤ n, ∀ θ ∈ Icc 0 (2 * Real.pi),
      f n i (Complex.exp (θ * Complex.I)) =
        IvanovPeriodic.cdist (θ - i * (2 * Real.pi / n))) ∧
    (∀ n, 2 ≤ n → f n n = f n 0) ∧
    (∀ n, 2 ≤ n → ∀ᵐ x ∂(volume.restrict IvanovPolar.box), x.2 ∈ Ioo (0 : ℝ) 1 →
      Nonempty (IvanovGeodesicFan.GeodesicFan n (A (IvanovPolarChart.chart x)) (f n)
        (IvanovPolarChart.chart x))) ∧
    IntegrableOn (fun x : ℝ × ℝ =>
      IvanovCyclicAssembly.detC (A (IvanovPolarChart.chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2))
      IvanovPolar.box ∧
    ∫ x in IvanovPolar.box,
      IvanovCyclicAssembly.detC (A (IvanovPolarChart.chart x) : ℂ →L[ℝ] ℂ) * (1 - x.2) =
        2 * Real.pi :=
  IvanovHemisphere.two_pi_attained

#print axioms IvanovGeodesicFan.two_pi_le_area_of_geodesics
#print axioms IvanovHemisphere.two_pi_attained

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

/-! ### Further milestones (statements printed by `#check`, audited by `#print axioms`) -/

#check @gromov_lipschitz_sixteen_pi_sq_div_27
#check @disk_filling_area_ge_pi_sq_div_two
#check @IsodiametricPlane.planarIsodiametricInequality
#check @PuCrofton.conformal_hemisphere_area_ge_two_pi
#check @PuCrofton.conformal_hemisphere_rigidity
#check @FourierJordan.clz_hausdorff_bound
#check @IvanovPolarDisk.two_pi_le_area
#check @IvanovShortestPaths.two_pi_le_area
#check @IvanovDiskHausdorff.DiskSpace.eight_le_muH
#check @IvanovDiskBoundary.eight_le_muH_of_diskSpace
#check @IvanovDiskBoundary.eight_le_muH_of_isometricFilling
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
#print axioms IvanovShortestPaths.two_pi_le_area
#print axioms IvanovDiskHausdorff.DiskSpace.eight_le_muH
#print axioms IvanovDiskBoundary.eight_le_muH_of_diskSpace
#print axioms IvanovDiskBoundary.eight_le_muH_of_isometricFilling
#print axioms FinslerAreaComparison.busemannArea_ge
#print axioms FinslerAreaComparison.massArea_ge
#print axioms RiemannianCell.abs_polyArea_le_area
