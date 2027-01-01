<div align="center">

# Gromov's Filling Area Conjecture — in Lean 4

**An LLM prover in a loop with the Lean kernel, applied to a 40-year-old open problem in geometry.**

`1,061 Lean modules` · `515,000+ lines` · `12,200+ theorems` · `0 sorry` · `0 axiom` ·
`1,477 kernel verifications logged` · `57% first-try / 92% within-3 pass rate`

[![CI](https://github.com/MonodeepMukherjee/gromov_filling_area/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/MonodeepMukherjee/gromov_filling_area/actions/workflows/lean_action_ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

![Bound ladder](docs/readme/bound_ladder.png)

</div>

> **In 60 seconds**
> - **What:** an LLM prover (Claude) with the Lean 4 kernel as the only judge, run for four
>   weeks against an open conjecture that has resisted proof for 40 years.
> - **Result:** machine-checked bounds reaching 62% of the sharp constant for *every* filling,
>   82–85% for parametrized fillings, and 100% on the conformal class of the hemisphere. The
>   conjecture itself remains open.
> - **Trust:** every headline theorem is restated in full in [`verify/Headline.lean`](verify/Headline.lean)
>   and `#print axioms`-audited in CI. Its dependencies are only `propext`,
>   `Classical.choice` and `Quot.sound`.
> - **Agent data:** 1,477 logged kernel checks, with a failure taxonomy and repair curves.
>   See [§4](#4-how-the-prover-fails-and-recovers).
> - **Write-up:** [**docs/WRITEUP.md**](docs/WRITEUP.md) covers the engineering, the failure
>   data, the routes I killed and why, and next steps.

## Start here: a 30-minute reading path

You don't need to read 1,061 modules. These files carry the main results, about 2,000 lines in
all:

| # | File | Why read it |
| :-: | :--- | :--- |
| 1 | [`verify/Headline.lean`](verify/Headline.lean) (986 lines) | Every headline theorem restated with all hypotheses visible, plus the `#print axioms` audit. Start here. |
| 2 | [`GromovFillingArea/Basic.lean`](GromovFillingArea/Basic.lean) (68 lines) | The definition of `IsometricFilling`. It has an isometric circle of length 2π and no retraction onto it. The `is_orientable_surface` field accepts any proposition together with its proof, and no bound relies on it, so the bounds hold for every compact metric filling, a *larger* class than Gromov's. [`CompactSurface`](GromovFillingArea/CompactSurface.lean) proves that compact Riemannian surfaces of every genus, orientable or not, belong to it. [`MobiusBandFilling`](GromovFillingArea/MobiusBandFilling.lean) builds a non-orientable example, the flat Möbius band, and [`MobiusBandArea`](GromovFillingArea/MobiusBandArea.lean) shows that its area is π². [`RiemannAreaIntegral`](GromovFillingArea/RiemannAreaIntegral.lean) proves for every C¹ Riemannian surface that π/4 · μH² is the integral of the area density √(det Gram) over charts, and [`ChartIndependentArea`](GromovFillingArea/ChartIndependentArea.lean) that any C¹ charts give the same area. |
| 3 | [`QuarterCircleSquare`](GromovFillingArea/QuarterCircleSquare.lean) → [`DiamondAreaBound`](GromovFillingArea/DiamondAreaBound.lean) | **The universal π²/2.** The distances to two boundary points a quarter-turn apart give a 1-Lipschitz map into the sup-norm plane. The no-retraction property and a Brouwer argument force the image to cover a diamond. Lipschitz maps don't increase μH². |
| 4 | [`NAnchorBound`](GromovFillingArea/NAnchorBound.lean) | **2π²/3.** The same idea with *N* anchor points, combined through Brunn–Minkowski. |
| 5 | [`PuCrofton`](GromovFillingArea/PuCrofton.lean) → [`ConformalHemisphereFilling`](GromovFillingArea/ConformalHemisphereFilling.lean) | **The sharp 2π.** A Crofton formula for great circles proves Pu's inequality, with stability and rigidity, then transfers it to `8 ≤ μH²`. |

Then read [docs/WRITEUP.md](docs/WRITEUP.md) for the engineering side and the failure data.

---

## 1. The problem

> **Conjecture (Gromov, 1983).** Let $M$ be a compact surface with boundary $\partial M = S^1$
> of length $2\pi$. Suppose no boundary shortcut goes through the interior:
> $d_M(x,y) = d_{S^1}(x,y)$ for all $x, y \in \partial M$. Then
> $$\mathrm{Area}(M) \;\ge\; 2\pi,$$
> with equality for the round hemisphere.

So: **is the hemisphere the cheapest way to fill a circle without creating shortcuts?**

| Genus of $M$ | Status |
| :--- | :--- |
| 0 (disk) | True: Pu (1952), as observed by Gromov |
| 1 | True: Bangert, Croke, Ivanov, Katz (2005) |
| ≥ 2 | **Open.** Handles might create cheaper fillings. Nobody has shown they can't. |

The problem connects systolic geometry, minimal surfaces, boundary rigidity, and
$L^\infty$ filling volumes. It is short to state, hard to prove, and has gone 40 years without
a proof. That makes it a good stress test for machine-checked mathematics.

<p align="center">
<img src="visuals/gallery/hemisphere_filling_curvature.png" width="46%">
<img src="visuals/gallery/genus_surfaces_gauss_curvature.png" width="46%">
<br><sub>Left: the extremal filling, a round hemisphere with antipodal boundary points at
distance π. Right: higher-genus candidates. The open question is whether handles can lower the
area.</sub>
</p>

## 2. Approach: neuro-symbolic, with the kernel as the only judge

```mermaid
flowchart LR
    A[Numerics<br/>adversarial metric search,<br/>LP / SDP duals, spectra] -->|conjectured<br/>constants & routes| B[LLM prover<br/>Claude]
    B -->|edit .lean| C[scripts/verify_and_log.py<br/>lake build module]
    C -->|PASS / FAIL + diagnostics| B
    C -->|append| D[(benchmarks/results.jsonl)]
    B -->|decompose| E[small reusable<br/>helper lemmas]
    E --> B
```

1. **Numerics propose.** Python searches look for fillings that beat $2\pi$, compute LP and SDP
   duals, and estimate the constants a proof route can reach. Results are in `benchmarks/`.
2. **The LLM proves.** Claude turns each route into small Lean lemmas. Hard geometry is split
   into reusable pieces such as McShane extensions, coarea, Brunn–Minkowski, Crofton
   formulas, and Fourier–Jacobian estimates.
3. **The kernel decides.** After *every* edit, [`scripts/verify_and_log.py`](scripts/verify_and_log.py)
   builds the module and logs the result. Hard rules from [`CLAUDE.md`](CLAUDE.md): no
   `sorry`, no `admit`, no custom `axiom`. Failures go back to the prover as diagnostics.
4. **Negative results are recorded.** If numerics show a route can't reach $2\pi$, the
   constant and the reason are written down, and the route is dropped.

## 3. Milestones

Bounds are stated in Mathlib's normalization unless noted: 2-dimensional Hausdorff measure
$\mu H^2$, where the conjectured value is $\mu H^2(M) \ge 8$ (equivalent to Riemannian area $2\pi$).

| # | Kernel-checked theorem | Bound | Hypotheses | Lean |
| :-: | :--- | :-: | :--- | :--- |
| M1 | Universal diamond bound | $\pi^2/2 \approx 4.93$ (62%) | **none**: every isometric filling, every genus | [`DiamondAreaBound`](GromovFillingArea/DiamondAreaBound.lean) `gromov_universal_pi_sq_div_two_bound` |
| M2 | Topological disks via Brouwer | $\pi^2/2$ | topological disk; no-retraction proved in Lean | [`BrouwerDiskFilling`](GromovFillingArea/BrouwerDiskFilling.lean) |
| M3 | Lipschitz anchors | $16\pi^2/27 \approx 5.85$ (73%) | Lipschitz parametrization; no area formula needed | [`LipschitzSixteenPiSq`](GromovFillingArea/LipschitzSixteenPiSq.lean) |
| M4 | $N$-anchor Brunn–Minkowski | $2\pi^2/3 \approx 6.58$ (82%) | Lipschitz parametrization | [`NAnchorBound`](GromovFillingArea/NAnchorBound.lean) |
| M5 | Chen–Li–Zhong route, unconditional | $56\zeta(3)/\pi^2 \approx 6.82$ (85%) | injective Lipschitz param. + isometric Euclidean embedding + boundary class a product of squares in π₁ (true for every compact surface) | [`CLZUnconditional`](GromovFillingArea/CLZUnconditional.lean) `clz_hausdorff_bound` |
| M6 | **Pu via Crofton: sharp** | $8$ (100%), with stability and rigidity | conformal to the round hemisphere | [`PuCrofton`](GromovFillingArea/PuCrofton.lean), [`ConformalHemisphereFilling`](GromovFillingArea/ConformalHemisphereFilling.lean) `eight_le_muH_of_conformal_hemisphere` |
| M7 | Planar isodiametric inequality | removes a hypothesis from the $2\pi \to \mu H^2 \ge 8$ bridge | — | [`IsodiametricPlane`](GromovFillingArea/IsodiametricPlane.lean) |
| M8 | Area-deficit conservation law | exact identity | — | [`CapDeficitIdentity`](GromovFillingArea/CapDeficitIdentity.lean) |
| M9 | Ivanov route F: sharp $2\pi$ for Riemannian disks | coordinate area $\ge 2\pi$ | continuous Riemannian metric in a global Lipschitz chart of the closed disk; shortest paths exist; isometric boundary | [`IvanovRiemannianDisk`](GromovFillingArea/IvanovRiemannianDisk.lean) `two_pi_le_area` |
| M10 | Four-anchor bound for Finsler metrics | $3\pi/2$ of Holmes–Thompson area, conjectured value $2\pi$ (75%) | oriented PL surface of any genus, any reversible Finsler metric; the four distance functions are affine on faces | [`FinslerPLFilling`](GromovFillingArea/FinslerPLFilling.lean) `htArea_ge` |
| M11 | Discrete filling area of short cycles, **sharp in every genus** | exactly $n(n-1)/2$ squares for the cycle of length $2n$, $n \le 7$ | oriented square-celled surface with bipartite edge graph, no shortcuts | [`SquareHemisphere`](GromovFillingArea/SquareHemisphere.lean) `isLeast_card` |
| M12 | Blaschke–Santaló in the plane | $\lvert B\rvert\,\lvert B^\circ\rvert \le \pi^2$, sharp | **none**: every planar set | [`PlanarSantalo`](GromovFillingArea/PlanarSantalo.lean) `santalo` |
| M13 | Other Finsler areas **break** the conjecture on disks | Busemann area → 0 (one-way metrics); Gromov mass → $\pi^2/2$ (reversible) | explicit families of disks | [`RandersBusemannCollapse`](GromovFillingArea/RandersBusemannCollapse.lean), [`RhombusDisk`](GromovFillingArea/RhombusDisk.lean) |
| M14 | Handles do not make a Riemannian copy of a normed cell cheaper | sharp; twice the area for $\ell^1$ | piecewise flat surface of any genus, 1-Lipschitz extensions affine on faces | [`RiemannianCellPrice`](GromovFillingArea/RiemannianCellPrice.lean) |
| M15 | Fillings inside a round hypersphere: **sharp, every genus** | $8$ (100%) | a 1-Lipschitz map to the unit sphere of an inner product space, boundary to a great circle | [`SphericalFilling`](GromovFillingArea/SphericalFilling.lean) `eight_le_muH_of_sphere_map` |
| M16 | CAT(1) fillings: **sharp, every genus** | $8$ (100%) | the CAT(1) condition for triangles with a corner at one rim point; no smoothness | [`CatOneFilling`](GromovFillingArea/CatOneFilling.lean) `eight_le_muH_of_catOne` |
| M17 | Curvature ≤ 1 on small triangles, no short non-contractible loops: **sharp, every genus** | $8$ (100%) | shortest paths exist; Gauss–Bonnet for disks bounded by short closed geodesics is assumed | [`ShortLoop`](GromovFillingArea/ShortLoop.lean) `eight_le_muH_of_locallyCatOne` |
| M18 | Gauss–Bonnet for triangulated surfaces with boundary, and Girard's theorem | exact; $8$ (100%) for disks of spherical triangles | total angle at least $2\pi$ at interior and $\pi$ at boundary vertices, for the area bound | [`TriangulatedGaussBonnet`](GromovFillingArea/TriangulatedGaussBonnet.lean), [`Girard`](GromovFillingArea/Girard.lean), [`SphericalDisk`](GromovFillingArea/SphericalDisk.lean) |
| M19 | Curvature at most 1 forces total angle ≥ 2π at interior vertices and ≥ π on a geodesic boundary | $8$ (100%) for disks of spherical triangles bounded by a closed geodesic | the triangles at each vertex form a fan of spherical sectors | [`VertexAngles`](GromovFillingArea/VertexAngles.lean) |
| M20 | Fillings inside SU(2) with any left-invariant metric: **sharp, every genus** | $8$ (100%) | the boundary is a great circle that keeps its distances in SU(2) | [`CompactSurfaceSU2`](GromovFillingArea/CompactSurfaceSU2.lean) `eight_le_muH_of_great_circle` |
| M21 | Fillings inside SU(2) with any squashed metric $\lambda_1^2\omega_1^2 + \lambda_2^2\omega_2^2 + \lambda_3^2\omega_3^2$: **every genus** | $8\min_{i \ne j} \lambda_i\lambda_j$ | the boundary circle is not a retract (proved for every compact C¹ Riemannian surface with an isometric boundary circle, orientable or not, in [`CompactSurface`](GromovFillingArea/CompactSurface.lean)) and goes to a great circle, which may have shortcuts in SU(2) | [`SU2AreaBound`](GromovFillingArea/SU2AreaBound.lean) `ofReal_min_le_muH_range_squash` |
| M22 | Riemannian area of every compact C¹ filling surface: **every genus, orientable or not** | area $\ge \pi^3/6 \approx 5.17$, conjectured $2\pi$ (82%) | the boundary is an isometric circle of length $2\pi$; area is the integral of $\sqrt{\det \mathrm{Gram}}$ over charts | [`RiemannianArea`](GromovFillingArea/RiemannianArea.lean) `pi_cube_div_six_le` |
| M23 | The constant is attained: the round hemisphere is an isometric filling of the $2\pi$ circle | $\mu_{H^2} = 8$ exactly (area $2\pi$) | none | [`HemisphereArea`](GromovFillingArea/HemisphereArea.lean) `exists_filling_muH_eq_eight` |
| M24 | Every great circle of the round $SU(2)$ fills with area $\ge 2\pi$: **every genus, no condition on distances** | $8$ (100%) | the round metric makes every great circle keep its distances | [`RoundSurfaceSU2`](GromovFillingArea/RoundSurfaceSU2.lean) `eight_le_muH_of_round_great_circle` |
| M25 | Rims with shortcuts of factor $\delta$: the relaxed conjecture is **equivalent** to Gromov's, for each single $\delta \in (0, 1]$ | $8\delta^2$ conjectured; $\delta^2\pi^2/2$ proved; Riemannian area $\ge \delta^2\pi^3/6$ | the rim is not a retract | [`DeltaLipschitzFilling`](GromovFillingArea/DeltaLipschitzFilling.lean) `conjecture_iff` |
| M26 | Compact oriented surfaces whose rim has shortcuts of factor $\delta$, any genus | area $\ge 6.0289\,\delta^2$ (conjectured $2\pi\delta^2$) | $\delta\, d_{S^1} \le d_M \le d_{S^1}$ on the rim | [`DeltaSurfaceBound`](GromovFillingArea/DeltaSurfaceBound.lean) `riemannianArea_ge` |
| M27 | Dehn functions: loops without large shortcuts are expensive to fill, in **every metric space** | $\kappa^2\pi^2/2$ in $\mu H^2$ if $d(c_a, c_b) \ge \kappa\, d_{S^1}(a, b)$; $6.0289\,\delta^2$ in Riemannian area for oriented surfaces mapped to the space. The conjecture is equivalent to $8s^2$ for isometric loops of length $2\pi s$ | the loop is not a retract of the filling; any genus | [`DehnFunction`](GromovFillingArea/DehnFunction.lean) `le_fillArea`, `conjecture_iff_fillArea`; [`DehnSurface`](GromovFillingArea/DehnSurface.lean) `riemannianArea_ge` |

**How to read the ladder at the top.** Each bar is a theorem that holds for a wider or narrower
class of fillings. M1 holds for **every** filling of **every** genus, and gets 62% of the way to
the conjecture. M4 and M5 cover all fillings with a Lipschitz or Riemannian parametrization
(which includes every compact Riemannian surface) and reach 82–85%. M6 and M9 reach the exact
sharp constant on restricted classes. Closing the gap is the open problem itself.

```lean
theorem gromov_universal_pi_sq_div_two_bound (F : IsometricFilling M) :
    ENNReal.ofReal (Real.pi ^ 2 / 2) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M)
```

### Category theory: a reduction, not a new bound

Treating metric spaces as enriched categories, the Kuratowski map is the Yoneda embedding. The
conjecture as stated in [`Basic.lean`](GromovFillingArea/Basic.lean) holds if and only if it holds
for the Yoneda images of fillings, which are compact sets of boundary distance profiles. See
[visualizations/categorical](visualizations/categorical/README.md).

![Yoneda embedding of the hemisphere](visualizations/categorical/02_yoneda_embedding.png)

### What the numerics found

- **Ten rotationally symmetric attacks** (disks, Möbius bands, rims wrapped round a core) found
  nothing below $2\pi$: [results/attacks_rotational](results/attacks_rotational/README.md).

- **Brill–Noether pencils on the antipodal double cover** (paper proofs and numerics, not Lean).
  The large-genus systolic shortcut fails: fillings can have arbitrarily short handle loops. A
  monodromy-weighted Pu inequality removes the $1/d$ degree penalty on average and gives the sharp
  $2\pi$ on explicit non-hyperelliptic conformal classes in every genus $g \ge 2$. It does not
  cover all classes. In genus 2 the two degree-3 pencils, even used jointly, provably fall short
  of $2\pi$ on classes with two pinched handles, so higher-degree pencils are needed: [results/brill_noether](results/brill_noether/README.md).

- **Voronoi cells and ribbon-graph surgery: the plan fails, two collar bounds survive.** Re-gluing two
  cells along a double contact always creates a shortcut, and the "short core cycle" lemma is equivalent
  to the conjecture ([`VoronoiSurgery`](GromovFillingArea/VoronoiSurgery.lean)). What holds: the area within
  distance r of the rim is at least $2\pi(r - r^2/4)$ until a second handle appears, and at least $2\pi \sin r$ if the
  collar is rotationally symmetric. The geometric parts are on paper: [results/voronoi_ribbon](results/voronoi_ribbon/README.md).

  ![Voronoi cells on a genus-2 filling](visualizations/voronoi_ribbon/01_cells.png)

- **Near the rim no filling beats the hemisphere, in any genus.** For every smooth filling whose rim does not agree
  with the hemisphere's to infinite order, the area within distance r of the rim exceeds $2\pi \sin r$ for small r. How small
  depends on the surface, so this does not settle the conjecture. Paper proof, key inequalities in Lean
  ([`CollarAsymptotics`](GromovFillingArea/CollarAsymptotics.lean)). For deformations of the hemisphere one depth, 0.119,
  works at second order for all of them ([`CollarUniform`](GromovFillingArea/CollarUniform.lean)),
  and with a bounded number of waves the bound holds in a true neighbourhood of the hemisphere
  ([`CollarNeighbourhood`](GromovFillingArea/CollarNeighbourhood.lean)):
  [results/collar_area](results/collar_area/README.md).

- **No counterexample.** Adversarial searches over genus 0–8 found nothing below $2\pi$. They
  used piecewise-flat metrics, Fenchel–Nielsen handle lengths, parallel tempering, Ricci–Yamabe
  flow, and 100-hour runs. Discrete metrics certified at Steiner resolution $k=64$ on genus 0–3
  all stay above $2\pi$.
- **Multi-anchor $L^\infty_n$ ceilings extrapolate to 8**, the hemisphere value, rather than to
  the CLZ constant $14\zeta(3)/\pi$. This points toward the conjecture being true.
- **Method ceilings found and recorded.** Boundary-potential methods cannot beat $\pi^2/2$.
  The odd-mode Fourier estimate fails by 0.5–6% for non-Euclidean norms. The Lovász Local Lemma
  hypothesis never holds for collar tubes. Each of these closed off a route that would otherwise
  have taken weeks.

- **Fillings inside a round hypersphere satisfy the conjecture.** A surface of any genus in $S^n$ that
  spans a great circle has area at least $2\pi$. Proved in Lean 4 for every $n$
  ([`SphericalFilling`](GromovFillingArea/SphericalFilling.lean)). 42 descents in $S^3$, $S^4$ and
  $S^6$ agree. General fillings need not embed this way. The same study
  computes Li–Yau conformal volumes of Lawson surfaces and flat tori, with 3D models. See
  [visualizations/li_yau_hypersphere](visualizations/li_yau_hypersphere/README.md).

  ![Lawson surfaces in the hypersphere](visualizations/li_yau_hypersphere/01_lawson_gallery.png)

- **Side study: no counterexample to Yau's eigenvalue conjecture.** Saddle point search produced 105
  closed embedded minimal surfaces in $S^3$, of genus 3 to 5115. No violation of $\lambda_1 = 2$ was
  found. This is numerical evidence, not a proof, and it does not bear on the filling area
  conjecture. Lean proves $\lambda_1 = 2$ for the Clifford torus
  ([`YauClifford`](GromovFillingArea/YauClifford.lean)) and that embeddedness is needed: every torus
  $\tau(m,k)$, $m > k \ge 1$, of Lawson's immersed family violates the bound
  ([`YauLawsonTori`](GromovFillingArea/YauLawsonTori.lean)). See
  [visualizations/yau_saddle](visualizations/yau_saddle/README.md).

  ![Minimal surfaces over seven polyhedra](visualizations/yau_saddle/01_hopf_fans.png)

- **Calabi–Yau calibrations: they certify the hemisphere, but cannot cover every filling.** In the
  Ricci-flat Eguchi–Hanson space the hemisphere is a complex curve, and the Kähler form gives area
  $\ge 2\pi$ for every oriented surface in it with the same boundary. Using this for a general filling needs
  a map there that does not stretch distances and wraps the boundary round the equator. Some fillings of
  every genus have no such map, to that space or to a round sphere; the key step is in Lean
  ([`KahlerCalibration`](GromovFillingArea/KahlerCalibration.lean)). Inside a K3 surface with a
  numerically optimised Ricci-flat metric, the cheapest genus-3 filling found has 3.54 times the
  hemisphere's area. See [visualizations/calabi_yau](visualizations/calabi_yau/README.md).

  ![A genus-3 complex curve in a K3 surface](visualizations/calabi_yau/01_k3_slice.png)

- **Calibrations in the tight span of six points: they exist, but not for the hemisphere.** The tight span of six equally
  spaced points is a single cube-shaped cell. A calibration that varies from point to point gives 4.7039 there, against 4.5935 for a constant one, and an
  explicit surface shows that at most 4.7075 is possible. The image of the hemisphere has area 4.7294, so no calibration of this cell can
  match it. For 2n points the ceiling is about 2π − 4.54/n. Numerical, no Lean, and no known bound improves. See
  [visualizations/tight_span](visualizations/tight_span/README.md).

  ![Least-area surface and hemisphere in the tight span](visualizations/tight_span/00_surfaces.png)

- **Equivariant distance maps: the bound for each number of axes, from both sides.** Differences of distances to n
  antipodal pairs of boundary points map every filling to ℝⁿ, and closed 2-forms there bound the area for every genus. The best
  possible bound is between 5.3825 and 5.3856 for n = 3, and between 5.5994 and 5.6110 for n = 4. No finite n gives 2π, a singular form at the
  origin gains nothing, and the image can miss the origin. Numerical, with short proofs on paper; the record 6.0289 below is
  the case n = 21 of the same method and does not move. See
  [visualizations/equivariant_flux](visualizations/equivariant_flux/README.md).

  ![Bounds for n axes](visualizations/equivariant_flux/03_bounds.png)

- **Finsler metrics: a bound for every genus, and a ceiling.** Every oriented filling has
  Holmes–Thompson area at least $3\pi/2$ (75%, M10), and an exact certificate raises this to
  77.6%. Surfaces whose rim runs several times round the circle need only 93.4% of $2\pi$ per turn,
  so no calibration can prove the sharp bound for Finsler metrics. For square-celled surfaces the
  sharp count holds in every genus up to boundary length 14 (M11). See
  [visualizations/finsler](visualizations/finsler/README.md).
- **Riemannian area at least 6.0289 for oriented fillings of every genus** (95.95% of $2\pi$), up from Züst's
  5.4283. Proved in Lean 4, certificate included
  ([`Petrie21Bound.filling_area_ge`](GromovFillingArea/Petrie21Bound.lean)), with only the standard axioms;
  not refereed. Earlier versions of the proof gave 5.917
  ([`TorusBound`](GromovFillingArea/TorusBound.lean)) and 6 ([`PetrieBound`](GromovFillingArea/PetrieBound.lean)). That study tests four other routes. See
  [visualizations/directions](visualizations/directions/README.md).

  ![Lower bounds](visualizations/directions/01_bounds.png)

- **Polyhedra: the bound rises to 6.0289 (95.95% of $2\pi$), every genus.** Every filling maps into an
  n-cube, and its rim becomes the cube's Petrie polygon. Cells shaped by the cube's faces give certificates for
  oriented fillings of any genus up to n = 21, checked by a second program and by Lean.
  Polyhedral domes come within 0.76% of the hemisphere; with 12 corners the cuboctahedron beats the icosahedron. With 3D models and paper nets. See
  [visualizations/polyhedral](visualizations/polyhedral/README.md).

  ![The rim as a Petrie polygon](visualizations/polyhedral/01_petrie_cube.png)

- **Züst's linear programs do not approach $2\pi$.** Recomputed for n = 4, 6, 8 they give 5.4283, 5.5366 and
  5.5851, and 5.6520 at n = 16. All 63 values are checked in exact arithmetic. They head for about 5.8, and
  a proof (not refereed, not in Lean) shows that they stay below a constant smaller than $2\pi$ for every n and
  mesh. See [visualizations/zust_lp](visualizations/zust_lp/README.md).

  ![Trend of Züst's bounds](visualizations/zust_lp/01_trend.png)

- **Klein quartic: symmetry does not save area.** With one disc removed, the most symmetric genus-3
  surface costs 4.37 times the hemisphere in the hyperbolic metric. Its best conformal metric stayed
  above the hemisphere at all 11 hole sizes computed. A short proof puts a price on handles: every
  orientable filling has Area ≥ 14ζ(3)/π + (32/π)·x₁/(1−x₁), where x₁ measures how strongly the
  handles couple to the rim. See [visualizations/klein_quartic](visualizations/klein_quartic/README.md).
- **Fritz John's theorem: an exact reformulation, not a shortcut.** The least Riemannian (John) area
  of a flat face in ℓ∞ is the diameter of the smallest disc around one triangle of shadow areas. Seen
  by n anchor pairs, a counterexample needs area below 2π(1 − 1/n)², not 2π: the hemisphere itself
  passes the weaker test. Two-sided bounds rule this out for n ≤ 12, and 53 descents with handles
  all end above the disc. The algebra is in Lean
  ([`JohnArea`](GromovFillingArea/JohnArea.lean)). See
  [visualizations/john](visualizations/john/README.md).

  ![The John unit ball](visualizations/john/01_john_ball.png)

- **Cross-polytope slices lead back to the hemisphere.** Bending a flat slice of the ℓ₁ⁿ ball into a dome
  was proposed as a way down to area π³/8 or π. Any surface over that rim has area at least 2π(1 − 1/n),
  in every genus ([`CrossPolytopeFloor`](GromovFillingArea/CrossPolytopeFloor.lean) for oriented
  surfaces). An explicit dome attains this, and tends to the hemisphere. On paper the bound 2π follows for
  every surface that embeds isometrically in L¹. See
  [visualizations/cross_polytope](visualizations/cross_polytope/README.md).

  ![Domes made of cross-polytope slices](visualizations/cross_polytope/00_domes.png)

- **Systolic inequalities do not rule out a genus-3 handle core.** An argument that they do was checked
  step by step and does not hold; what does fail is any flat collar, because chords that miss the core
  are already shortcuts. On paper, not in Lean. See
  [visualizations/systolic_core](visualizations/systolic_core/README.md).

- **Which Finsler areas break the conjecture.** Busemann–Hausdorff area fails on disks only for
  metrics that are not reversible, and then completely. Gromov's mass fails for reversible ones, down
  to 78.5% of $2\pi$. Riemannian surfaces cannot exploit either, with any number of handles, as long
  as they approximate the disk. See [visualizations/finsler_areas](visualizations/finsler_areas/README.md).
- **A pyramid in ℓ∞³ is not a counterexample.** A proposed cap with area π³/8 < 2π has a rim whose
  opposite points are π/2 apart instead of π, and its area is really π³/16. At twice the size the rim
  is long enough, but the area is π³/4 > 2π. More generally, no normed space of finite dimension
  contains an isometric copy of the circle. The main steps are in Lean
  ([`PolyhedralCap`](GromovFillingArea/PolyhedralCap.lean)). See
  [visualizations/polyhedral_cap](visualizations/polyhedral_cap/README.md).
- **Pinching cannot beat 2π.** If g − 1 jointly non-separating curves have annuli of modulus m,
  the area is at least 2π(1 − e^(−πm)) in every genus. The collar estimate is in Lean; the surgery
  and the genus-1 theorem it relies on are not. See
  [visualizations/throats](visualizations/throats/README.md).

  ![Pinching bound](visualizations/throats/01_pinching_bound.png)
- **Triangulated fillings with exact surface distances, no counterexample.** 34 optimisation runs up
  to genus 7 stay above 2π; the best genus 3 value is 1.021 × 2π. If only paths along edges count,
  the area can be made 0 in every genus tested, so that version of the search is not a test. See
  [visualizations/regge](visualizations/regge/README.md).

  ![Triangulated fillings](visualizations/regge/01_surfaces.png)

- **A Tate–Shafarevich group for fillings: a new area term, but no better universal bound.** Functions that are
  single-valued on every small disc but not round the handles add a pairing term to the area bound π²/2. On
  16 test fillings of genus 1–5 the gain is 0.14 to 15.98. It tends to 0 for thin handles, so it cannot settle the conjecture.
  The Lean file also proves that the boundary loop of a surface with handles is never a square in π₁
  ([`TateShafarevich`](GromovFillingArea/TateShafarevich.lean)). See
  [visualizations/tate_shafarevich](visualizations/tate_shafarevich/README.md).

  ![Multi-valued functions on fillings](visualizations/tate_shafarevich/01_multivalued_functions.png)

- **Spin and scalar curvature: a sharp bound for tame surfaces, a dead end for the Dirac operator.** A filling of any
  genus with curvature K ≤ 1 and no non-contractible loop shorter than 2π has area at least 2π. Lean proves this from the
  curvature condition on small triangles ([`CatOneFilling`](GromovFillingArea/CatOneFilling.lean),
  [`ShortLoop`](GromovFillingArea/ShortLoop.lean)), with no smoothness; Gauss–Bonnet on disks bounded by short closed
  geodesics is an explicit assumption, proved when the disk is glued from spherical triangles
  ([`SphericalDisk`](GromovFillingArea/SphericalDisk.lean)). A counterexample needs curvature above 1 or a short loop. Dirac eigenvalue bounds fail at the first
  handle. The cheapest fillings of constant negative curvature found have area 1.711 × 2π (genus 3). See
  [visualizations/spin_scalar](visualizations/spin_scalar/README.md).

  ![Constant-curvature fillings, unrolled](visualizations/spin_scalar/01_universal_covers.png)

- **Close to the hemisphere, handles save little.** If the distances to the rim are within ε of the hemisphere's, the
  area is at least 2π − 31 ε^(4/5) in every genus: 99.6% of 2π at ε = 0.0001 and 98.0% at ε = 0.001. For
  ε ≤ 10⁻⁵ it is at least 2π − 10.1 ε^(4/5) − 72 ε. Lean proves both for Riemannian area and for μH² of metric spaces
  ([`StabilitySlab`](GromovFillingArea/StabilitySlab.lean), [`StabilityOptimal`](GromovFillingArea/StabilityOptimal.lean)). For Gromov's mass\* of
  Finsler metrics the computed bounds are 99.1% and 95.9%, with rate ε^(2/3). Lean also proves a covering step
  for the diamond, a dilatation bound, and (π − 2ε)²/2 ≤ μH² for rims with shortcuts of size ε
  ([`MetricStructures`](GromovFillingArea/MetricStructures.lean)). See
  [visualizations/metric_structures](visualizations/metric_structures/README.md).

  ![Tilings behind the bound](visualizations/metric_structures/02_tilings.png)

- **δ-Lipschitz fillings: the constant scales exactly like δ².** Let shortcuts save up to a factor δ. The least area is then
  δ² times the original one, in every genus. So the relaxed problem is exactly as hard, which rules it out as an easier route. It also
  gives a test without constraints: a surface with area below 2πδ², for its own δ, would refute the conjecture.
  Lean proves the equivalence for metric spaces ([`DeltaLipschitzFilling`](GromovFillingArea/DeltaLipschitzFilling.lean));
  the version that keeps the genus is on paper. Lean also proves area ≥ 6.0289 δ² for compact oriented surfaces of every genus
  ([`DeltaSurfaceBound`](GromovFillingArea/DeltaSurfaceBound.lean)), against the published 4.27 δ³. See [visualizations/delta_lipschitz](visualizations/delta_lipschitz/README.md).

  ![Frilled hemispheres](visualizations/delta_lipschitz/01_ruffled_hemispheres.png)

- **Dehn functions: the conjecture as a shortcut test for spaces.** If loops of length ℓ in a space bound oriented surfaces, of any genus, with area below
  0.1527 δ²ℓ², then each of them has a shortcut of factor δ; the conjecture says the same with 1/2π ≈ 0.1592. This restates the known bounds and does
  not improve them. The cheapest rotational disc for each δ solves a linear programme, whose dual gives a closed-form proof of 2πδ². Lean proves the
  metric version ([`DehnFunction`](GromovFillingArea/DehnFunction.lean)) and the one for surfaces ([`DehnSurface`](GromovFillingArea/DehnSurface.lean)).
  See [visualizations/dehn](visualizations/dehn/README.md).

  ![Dehn constant against shortcut factor](visualizations/dehn/01_phase_diagram.png)

- **Filling function of spherical caps: handles deep inside the hemisphere save almost nothing.** Let the rim shrink from the equator to the circle at
  radius ρ around the pole. Every oriented filling of that rim, of any genus, has at least 99.9% of the cap's area for ρ ≤ 30°, 99.5% at 45° and
  98.4% at 60°. So a counterexample that agrees with the hemisphere outside radius 45° saves at most 0.13% of 2π. The possible saving grows with ρ,
  and the conjecture says that it is 0 up to ρ = 90°, where the known 6.0289 does not improve. Lean proves area ≥ 2π(1 − cos ρ) − (47/64)π sin⁶ρ
  for every genus ([`CapFilling`](GromovFillingArea/CapFilling.lean)); the percentages use a sharper bound that is on paper.
  See [visualizations/cap_filling](visualizations/cap_filling/README.md).

  ![Largest possible saving inside each circle](visualizations/cap_filling/00_hemisphere.png)

- **Filling radius in Banach spaces: always between π/3 and 4π/9, and too weak for the area.** Every filling of the circle, of any genus and in any metric
  space, has a point at distance at least π/3 from the rim. In every normed space some filling stays within 4π/9. Lean proves both, and that the value is exactly
  π/3 in C(S¹) ([`FillingRadius`](GromovFillingArea/FillingRadius.lean)). On paper, 4π/9 is reached in the Lipschitz-free space. As a route to
  Gromov's bound it gives area ≥ π²/3 (52% of 2π), and explicit short loops show that it cannot pass 4.76 (76%), below the known 6.0289.
  See [visualizations/filling_radius](visualizations/filling_radius/README.md).

  ![Fillings in two Banach spaces](visualizations/filling_radius/00_fillings.png)

- **Collapse with bounded curvature (after Cheeger–Gromov): two restrictions on a counterexample.** With geodesic
  boundary, a filling of genus g and curvature at least −(2g − 1) has area at least 2π, by Gauss–Bonnet. A near-minimal
  counterexample has no short geodesic loops. Handles that collapse with bounded curvature cost area, by an
  exact formula. The formula and the final steps are in Lean
  ([`BoundedCurvatureCollapse`](GromovFillingArea/BoundedCurvatureCollapse.lean)); the geometry is on paper. No bound
  for every filling improves. See [visualizations/bounded_collapse](visualizations/bounded_collapse/README.md).

  ![Collapsing handles](visualizations/bounded_collapse/01_collapse.png)

- **Removing handles by surgery (Strategy D): three steps hold, the fourth is the open problem itself.** If handles ever help, then in
  the first such genus no essential loop is shorter than √(π(2π − area)), and an optimal surface exists as a square-integrable density.
  The proposed last step, negative second variation, is then equivalent to the relative Pu
  inequality, which implies the conjecture and is just as open. For some other rims a handle does lower
  the area, so a proof must use the round rim. Geometry on paper; the arithmetic is in Lean
  ([`GenusReductionFloor`](GromovFillingArea/GenusReductionFloor.lean)). See
  [visualizations/genus_reduction](visualizations/genus_reduction/README.md).

  ![A rim for which a handle helps](visualizations/genus_reduction/03_handle_helps.png)

- **Eleven geometric models, no counterexample.** Odd surfaces in S³, slit handles, real curves,
  regular maps and others all stay above the hemisphere. See
  [visualizations/geomodels](visualizations/geomodels/README.md).

- **Euler angles, no counterexample.** The one-turn loop in SO(3) bounds no surface at all, so the search
  runs in SU(2). If the loop keeps its distances there, for any left-invariant metric, every surface it
  bounds in SU(2) has area at least $2\pi$, in every genus, orientable or not. For a squashed metric with factors
  $\lambda_1, \lambda_2, \lambda_3$ the area is at least $2\pi \min_{i \ne j} \lambda_i\lambda_j$, even if
  the loop has shortcuts. Both are proved in Lean 4
  ([`SU2Filling`](GromovFillingArea/SU2Filling.lean),
  [`SU2AreaBound`](GromovFillingArea/SU2AreaBound.lean)). For loops with shortcuts in SU(2), 20 constrained
  searches of genus 0–3 stay above $2\pi$ up to numerical error. Every surface bounded by the loop also
  crosses gimbal lock, so Euler angles are never coordinates on all of it
  ([`GimbalLock`](GromovFillingArea/GimbalLock.lean)). See
  [visualizations/euler_angles](visualizations/euler_angles/README.md).

  ![Great hemispheres of SU(2)](visualizations/euler_angles/01_open_book.png)

### Statement fidelity

A proof is only as good as its statement. [`verify/Headline.lean`](verify/Headline.lean)
restates the headline theorems with every hypothesis visible, and closes each restatement with
the library theorem. It also `#check`s and `#print axioms` every milestone.
[`scripts/verify_headline.sh`](scripts/verify_headline.sh) fails the build unless each
milestone depends only on Lean's three standard axioms. Gaps are stated openly. For example,
M9 no longer assumes a `CyclicFamily`, but it covers only disks with a continuous Riemannian
metric in a global Lipschitz chart, not all topological disks. It assumes that shortest paths
exist, and it bounds the chart integral $\int \det A$, whose equality with Hausdorff area is not
proved. M5 assumes an isometric Euclidean embedding and that the boundary loop is a product of squares in π₁.

## 4. How the prover fails and recovers

![Agent loop analysis](docs/readme/agent_loop.png)

These numbers come from classifying all 520 failed kernel checks
([`scripts/analyze_agent_loop.py`](scripts/analyze_agent_loop.py), output in
[`benchmarks/agent_loop_stats.json`](benchmarks/agent_loop_stats.json)):

- **Goal-shape mismatch is the main reasoning failure (17%).** The model's picture of the goal
  after a tactic is wrong. Goal-state feedback would target this.
- **Hallucinated or renamed Mathlib API (13%).** A persistent memory file of API quirks reduced
  this over time.
- **31% are `sorry` skeletons.** The prover writes statements first and fills them in later.
  The gate correctly refuses all of them.
- **22% have truncated logs.** Lesson: log the first error, not the tail.

The discussion is in [docs/WRITEUP.md §4](docs/WRITEUP.md#4-how-the-prover-actually-fails).

## 5. The work behind it

![Verification campaign](docs/readme/verification_campaign.png)
![Library growth](docs/readme/library_growth.png)

| | |
| :--- | :--- |
| Lean 4 modules | **1,061** `.lean` files in `GromovFillingArea/`, generated certificates included (515,229 lines, ~12,200 `theorem`/`lemma` declarations; counted 2026-12-31) |
| Kernel verifications logged | **1,477**: 910 PASS and 567 FAIL; 423 of 434 attempted modules reached PASS |
| Distinct modules proved | **423** in the log |
| Commits | **328** in under four weeks (26 Nov → 20 Dec 2026) |
| Proof frameworks tried | 20+: systolic, conformal, optimal transport, Ricci flow, spectral, Teichmüller, combinatorial, probabilistic, Fourier, Crofton, Urysohn width, Jenkins–Strebel |
| Numerics | 120 benchmark artifacts, multi-hour adversarial campaigns (7 h, 100 h), certified `decide +kernel` slices |
| Engineering | runs on an 8 GB laptop, using a memory watchdog ([`scripts/memguard.py`](scripts/memguard.py)), a build-lock queue, and resumable certified campaigns |

Full write-up: [`REPORT.md`](REPORT.md) (including §5, *what is and is not established*) and
[`docs/FULL_REPORT.md`](docs/FULL_REPORT.md).

## 6. Gallery

<table>
<tr>
<td><img src="visuals/mcshane_whitney_coarea_attack.png"><br><sub><b>Coarea + McShane–Whitney</b>: the π²/2 chord floor and why it is a method ceiling</sub></td>
<td><img src="visuals/schottky_conformal_modulus_attack.png"><br><sub><b>Schottky double</b>: extremal length and conformal modulus</sub></td>
</tr>
<tr>
<td><img src="visuals/intense_steklov_fem_g0_29.png"><br><sub><b>Steklov model</b>: assumed spectral formulas across genus 0–29</sub></td>
<td><img src="visuals/intense_7hr_adversarial_attack.png"><br><sub><b>7-hour adversarial search</b>: piecewise-flat fillings never go below 2π</sub></td>
</tr>
<tr>
<td><img src="visuals/gallery/menger_flow_triangulation.png"><br><sub><b>Menger flow</b>: edge-disjoint antipodal paths (max-flow = min-cut)</sub></td>
<td><img src="visuals/gallery/torus_geodesic_flow.png"><br><sub><b>Torus geodesics</b>: Clairaut flow, the genus-1 case</sub></td>
</tr>
<tr>
<td><img src="docs/figures/clz_gap_hemisphere.png"><br><sub><b>CLZ gap</b>: 14ζ(3)/π compared with the hemisphere</sub></td>
<td><img src="docs/figures/crofton_kinematic_chord_density.png"><br><sub><b>Crofton chord density</b>: the engine behind the sharp Pu bound</sub></td>
</tr>
<tr>
<td><img src="visuals/wasserstein_antipodal_attack.png"><br><sub><b>Wasserstein W₂</b>: antipodal transport and the Benamou–Brenier floor</sub></td>
<td><img src="visuals/besse_zoll_berger_attack.png"><br><sub><b>Zoll hemispheres</b>: the examples without shortcuts all have area above 2π</sub></td>
</tr>
<tr>
<td><img src="visualizations/finsler/03_fortyone_squares.png"><br><sub><b>41 squares</b>: one disk that fills the 14-cycle twice, where two hemispheres need 42</sub></td>
<td><img src="visualizations/finsler/02_calibrations_on_hemisphere.png"><br><sub><b>Finsler calibrations</b>: how efficient each one is at every point of the hemisphere</sub></td>
</tr>
<tr>
<td><img src="visualizations/polyhedral/06_best_domes.png"><br><sub><b>Best polyhedral domes</b>: from 21% to 0.8% above the hemisphere</sub></td>
<td><img src="visualizations/polyhedral/10_cube_shadows.png"><br><sub><b>Shadows of cubes</b>: the bright zigzag is the image of the circle</sub></td>
</tr>
<tr>
<td><img src="visualizations/klein_quartic/00_punctured_klein_quartic.png"><br><sub><b>Punctured Klein quartic</b>: genus 3, next to the hemisphere with the same rim</sub></td>
<td><img src="visualizations/klein_quartic/02_four_gluings.png"><br><sub><b>Four gluings</b>: the further the handles reach around the rim, the more area they cost</sub></td>
</tr>
<tr>
<td><img src="visualizations/john/05_minimal_surface.png"><br><sub><b>Cheapest filling in ℓ∞³</b>: six flat corners and one curved piece, 2.3% below the hemisphere</sub></td>
<td><img src="visualizations/john/03_hemisphere_lenses.png"><br><sub><b>Lenses at the rim</b>: where finitely many anchors undervalue the hemisphere</sub></td>
</tr>
<tr>
<td><img src="visualizations/cross_polytope/01_flat_slices.png"><br><sub><b>Flat slices of the cross-polytope</b>: cheap, because opposite rim points are far too close</sub></td>
<td><img src="visualizations/cross_polytope/03_shadows.png"><br><sub><b>Area as shadows</b>: the walls cross once, so every shadow square is full</sub></td>
</tr>
<tr>
<td><img src="visualizations/zust_lp/04_hemisphere.png"><br><sub><b>Züst's programs on the hemisphere</b>: how much of the area each one counts, point by point</sub></td>
<td><img src="visualizations/zust_lp/06_discs.png"><br><sub><b>Cheapest discs in ℓ∞ⁿ</b>: coloured by the anchor pair that carries the mass, n = 4, 6, 8</sub></td>
<td><img src="visualizations/finsler_areas/02_rhombus_disks.png"><br><sub><b>Rhombus disks</b>: below 2π if area means Gromov's mass</sub></td>
<td><img src="visualizations/finsler_areas/05_same_rim_times.webp"><br><sub><b>One-way wind</b>: same rim distances, 8.3% of the Busemann area</sub></td>
</tr>
<tr>
<td><img src="visualizations/isospectral/01_sunada_transplantation_covers.png"><br><sub><b>Isospectral pair, genus 1</b>: two surfaces glued from the same seven sheets, with equal spectra, area and shortcut factor</sub></td>
<td><img src="visualizations/isospectral/03_boundary_rigidity_vs_isospectrality.png"><br><sub><b>Boundary distances</b>: they can differ although the shortcut factor is the same</sub></td>
</tr>
</table>

More: [`visuals/`](visuals), [`docs/figures/`](docs/figures), [`visualizations/`](visualizations).

## 7. Reproduce

```bash
lake exe cache get && lake build              # Lean 4 v4.36 + Mathlib
```

```bash
python3 scripts/verify_and_log.py GromovFillingArea.PuCrofton GromovFillingArea/PuCrofton.lean me
```

```bash
bash scripts/verify_headline.sh          # statement fidelity + axiom audit of the milestones
```

```bash
.venv/bin/python3 scripts/render_readme_figures.py && .venv/bin/python3 scripts/analyze_agent_loop.py
```

## Contributing Without Local Lean (Mac / Cloud Workflow)

A fresh Mac with no `lean` or `lake` is enough: Claude edits, and a remote machine runs the
kernel. Claude's own opinion of a proof never counts as verification.

**1. Edit with Claude.** Open your fork or branch in Claude Code (web, desktop or terminal).
It reads [`CLAUDE.md`](CLAUDE.md) automatically. That file requires `verify_and_log.py` after
every `.lean` edit, which needs `lake`. Without it, ask Claude to report the proof as
**unverified** until step 2 or 3 passes. Import new modules in
[`GromovFillingArea.lean`](GromovFillingArea.lean) so that a plain `lake build` includes them;
CI checks every file in `GromovFillingArea/` either way.

**2. Verify with GitHub Actions.** Every push and pull request runs
[`lean_action_ci.yml`](.github/workflows/lean_action_ci.yml) (on a fork, enable Actions first):

| Job | What it checks |
| :--- | :--- |
| `hygiene` | `scripts/check_no_sorry.sh`: no `sorry`, `admit` or custom `axiom` |
| `build` | builds **every** `.lean` file in the library, imported or not; `scripts/check_all_modules.py --audit`: every module uses only the standard axioms; `scripts/verify_headline.sh`: headline statements match |

If a job fails, paste the first Lean error from its log into Claude, then push the fix.

**3. Or verify interactively in GitHub Codespaces.** This gives faster feedback and is the way
to run `verify_and_log.py`, whose source-style checks (`module` header, line length) are not
part of CI. Choose **Code → Codespaces → Create codespace**. The
[dev container](.devcontainer/devcontainer.json) installs the Lean version pinned in
`lean-toolchain`, the Python packages (in `.venv`) and the Mathlib cache automatically. Wait
for the setup log to print `Ready.`; there is nothing to install by hand.

Then run the per-module check from [§7](#7-reproduce) on each file you changed, and the
headline audit:

```bash
bash scripts/verify_headline.sh
```

A proof is ready to merge when both CI jobs are green and `verify_and_log.py` prints `[PASS]`
for every changed module.

## Repository layout

| Path | Contents |
| :--- | :--- |
| `GromovFillingArea/` | the Lean 4 library (1,061 modules) |
| `verify/` | the statement-fidelity file for the headline theorems |
| `scripts/` | the verification harness, memory watchdog, analysis and figure scripts |
| `experiments/` | numerical attacks and their renderers ([README](experiments/README.md)) |
| `benchmarks/` | the kernel-verification log and numerical results (JSON) |
| `docs/` | the [write-up](docs/WRITEUP.md), [reports](docs/reports), and figures |
| `REPORT.md` | the full mathematical report, section by section |

## Honest status

The conjecture **is not proved** here for genus ≥ 2. This repository contains:

- machine-checked partial bounds: 62% unconditionally, and 82–85% for
  parametrized fillings;
- the sharp constant on the conformal class of the hemisphere;
- a nearly assembled sharp route for disks;
- a record of which methods cannot work.

Every claim above is a `theorem` that the Lean kernel accepts.

- **Isospectral surfaces are a ceiling, not a route** (mostly paper proofs, not Lean): both members of
  a Sunada pair have the same area and the same shortcut factor, so comparing them gives nothing new.
  See the [report](results/isospectral_manifolds.md) and the
  [figures](visualizations/isospectral/).

<sub>Cite via [`CITATION.cff`](CITATION.cff) · License: [MIT](LICENSE)</sub>
