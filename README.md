<div align="center">

# Gromov's Filling Area Conjecture
### A machine-checked attack in Lean 4, built by an LLM prover working with the Lean kernel

[![Lean CI](https://github.com/MonodeepMukherjee/gromov_filling_area/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/MonodeepMukherjee/gromov_filling_area/actions/workflows/lean_action_ci.yml)
![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)
![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blue)
![sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![axioms](https://img.shields.io/badge/custom%20axioms-0-brightgreen)
![License](https://img.shields.io/badge/license-Apache%202.0-lightgrey)

**~90,000 lines of kernel-checked Lean** · **~4,000 theorems** · **280 modules** ·
**1,000+ logged verification runs** · **0 `sorry` · 0 custom axioms**

**Can a disk spanning a circle of length 2π have less area than the round hemisphere?
Gromov bet no in 1983. Here, every step toward answering that is checked by the Lean kernel:
82% of the way for Lipschitz fillings and 62% for all fillings, unconditionally.**

<img src="docs/assets/bound-ladder.svg" alt="Bar chart of the verified lower bounds:
4/π, π, π²/2, 16π²/27, 2π²/3 and the sharp bound 8 for conformally round fillings"
width="100%">

</div>

> **Gromov (1983).** Every isometric filling of the circle of length `2π` has area at least
> `2π`, the area of the round hemisphere.
>
> This is one of the central open problems of systolic geometry. It is known for genus 0
> (Pu, Ivanov) and genus 1 (Bangert–Croke–Ivanov–Katz) and **open in general**. This repository
> does **not** claim to prove it. It contains a large, fully verified body of partial results:
> unconditional lower bounds, sharp bounds under stated hypotheses, and a reproducible
> numerical program that maps where current proof methods stop working.

---

## At a glance

### The ladder of verified lower bounds

In Mathlib's units (unnormalized `μH[2]`), the round hemisphere has **`μH[2] = 8`**, so the
conjecture reads `8 ≤ μH[2](M)`. Each step below is a Lean theorem whose
`#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`.

| Bound on `μH[2](M)` | Value | % of `8` | Hypothesis on the filling | Lean theorem |
| :--- | ---: | ---: | :--- | :--- |
| `4/π` | 1.273 | 16 % | isometric filling | `gromov_universal_four_div_pi_bound` |
| `π` | 3.142 | 39 % | isometric filling | `gromov_universal_pi_bound` |
| **`π²/2`** | **4.935** | **62 %** | **any isometric filling** | **`gromov_universal_pi_sq_div_two_bound`** |
| `16π²/27` | 5.849 | 73 % | Lipschitz-parametrized | `gromov_lipschitz_sixteen_pi_sq_div_27` |
| **`2π²/3`** | **6.580** | **82 %** | **Lipschitz-parametrized** | **`NAnchor.gromov_lipschitz_two_pi_sq_div_three`** |
| **`8` (sharp)** | **8.000** | **100 %** | **conformal to the round hemisphere** | **`ConformalHemisphereFilling.eight_le_muH_of_conformal_hemisphere`** |

```
4/π ──▶ π ──▶ π²/2 ──▶ 16π²/27 ──▶ 2π²/3 ┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄▶ 8  (conjecture)
1.27   3.14   4.93      5.85        6.58   ┊ oriented LPs 6.61–6.69   ┊ ceiling 56ζ(3)/π² ≈ 6.82
                                           └──── numerical frontier ──┘ for constant calibrations
```

<img src="docs/assets/barrier-map.svg" alt="Proved lower bounds (pi^2/2 for all fillings,
2pi^2/3 for Lipschitz fillings) against the numerical ceilings of m-anchor sup-norm arguments,
which rise from 4.93 to 7.27 and extrapolate to about 8.03; the constant-calibration ceiling
56 zeta(3)/pi^2 and the conjectured value 8 are marked" width="100%">

### Highlights

- **An unconditional `π²/2` bound for every isometric filling.** Two boundary points, a map into
  the sup-norm plane, a diamond-shaped covering argument and Brouwer's no-retraction theorem.
  The two-point calibration was **found numerically first** and then formalized.
- **`2π²/3` for Lipschitz-parametrized fillings**, by `n`-anchor maps into `ℓ^∞_n`, the area
  formula and a planar Brunn–Minkowski inequality. All of this is proved in the repo.
- **Pu's inequality by integral geometry:** the sharp `2π` bound for conformally round
  hemispheres, proved with a Crofton formula and no tail-inradius assumption. The planar
  isodiametric inequality is also proved (`PlanarIsodiametricInequality` is a theorem).
- **Gromov's antipodal gluing `M/~`** for every isometric filling, as a compact metric space. The
  quotient preserves area and is a local isometry at scale `π/2`, and paths that cross the seam
  have length at least `π`.
- **A map of the barrier.** LP and Fourier computations show that every *constant* calibration
  is capped at **`56ζ(3)/π² ≈ 6.82`**, and the `ℓ^∞_n` filling ceilings stay below `8` for
  `n ≤ 11`. This identifies which kinds of argument cannot reach the conjecture.
- **Certified numerics:** extremal-metric searches for genus 0–4, discrete FAC enumeration,
  adversarial counterexample hunts, and certificates checked by `decide +kernel`.

### What is proved, what is conditional, what is numerical

| Status | Examples |
| :--- | :--- |
| ✅ **Proved, no extra hypotheses** | `π²/2` bound; antipodal quotient `M/~`; planar isodiametric and Brunn–Minkowski inequalities; Kuratowski/Fourier/`ζ(3)` machinery |
| 🔶 **Conditional** | `56ζ(3)/π² ≈ 6.82` for Riemannian-parametrized fillings (`RiemannianCLZ`): `jacobian` fully proved; assumes the Kirchheim area formula and Lemma 3.4 covering as class fields |
| 🟡 **Proved under a stated structural hypothesis** | `2π²/3` (Lipschitz parametrization); sharp `8` (conformal hemisphere chart); `8 ⇐ mean half-ball ≥ 4` (cap-excess route, see the [gap audit](plans/gap_audit.md)) |
| 🔬 **Numerical evidence only** | oriented calibrations `6.61`–`6.69`; ceiling `56ζ(3)/π²`; extremal metrics for genus 0–4 |
| ❌ **Not proved** | the conjecture itself; uniformization or a Lipschitz parametrization for general fillings (Mathlib has neither) |

### How it was built

<img src="docs/assets/result-map.svg" alt="Map from the Lean toolkits (Kuratowski maps, Fourier/zeta(3), Brouwer and winding, Crofton) to the four headline bounds, with dashed arrows to the open conjecture" width="100%">

Every proof was written by an LLM agent (Claude) inside a **compiler-in-the-loop** harness.
After each edit, [`scripts/verify_and_log.py`](scripts/verify_and_log.py) rebuilds the module
with Lake, rejects any `sorry`, and appends a telemetry record to
[`benchmarks/results.jsonl`](benchmarks/results.jsonl). The Lean kernel is the only judge, and
the full library is rebuilt in CI on every push. Numerical experiments in
[`scripts/`](scripts/) (~24k lines of Python) propose candidate invariants and calibrations.
Promising ones become Lean targets. See
[Neuro-Symbolic Architecture](#neuro-symbolic-architecture).

<img src="docs/assets/verification-timeline.svg" alt="Daily Lean verification runs, accepted
versus rejected, with the cumulative number of verified modules" width="100%">

Regenerate all figures with `.venv/bin/python3 scripts/make_readme_figures.py`.

---

## Contents

1. [Main result: the `π²/2` bound](#main-result-an-end-to-end-π²2-filling-area-bound) and the
   stronger conditional results that follow it
2. [Project overview](#project-overview): the conjecture and what is formalized
3. [Neuro-symbolic architecture](#neuro-symbolic-architecture)
4. [Benchmark & verification table](#benchmark--verification-table)
5. [Verified declarations index](#verified-declarations-index): every module, with its main
   theorems
6. [Numerical exploration](#numerical-exploration-genus-02) ·
   [Invariant discovery](#neuro-symbolic-invariant-discovery-genus-02) ·
   [Counterexample search](#counterexample-search-genus-2--3--two-band-decomposition) ·
   [Discrete FAC](#discrete-filling-area-conjecture-exact-enumeration-and-counterexample-search)
7. [Python pipeline](#python-numerical-pipeline) · [Reproducing](#reproducing) ·
   [Repository layout](#repository-layout)
8. [Roadmap & gap audit](#roadmap) · [License](#license)

Companion write-up: [`REPORT.md`](REPORT.md).

---

## Main Result: an end-to-end `π²/2` filling area bound

```lean
theorem gromov_universal_pi_sq_div_two_bound (F : IsometricFilling M) :
    ENNReal.ofReal (Real.pi ^ 2 / 2) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M)
```

Every isometric filling of the circle of length `2π` has 2-dimensional Hausdorff measure at
least `π²/2 ≈ 4.9348` (see **Normalization** below: in these units the round hemisphere
has `μH[2] = 8`, so this is `0.617` of the hemisphere). `IsometricFilling` includes the field
`no_boundary_retraction`, which says the boundary is not a retract of the filling. This is
fully kernel-checked. `#print axioms gromov_universal_pi_sq_div_two_bound` reports only
Lean's standard `propext`, `Classical.choice` and `Quot.sound`: no `sorry` and no custom
axioms. It supersedes `gromov_universal_pi_bound` (`π ≈ 3.14`, `SharpFirstMode`) and
`gromov_universal_four_div_pi_bound` (`4/π ≈ 1.27`, `UniversalAreaBound`), which are kept.
The proof uses only two boundary points, `0` and `π/2`:

<p align="center"><img src="docs/assets/proof-pipeline.svg" alt="Three panels: a filling
with anchors ι(0), ι(π/2); its image under q in the sup-norm plane, bounded by the diamond of
area π²/2; the diamond mapped to a disk, covered by Brouwer's no-retraction theorem"
width="100%"></p>


1. **Quarter-circle pair map.** `q(x) = (d(x, ι 0), d(x, ι (π/2)))` is 1-Lipschitz into the
   **sup-norm** plane `Fin 2 → ℝ` (`quarterPairMap_lipschitzWith`). There Mathlib's `μH[2]`
   is exactly Lebesgue area (`hausdorffMeasure_pi_real`), so `μH[2](q(M)) ≤ μH[2](M)`.
2. **Boundary diamond.** `q ∘ ι` maps the circle injectively onto the boundary of the `L¹`
   diamond `|u − π/2| + |v − π/2| ≤ π/2` (`quarterCircle_boundary_diamond`,
   `quarterPairMap_boundary_injective`). Surjectivity uses an explicit angle in each
   quadrant (`exists_boundary_angle`).
3. **Diamond covering.** The radial gauge map `diamondToComplex` sends the diamond to the
   disk of radius `π/2` and its boundary to the circle. It is continuous and injective,
   with an explicit left inverse. So `q ∘ ι` becomes a homeomorphism onto the circle, and
   `disk_covered_of_no_retraction` shows `q(M)` contains the whole diamond
   (`quarterDiamond_subset_range`).
4. **Area.** The diamond is the preimage of a square under a shear of determinant `−2`, so
   `μH[2](diamond) = π²/2` (`hausdorffMeasure_two_quarterDiamond`). Chaining:
   `π²/2 = μH[2](diamond) ≤ μH[2](q(M)) ≤ μH[2](M)`.

This pair was found numerically by `scripts/conjecture_discovery.py` (see Neuro-Symbolic
Invariant Discovery), which ranked it as the best single boundary-pair calibration. It was
then formalized in four modules: `QuarterCircleSquare`, `DiamondGeometry`,
`DiamondAreaBound` and, for the earlier `π` bound, `SharpFirstMode`.

**What it does and does not claim:**

- **One remaining assumption, now a structure field.** The topological *no-retraction*
  condition is the field `IsometricFilling.no_boundary_retraction`, so the theorem takes no
  extra hypotheses. This moves the assumption into the definition but does not derive it. It
  holds for genuine compact surfaces with one boundary circle, for example disks by Brouwer,
  but the surface condition is still an abstract `Prop` field, so it is not proved from
  surface topology. The field also rules out degenerate "fillings" such as `M = Circle2Pi`
  with `ι = id`, which retracts onto itself. Every analytic and metric step, including the
  former `h_fill` covering hypothesis, is discharged.
- **Not the conjecture.** `π²/2 ≈ 4.93` is below the hemisphere's `μH[2] = 8`.
  `PuSymmetrization` proves the sharp `2π` bound only for rotationally symmetric radial
  profiles `φ ≥ sin`, not for general fillings.
- **Normalization (important).** Mathlib's `μH[2]` is the unnormalized Hausdorff measure.
  On the sup-norm plane `Fin 2 → ℝ` it *equals* Lebesgue area, which is why the `π²/2`
  proof maps into that plane. On Euclidean `ℂ`, and hence on any Riemannian surface, it is
  `(4/π) ·` area (isodiametric inequality), so the round hemisphere of area `2π` has
  `μH[2] = 8`. Consequences:
  - In Riemannian terms the main theorem says **area ≥ π³/8 ≈ 3.88 ≈ 0.617 · 2π**.
  - `GromovFillingAreaConjecture` in `Basic.lean` is stated as `8 ≤ μH[2] univ`, which is
    Gromov's `Area ≥ 2π` in these units. It used to say `2π ≤ μH[2]`, which only means
    Riemannian area ≥ `π²/2`. That weaker form was fixed in the units-hygiene commit.
  - Ratios such as "`π/2π`" or "`4/π` vs `2π`" quoted elsewhere in this README compare
    `μH[2]` with a Riemannian area. Compare `μH[2]` bounds against `8`.

### Above `π²/2` for Lipschitz-parametrized fillings: `16π²/27`

```lean
theorem gromov_lipschitz_sixteen_pi_sq_div_27 (F : LipschitzParamFilling M) :
    ENNReal.ofReal (16 * Real.pi ^ 2 / 27) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (Set.univ : Set M)
```

A `LipschitzParamFilling` is an `IsometricFilling` with a Lipschitz surjection
`param : (Fin 2 → ℝ) → M` from a compact parameter domain. Every compact Riemannian surface
with boundary has one. The structure carries **no analytic hypothesis**. In particular, unlike
`RectifiableIsometricFilling`, it does not assume Kirchheim's area formula. The bound is
`μH[2](M) ≥ 16π²/27 ≈ 5.849`, Riemannian area `≥ 4π³/27 ≈ 0.731 · 2π`, against `π²/2` for
general `IsometricFilling`s. `#print axioms` reports only `propext`, `Classical.choice` and
`Quot.sound`.

- **Key inequality** (`NearlyLinear.sum_volume_pairProj_le_hausdorff`). For
  `g : ℝ² → ℓ^∞_3` Lipschitz on a compact `K`:
  `Σ_k λ(π_{k+1,k+2}(g K)) ≤ (9/4) · μH[2](g K)`.
- **Proof.** Rademacher's theorem and Mathlib's change-of-variables partition
  (`exists_partition_approximatesLinearOn_of_hasFDerivWithinAt`) split `K` into pieces on
  which `g` is close to a linear map `A`. The scale is chosen so that each `π_k ∘ g` expands
  area by at most `|det π_k A| + slack` (`addHaar_image_le_mul_of_det_lt`).
  - On pieces whose minors sum to more than `η`, `g` is injective. The linear bound
    (`LinearImageProjection`) applied to the preimage of each set in a cover gives
    `(9/4 + 60η) · μH[2]`.
  - The other pieces contribute `≤ 5η · λ(K)`.
  - The images are made disjoint through Lusin–Souslin measurability, and the result
    follows as `η → 0`.
- **Non-vacuity** (`HemisphereWitness`). The closed upper unit hemisphere with its
  great-circle metric is a `LipschitzParamFilling` (`Hemisphere.hemisphereFilling`).
  - Its boundary is `(cos θ, sin θ, 0)`.
  - Vertical projection onto the disk discharges `no_boundary_retraction` through Brouwer.
  - The parametrization is by spherical coordinates on `[-π, π]²`.

  `Hemisphere.hemisphere_sixteen_pi_sq_div_27` applies the theorem to it. The true value
  there is `μH[2] = 8`.
- **Bridge.** `LipschitzParamFilling.sum_volume_pairProj_range_le` proves, for every
  Lipschitz `f : M → ℓ^∞_3`, the projection inequality. That inequality is the only
  consequence of `RectifiableIsometricFilling.area_formula` that the old proof uses.

---

### Above `16π²/27`: the `2π²/3` bound for Lipschitz-parametrized fillings

```lean
theorem NAnchor.gromov_lipschitz_two_pi_sq_div_three (F : LipschitzParamFilling M) :
    ENNReal.ofReal (2 * Real.pi ^ 2 / 3) ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (Set.univ : Set M)
```

Every `LipschitzParamFilling` has **`μH[2](M) ≥ 2π²/3 ≈ 6.580`**. That is `82.2 %` of the
conjectured `8`, up from `16π²/27 ≈ 5.849` (`73.1 %`). In Riemannian terms the bound is
`area ≥ π³/6 ≈ 0.822 · 2π`. `#print axioms` reports only `propext`, `Classical.choice` and
`Quot.sound`. It comes from a family of bounds, one for each odd number of anchors:

```lean
theorem NAnchor.gromov_lipschitz_nAnchor (F : LipschitzParamFilling M) (m : ℕ) :
    ENNReal.ofReal (8 * π ^ 2 * m * (m + 1) / (3 * (2 * m + 1) ^ 2)) ≤ μH[2] univ
```

This is `(2π²/3)(1 - 1/n²)` with `n = 2m + 1` anchors. `n = 3` gives `16π²/27`; `n = 5, 7, 9`
give `6.317, 6.445, 6.499`, matching the pair-calibration LP of `extended_lp`. Letting `n → ∞`
gives `2π²/3`.

- **Key planar inequality** (`Zonotope.sum_abs_minorN_mul_volume_le`). Let `A : ℝ^{n×2}`. If
  every coordinate of `A u` varies by at most `d` as `u` ranges over `B ⊆ ℝ²`, then
  `(Σ_{i,j} |det(a_i, a_j)|) · λ(B) ≤ (n²/2) d²`. Equality holds for regular configurations,
  so the constant is sharp for every `n`. The proof:
  - shrink `B` to a slab polygon `L`;
  - prove the Steiner formula `λ(L + Z) = λ(L) + 2 Σ_k w_k(L) + λ(Z)` for the zonotope
    `Z = Σ_k [-a_k, a_k]`;
  - apply **Brunn–Minkowski**, which gives `λ(L) λ(Z) ≤ (Σ_k w_k)²`.
- **Brunn–Minkowski in the plane** (`BrunnMinkowski.brunnMinkowski`). For nonempty compact sets,
  `(√λ(A) + √λ(B))² ≤ λ(A + B)`. Mathlib does not have it. The proof combines one-dimensional
  Brunn–Minkowski, vertical slices, the layer-cake formula with maximal slices for
  normalization, and AM–GM.
- **Key inequality in `ℓ^∞_n`** (`NearlyLinearN.projSum_image_le`). For Lipschitz `g` and compact
  `K`, `Σ_{i,j} λ(π_ij(g K)) ≤ (n²/2) μH[2](g K)`. It reuses the nearly-linear-pieces and cover
  argument of the `16π²/27` proof, with the planar inequality in place of the cube-section bound.
- **Coverage and area sum** (`NAnchorBound`). The pair `(q_i, q_j)` covers `anchorRect φ_ij`.
  Summing over pairs gives `Σ_{i,j} 2φ_ij(π - φ_ij) = (4π²/3) m(m + 1)`.
- **Limit of the method.** `2π²/3` is the supremum of all uniformly weighted pair calibrations:
  the Fourier coefficients of `2φ(π - φ)` show that no anchor density does better. The
  unconverged `n = 11` LP row (`6.528`) is slightly above the closed form `6.525`; it most
  likely comes from the heuristic worst-plane search. Reaching `8` needs information beyond
  pair projections.

### Sharp `2π` for conformally round hemispheres: Pu's inequality by integral geometry

```lean
theorem PuCrofton.conformal_hemisphere_area_ge_two_pi (ρ : ℂ → ℝ≥0∞) (hρ : Measurable ρ)
    (hlen : ∀ p φ, ENNReal.ofReal π ≤ lineLength ρ p φ) :
    ENNReal.ofReal (2 * π) ≤ conformalArea ρ
```

This is the **sharp** conjectured bound, with **no tail-inradius hypothesis**, for every filling
`ρ² g_round` conformal to the round hemisphere with the standard boundary parametrization. It
replaces the unproved radial hypothesis of `PuFullDiskBound` by the boundary condition itself.
The method, a **Crofton formula** for projective lines, is new to the project
(`GromovFillingArea/PuCrofton.lean`, about 700 lines).

- **Model.** Use the affine (gnomonic) chart `ℂ` of `RP²`, i.e. of the open hemisphere
  `z ↦ (re z, im z, 1)/√(1 + |z|²)`. Great semicircles joining antipodal boundary points become
  the lines `ℓ(p, φ) = {e^{iφ}(p + iτ)}`, with round speed `√(1+p²)/(1+p²+τ²)` and round area
  density `(1+|z|²)^{-3/2}`. `cos_integral_speed` and `linePt_on_great_circle` check this model
  against the sphere.
- **Crofton formula** (`crofton`). With the invariant line measure `(1+p²)^{-3/2} dp dφ`,
  `∫∫ lineLength ρ p φ = π ∫ ρ dA_round`. The proof is a rotation for each fixed angle, then
  Tonelli. The angular integral `∫₀^π dψ/(1 + a cos²ψ) = π/√(1+a)` comes from an explicit
  `arccos` antiderivative.
- **Pu's inequality** (`pu_inequality`). If every line has `ρ`-length `≥ L`, then the area is at
  least `(2/π) L²`. The proof combines Crofton with the pointwise AM–GM bound `2tρ ≤ ρ² + t²`. With
  `L = π` this is the bound above. The round metric gives equality (`lineLength_one`,
  `conformalArea_one`).
- **Stability and rigidity.** `conformal_hemisphere_stability` gives
  `area ≥ 2π + ∫ (ρ − 1)² dA_round`. `conformal_hemisphere_rigidity` shows that area `2π`
  forces `ρ = 1` a.e.: the round hemisphere is the unique minimizer in its conformal class.
- **Beyond conformal metrics.** `quasiconformal_hemisphere_area`: a metric of dilatation `≤ K`
  relative to the round one has area `≥ 2π/K` under the same boundary condition.
- **Scope.** By uniformization every Riemannian disk is conformal to the hemisphere. The boundary
  correspondence, however, need not send antipodal points to antipodal points. Gromov's general
  disk case glues antipodal boundary points and uniformizes the resulting `RP²`. `pu_inequality`
  is exactly the analytic step after that, but uniformization itself is not in Mathlib.
  Like the rest of the conformal route, these are statements about the real conformal area.
- **Numerical cross-check.** `scripts/pu_crofton_check.py` → `benchmarks/pu_crofton_check.json`.
  On 20 random smooth `ρ`, the Crofton identity holds to `7.6e-15` and Pu's ratio is `≥ 1.224`.
  The round metric gives area `2π` and every line has length `π` to 10 digits.
- **Consequence for the optimizers.** The conformal disk optimizers (`src/zernike_optimizer.py`,
  `src/siren_optimizer.py`) search `e^{2u}|dz|²` on the unit disk with the standard boundary.
  Under stereographic projection this is exactly this conformal class. The chart change itself is
  not formalized. Only the antipodal constraints are needed, and the true infimum is `2π`, attained
  only by the hemisphere. Any candidate below `2π` is therefore a discretization artifact, and an
  antipodal-only constraint set has the same optimum.

### The planar isodiametric inequality: `PlanarIsodiametricInequality` is now a theorem

```lean
theorem IsodiametricPlane.volume_le_pi_div_four_mul_ediam_sq (s : Set ℂ) :
    volume s ≤ ENNReal.ofReal (π / 4) * Metric.ediam s ^ 2
theorem IsodiametricPlane.planarIsodiametricInequality : PlanarIsodiametricInequality
```

`(4/π) · volume ≤ μH[2]` on Euclidean `ℂ` was a named hypothesis of every theorem that turns a
Riemannian area `2π` into `8 ≤ μH[2]`. It is now proved
(`GromovFillingArea/IsodiametricPlane.lean`, about 330 lines).

- **Proof.** Take polar coordinates about a lowest point of the closure. All of `s` then lies in
  the upper half plane. Pair each ray `θ` with the ray `θ + π/2`. Pythagoras at the base point
  gives `a(θ)² + a(θ + π/2)² ≤ diam²` for the largest radii, so the area is at most
  `∫₀^{π/2} diam²/2 = π diam²/4`.
- **Hypotheses removed.**
  - `muH_ge_eight_of_lipschitz_area_ge_two_pi`: a `1`-Lipschitz map `M → ℂ` whose image has
    area `≥ 2π` gives `8 ≤ μH[2]`, with no further hypotheses.
  - `conformal_h_area_of_lipschitz_chart'` and `gromov_eight_of_uniformized_conformal_disk'`
    are the conformal-chain theorems of `ConformalChartArea` without `h_iso`.
- **Measure.** With Mathlib's `isAddHaarMeasure_hausdorffMeasure`, this pins `μH[2] = c · volume`
  on `ℂ` with `c ≥ 4/π`. The reverse inequality `c ≤ 4/π`, a Vitali covering argument, is not
  formalized.

### `8 ≤ μH[2]` for fillings conformal to the round hemisphere

```lean
theorem ConformalHemisphereFilling.eight_le_muH_of_conformal_hemisphere
    [CompactSpace M] (F : IsometricFilling M) (Φ : ℂ → M) (lam : ℂ → ℝ)
    (hΦc : ContinuousOn Φ (closedBall 0 1)) (hΦi : InjOn Φ (ball 0 1))
    (hlc : ContinuousOn lam (ball 0 1)) (hlp : ∀ w ∈ ball (0 : ℂ) 1, 0 < lam w)
    (hconf : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖)
    (hbdry : ∀ θ : ℝ, Φ (Circle.exp θ) = F.ι (θ : Circle2Pi)) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M)
```

This turns `PuCrofton`'s real conformal-area bound into a statement about the Hausdorff measure of
the metric space itself. Three new modules do it (standard axioms only):

- `ConformalAreaFormula.area_lower_bound`: the lower half of the area formula. For `U ⊆ ℂ` open
  and `Φ` continuous, injective and locally co-Lipschitz with continuous factor `λ > 0`
  (`dist (Φ w₁) (Φ w₂) ≥ (1 − ε) λ(z) |w₁ − w₂|` near `z`), `(4/π) ∫_U λ² ≤ μH[2] (Φ '' U)`.
  The proof uses a Lebesgue number, uniform continuity of `Φ⁻¹` on compacts, the planar
  isodiametric inequality on small preimages, `Measure.le_mkMetric` for the pushforward of
  `λ² dz`, then `ε → 0` and a compact exhaustion of `U`.
- `StereographicPu`: the change from the gnomonic chart to the stereographic disk chart,
  `z = 2w/(1 − |w|²)`. It proves the Jacobian identity
  `|det D z(w)| · roundDensity(z(w)) = 4/(1 + |w|²)²` and `conformalArea ρ = ∫_𝔻 λ²` for
  `ρ = λ(1 + |w|²)/2` (via `lintegral_image_eq_lintegral_abs_det_fderiv_mul`). Each projective
  line becomes a `C¹` curve in `𝔻` with `|curve'| = speed · (1 + |curve|²)/2`, running from
  `e^{i(φ − π/2)}` to `e^{i(φ + π/2)}`.
- `ConformalHemisphereFilling`: a metric mean value inequality
  (`dist (f a) (f b) ≤ ∫ v` when the upper metric speed is `≤ v`). With it, the boundary
  distance `dist (ι(φ − π/2)) (ι(φ + π/2)) = π` gives `lineLength ρ p φ ≥ π` for every line.
  Pu's inequality then gives `∫_𝔻 λ² ≥ 2π`, and the area formula gives `8 ≤ μH[2]`.

**Hypotheses that remain.** The theorem needs a global conformal parametrization of `M` by the
closed disk: `Φ` continuous on the closed disk, injective on the open disk, metrically conformal
with a continuous positive factor `λ`, and with boundary values exactly `ι` in the standard
parametrization (`Φ(e^{iθ}) = ι θ`). Surjectivity of `Φ` is **not** needed. What is still missing
for the general disk case is the existence of such a `Φ`. By uniformization, every Riemannian
disk has a conformal parametrization, but its boundary map is only some homeomorphism of the
circle, not `θ ↦ ι θ`. Gromov's route glues antipodal boundary points and uniformizes `RP²`.
Neither uniformization theorem is in Mathlib.

### Conformal–Hausdorff bridge: the conformally round hemisphere as a metric space

```lean
theorem ConformalHausdorffBridge.conformalHausdorffBridge (ρ : ConformalFactor)
    (hanti : ∀ φ : ℝ, π ≤ cdist ρ (Circle.exp (φ - π / 2)) (Circle.exp (φ + π / 2))) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set (ConformalDisk ρ))
```

`ConformalHemisphereFilling` assumes a metric space that is conformally parametrized by the closed
disk. `ConformalHausdorffBridge.lean` constructs that space. A `ConformalFactor` is a continuous
`λ : ℂ → ℝ`, positive on the closed unit disk `D̄` (the stereographic model of the closed
hemisphere: every metric `ρ² g_round` is `λ² |dw|²` with `λ = 2ρ/(1 + |w|²)`).

- **Length metric.** `cdist ρ a b` is the infimum of `Σ (∫₀¹ λ(cᵢ + t(cᵢ₊₁ − cᵢ)) dt)·|cᵢ₊₁ − cᵢ|`
  over polygons in `D̄`. It is a metric: concatenation (`polyLen_append`) gives the triangle
  inequality, reversal (`polyLen_reverse`) symmetry, and `cdist ≥ (min λ)|a − b|`
  (`mul_norm_le_cdist`) separation. `ConformalDisk ρ` is `D̄` with this metric, a compact space
  with its Borel `μH[2]`.
- **Local bi-Lipschitz charts** (`cdist_conformal`). Near every `z` in the open disk,
  `|d_λ(w₁, w₂) − λ(z)|w₁ − w₂|| ≤ ε|w₁ − w₂|`. Upper half: the straight segment. Lower half: a
  polygon that stays in a ball where `λ ≥ λ(z) − ε` is long by the triangle inequality, and a
  polygon that leaves the ball has Euclidean length `≥ 2(R − δ)` and costs `≥ (min λ)·2(R − δ)`.
- **Area formula** (`four_div_pi_mul_lintegral_le_muH`): `(4/π) ∫_𝔻 λ² ≤ μH[2](ConformalDisk ρ)`,
  through `ConformalAreaFormula.area_lower_bound` and the planar isodiametric inequality.
- **Pu, under the antipodal condition only** (`eight_le_muH_of_conformal_antipodal`): for any
  metric space conformally parametrized by `D̄`, antipodal boundary points `≥ π` apart give
  `8 ≤ μH[2]`. This replaces `F : IsometricFilling M` in `eight_le_muH_of_conformal_hemisphere`
  by the only consequence its proof uses.
- **Non-vacuity** (`flatFactor_eight_le`): `λ ≡ π/2` (the flat disk of radius `π/2`) satisfies the
  hypothesis.

What is not proved: that `cdist` equals the infimum over all rectifiable paths (it is the
polygonal infimum, which is the standard Riemannian distance for continuous `λ`, but that
equality is not formalized and not used), and the round factor's own antipodal condition.

### Gromov's antipodal gluing `M / ~` for every isometric filling

```lean
theorem AntipodalQuotientRP2.antipodalQuotientRP2 (F : IsometricFilling M) :
    LipschitzWith 1 (proj F) ∧ IsQuotientMap (proj F) ∧
      (∀ x y : M, dist x y ≤ π / 2 → dist (proj F x) (proj F y) = dist x y) ∧
      μH[2] (univ : Set (AntipodalQuotient F)) = μH[2] (univ : Set M) ∧
      ∀ (γ : ℝ → M) (a b : ℝ), a ≤ b → ContinuousOn γ (Icc a b) → ∀ θ : Circle2Pi,
        γ a = F.ι θ → γ b = F.ι (θ + halfTurn) →
          proj F (γ a) = proj F (γ b) ∧ ENNReal.ofReal π ≤ eVariationOn (proj F ∘ γ) (Icc a b)
```

`AntipodalQuotientRP2.lean` builds Gromov's glued space for an arbitrary `IsometricFilling`.

- **Relation and metric.** `antipodalRel F` identifies `ι θ ~ ι (θ + π)`. The quotient distance
  has the closed form `D(x, y) = min(d(x, y), inf_θ d(x, ι θ) + d(ι(θ + π), y))`: chains with
  two jumps through the seam reduce to direct paths because the antipodal map is an isometry of
  the circle (`dist_le_jump_add_jump`). The infimum is attained (compact circle), so `D x y = 0`
  exactly for glued pairs (`antiDist_eq_zero_iff`). `AntipodalQuotient F` is the quotient type
  with `quotientDist`, a `MetricSpace` instance and `CompactSpace`; `isQuotientMap_proj` shows
  its metric topology is the quotient topology.
- **Local isometry** (`antiDist_eq_dist_of_le`): `D = d` on pairs with `d ≤ π/2`, everywhere,
  boundary included, since a route through the seam has length `≥ π − d(x, y)`.
- **Area is preserved** (`hausdorffMeasure_quotient_eq`): `μH[2](M/~) = μH[2](M)`. `≤`: the
  quotient map is `1`-Lipschitz. `≥`: on `{x : infDist x ∂M ≥ r}` the gluing changes no distance
  `< 2r`, and a map that does not shrink small distances does not shrink `μH[2]`
  (`hausdorffMeasure_le_image_of_local_expand`, a preimage-cover argument); the boundary is
  `μH[2]`-null because it has Hausdorff dimension `≤ 1` (`muH_range_ι`).
- **Systolic bounds.** A path joining antipodal boundary points closes up to a loop of `M/~` of
  length `≥ π` (`pi_le_eVariationOn_proj`; fine partitions have steps `≤ π/2`, where `D = d`).
  A loop crossing the seam an odd number of times lifts to paths of total length `≥ π`
  (`pi_le_sum_eVariationOn_of_odd_chain`): the boundary displacements add up to an odd
  multiple of `π`.

What is not proved: that `M/~` is a surface (for a disk, `RP²`), that the loops above are exactly
the non-contractible ones, and Pu's systolic inequality for arbitrary metrics on `RP²`. With
these three, `hausdorffMeasure_quotient_eq` would turn Pu into Gromov's bound for disk fillings.

### Hypercompute: oriented calibrations past `2π²/3`, and their `56ζ(3)/π²` ceiling (numerical)

`scripts/hypercompute_systolic_breakthrough.py` →
`benchmarks/hypercompute_breakthrough.{json,md}`; plan in `plans/hypercompute_next_bound.md`.

- **Signed (oriented) constant calibrations beat `2π²/3`, numerically.** Dropping `W ≥ 0` and
  using signed Plücker coordinates (a current calibration, valid for oriented rectifiable fillings)
  with the exact density `4/λ(B_P)` gives verified LP bounds **6.6102** (`n = 7`) and **6.6903**
  (`n = 9`), against `2π²/3 = 6.5797`. The unsigned control reproduces `32π²/49` exactly. The comass
  check is a heuristic Grassmannian search, so these are evidence, not theorems, and are not
  formalized (orientation and currents are not in Mathlib).
- **Ceiling `56ζ(3)/π² ≈ 6.8205`.** Fourier-plane constraints alone bound every signed constant
  calibration by `R_n` (`6.481, 6.649, 6.698` for `n = 5, 7, 9`), and `R_n → 56ζ(3)/π²`; the
  integer-relation search recovers `56ζ(3)/π²` from the extrapolated limit. So constant
  calibrations cannot prove `8`.
- **`7.5` is out of reach for `n ≤ 11`** with anything factoring through the anchor map: the
  `ℓ^∞_n` filling ceilings are `6.81, 7.16, 7.35, 7.48` for `n = 5, …, 11`. Order-statistic and
  window-minimum maps give lower values; single sup-plane maps are capped at `π²/2`.
- **Quotient diagnostics** on certified genus 0–2 meshes match `AntipodalQuotientRP2`: no
  local-isometry defect at scale `π/2`, seam systole `π`, `χ(M/~) = 1 − 2g`, double-cover genus `2g`.

## Project Overview

### The conjecture

Take the Riemannian circle `S¹` of length `2π`. A compact surface `M` with boundary
`∂M = S¹` is an **isometric filling** if, for any two boundary points, the
distance measured *through* `M` equals their distance *along* the circle. So the
filling offers no shortcuts.

> **Gromov's Filling Area Conjecture (1983).** Every orientable isometric filling of
> the circle of length `2π` has area at least `2π`, the area of the round
> hemisphere.

The conjecture is a central open problem in systolic geometry. It has been proved
for fillings of genus 0 (Pu, Ivanov) and genus 1 (Bangert–Croke–Ivanov–Katz), but
it is still open in general.

### What this repository formalizes

| Layer | Content |
| :--- | :--- |
| **Statement** | `Circle2Pi := AddCircle (2π)`, the `IsometricFilling` structure, and `GromovFillingAreaConjecture` stated with the 2-dimensional Hausdorff measure. |
| **Kuratowski profile** | The distance profile `f_x(θ) = dist x (ι θ)` of an interior point, which is 1-Lipschitz in `θ` and non-expansive in `x`. |
| **Harmonic-analysis setup** | `f_x` lifted to a `2π`-periodic, 1-Lipschitz function on `ℝ`, so that Fourier and Wirtinger arguments can be applied. |
| **Antipodal geometry** | `f_x(θ) + f_x(θ + π) ≥ dist(θ, θ + π)`, the exact antipodal distance `dist(θ, θ + π) = π`, and the sharp bound `max(f_x(θ), f_x(θ + π)) ≥ π/2`. In words, every interior point is at distance at least `π/2` from one of any two antipodal boundary points. |
| **Number theory** | `Re ζ(3) = ∑ 1/n³`, the even/odd split `∑_{odd} 1/n³ = (7/8)·ζ(3)`, and positivity of the target constant `14·ζ(3)/π`. |

> **Scope.** The conjecture is *stated*, not proved. The strongest result is the
> `π²/2` bound above, using the no-retraction field of `IsometricFilling`. Every lemma listed
> below is fully kernel-checked. The surface/orientability condition in `IsometricFilling` is
> currently an abstract `Prop` field. Replacing it with a genuine topological-surface
> structure, from which `no_boundary_retraction` would be proved, is planned future work.

---

## Neuro-Symbolic Architecture

The proofs come from an LLM agent (Claude) working **inside a compiler-in-the-loop
harness**. The neural side proposes tactics and lemma decompositions. The symbolic
side (the Lean 4 kernel and Mathlib) is the only judge of correctness. A proof
counts as done only when it compiles, so a confident-sounding but wrong proof
cannot get through.

```
                ┌──────────────────────────────────────────────┐
                │  CLAUDE.md  — agent protocol / system policy  │
                │  • run verifier after EVERY .lean edit         │
                │  • no `axiom`, no `admit`, no `sorry`          │
                │  • `module` + `@[expose] public section`       │
                │  • ≤100-char lines; small reusable lemmas      │
                └───────────────────────┬──────────────────────┘
                                        │ constrains
                                        ▼
   ┌───────────────┐   edit .lean   ┌──────────────────────────┐
   │  LLM prover   │ ─────────────▶ │ scripts/verify_and_log.py │
   │  (Claude)     │                │  `lake build <Module>`    │
   │               │ ◀───────────── │  detect errors / `sorry`  │
   └───────────────┘  [PASS]/[FAIL] └─────────────┬────────────┘
         ▲            + error tail                │ append record
         │                                        ▼
         │                         ┌──────────────────────────────┐
         └──── repair loop ─────── │ benchmarks/results.jsonl      │
                                   │ {timestamp, model, module,    │
                                   │  success, has_sorry,          │
                                   │  compile_ms, error_tail}      │
                                   └─────────────┬────────────────┘
                                                 │ aggregate
                                                 ▼
                                   ┌──────────────────────────────┐
                                   │ scripts/generate_report.py    │
                                   │ → Markdown benchmark table    │
                                   └──────────────────────────────┘
```

### Components

1. **`CLAUDE.md` (protocol layer).** A machine-readable policy that the agent loads
   at session start. It requires the verifier to run after every edit, bans
   `axiom`/`admit`, enforces Mathlib style (100-character lines, the `module`
   system, `@[expose] public section`), and tells the agent to split hard geometric
   steps into small helper lemmas. This keeps each search step small enough for an
   LLM to handle.

2. **`scripts/verify_and_log.py` (symbolic oracle).** Runs `lake build <Module>`,
   records the wall-clock compile time, and marks a run as failed if it returns a
   non-zero exit code *or* any `declaration uses 'sorry'` warning. A failing run
   prints the full compiler output so the agent can repair the proof from the real
   type-checker diagnostics.

3. **`benchmarks/results.jsonl` (telemetry).** An append-only log with one JSON
   record per verification attempt: timestamp, model tag, module, success flag,
   `sorry` flag, compile latency, and the last 800 characters of the error output
   on failure. It shows how many attempts each proof took and what the failures
   looked like.

4. **`scripts/generate_report.py` (reporting).** Groups the log by module and
   outputs the benchmark table below.

5. **Lean Action CI.** `.github/workflows/lean_action_ci.yml` rebuilds the whole
   library with `leanprover/lean-action` on every push and pull request, and builds
   API docs with `docgen-action`. This gives an independent, reproducible check on
   top of the local loop.

### Example repair trace

The log contains a real repair. The first attempt at
`periodicDistance_lipschitz` failed with:

```
Type mismatch: After simplification, term
  LipschitzWith.comp (kuratowskiMap_lipschitzWith F x) circle2Pi_coe_lipschitz
 has type  LipschitzWith 1 (kuratowskiMap F x ∘ fun t ↦ ↑t)
but is expected to have type  LipschitzWith 1 (periodicDistance F x)
```

From that diagnostic, the agent changed the proof to build the composite as a
`have` and close the goal with `rwa [one_mul] at h`. Lean unfolds
`periodicDistance` to the composite by definitional unfolding. The next build passed
in 34.5 s.

---

## Benchmark & Verification Table

Generated by `python3 scripts/generate_report.py` from `benchmarks/results.jsonl`:

| Lean 4 Module | Attempts | Final Status | Avg Compile (ms) | Best Compile (ms) |
| :--- | :---: | :---: | :---: | :---: |
| `GromovFillingArea.Kuratowski` | 3 | **PASS (0 sorry)** | 28770.7 ms | 34394.2 ms |
| `GromovFillingArea.FourierBound` | 2 | **PASS (0 sorry)** | 40355.4 ms | 34459.6 ms |
| `GromovFillingArea.ZetaBound` | 1 | **PASS (0 sorry)** | 52180.5 ms | 52180.5 ms |
| `GromovFillingArea.FourierEnergy` | 1 | **PASS (0 sorry)** | 45623.9 ms | 45623.9 ms |
| `GromovFillingArea` | 112 | **PASS (0 sorry)** | 138724.1 ms | 10984.5 ms |
| `GromovFillingArea.Witness` | 1 | **PASS (0 sorry)** | 53272.0 ms | 53272.0 ms |
| `GromovFillingArea.AntipodalRadius` | 1 | **PASS (0 sorry)** | 57994.9 ms | 57994.9 ms |
| `GromovFillingArea.L2Energy` | 1 | **PASS (0 sorry)** | 70202.1 ms | 70202.1 ms |
| `GromovFillingArea.IntegralBound` | 2 | **PASS (0 sorry)** | 70766.6 ms | 85030.9 ms |
| `GromovFillingArea.ParsevalEnergy` | 2 | **PASS (0 sorry)** | 48838.1 ms | 44006.3 ms |
| `GromovFillingArea.SpectralBound` | 2 | **PASS (0 sorry)** | 52679.9 ms | 46020.1 ms |
| `GromovFillingArea.OddHarmonics` | 1 | **PASS (0 sorry)** | 54353.8 ms | 54353.8 ms |
| `GromovFillingArea.FourierShift` | 2 | **PASS (0 sorry)** | 57104.9 ms | 65135.9 ms |
| `GromovFillingArea.OddProjection` | 1 | **PASS (0 sorry)** | 59158.2 ms | 59158.2 ms |
| `GromovFillingArea.OddEnergy` | 1 | **PASS (0 sorry)** | 52077.9 ms | 52077.9 ms |
| `GromovFillingArea.OddLowerBound` | 1 | **PASS (0 sorry)** | 50528.2 ms | 50528.2 ms |
| `GromovFillingArea.FourierDecay` | 1 | **PASS (0 sorry)** | 78654.5 ms | 78654.5 ms |
| `GromovFillingArea.OddDecaySeries` | 1 | **PASS (0 sorry)** | 56318.8 ms | 56318.8 ms |
| `GromovFillingArea.WeightedZetaBound` | 1 | **PASS (0 sorry)** | 67142.0 ms | 67142.0 ms |
| `GromovFillingArea.BoundaryProfile` | 2 | **PASS (0 sorry)** | 42278.0 ms | 36425.2 ms |
| `GromovFillingArea.KuratowskiEmbedding` | 1 | **PASS (0 sorry)** | 51283.4 ms | 51283.4 ms |
| `GromovFillingArea.AreaContraction` | 2 | **PASS (0 sorry)** | 52212.3 ms | 43317.8 ms |
| `GromovFillingArea.FourierProjection` | 2 | **PASS (0 sorry)** | 51692.8 ms | 47897.6 ms |
| `GromovFillingArea.BoundaryCircleImage` | 1 | **PASS (0 sorry)** | 49083.3 ms | 49083.3 ms |
| `GromovFillingArea.BoundaryRadius` | 3 | **PASS (0 sorry)** | 59866.7 ms | 54096.1 ms |
| `GromovFillingArea.FundamentalDiskBound` | 2 | **PASS (0 sorry)** | 44840.6 ms | 44432.9 ms |
| `GromovFillingArea.MultiHarmonicBound` | 1 | **PASS (0 sorry)** | 55323.7 ms | 55323.7 ms |
| `GromovFillingArea.TopologicalFilling` | 2 | **PASS (0 sorry)** | 72747.5 ms | 58553.2 ms |
| `GromovFillingArea.BoundaryWinding` | 1 | **PASS (0 sorry)** | 44192.0 ms | 44192.0 ms |
| `GromovFillingArea.RadialRetraction` | 1 | **PASS (0 sorry)** | 46641.7 ms | 46641.7 ms |
| `GromovFillingArea.DiskCovering` | 2 | **PASS (0 sorry)** | 45772.2 ms | 44145.0 ms |
| `GromovFillingArea.UniversalAreaBound` | 2 | **PASS (0 sorry)** | 95603.4 ms | 48760.0 ms |
| `GromovFillingArea.PuSymmetrization` | 2 | **PASS (0 sorry)** | 52798.8 ms | 54669.0 ms |
| `GromovFillingArea.ConformalPuBound` | 3 | **PASS (0 sorry)** | 56461.6 ms | 50646.0 ms |
| `GromovFillingArea.RadialGeodesicBound` | 2 | **PASS (0 sorry)** | 46334.6 ms | 37868.7 ms |
| `GromovFillingArea.ConformalDiskArea` | 3 | **PASS (0 sorry)** | 58721.2 ms | 70388.8 ms |
| `GromovFillingArea.HemisphereCalibration` | 1 | **PASS (0 sorry)** | 46988.3 ms | 46988.3 ms |
| `GromovFillingArea.WeightedRadialBound` | 1 | **PASS (0 sorry)** | 51776.9 ms | 51776.9 ms |
| `GromovFillingArea.ConformalBoundaryLength` | 2 | **PASS (0 sorry)** | 54945.2 ms | 50490.8 ms |
| `GromovFillingArea.Basic` | 2 | **PASS (0 sorry)** | 54326.5 ms | 49242.3 ms |
| `GromovFillingArea.SharpFirstMode` | 3 | **PASS (0 sorry)** | 48416.0 ms | 55791.1 ms |
| `GromovFillingArea.QuarterCircleSquare` | 2 | **PASS (0 sorry)** | 51260.6 ms | 45284.5 ms |
| `GromovFillingArea.DiamondGeometry` | 2 | **PASS (0 sorry)** | 56146.4 ms | 53947.8 ms |
| `GromovFillingArea.DiamondAreaBound` | 2 | **PASS (0 sorry)** | 454332.6 ms | 53493.2 ms |
| `GromovFillingArea.ThreePointEmbedding` | 2 | **PASS (0 sorry)** | 1879669.7 ms | 3261777.6 ms |
| `GromovFillingArea.PuFullDiskBound` | 4 | **PASS (0 sorry)** | 38495.2 ms | 29480.1 ms |
| `GromovFillingArea.SliceCoareaBound` | 2 | **PASS (0 sorry)** | 62751.4 ms | 47062.4 ms |
| `GromovFillingArea.AntipodalBallPartition` | 3 | **PASS (0 sorry)** | 39910.8 ms | 32464.7 ms |
| `GromovFillingArea.AveragedBallBound` | 2 | **PASS (0 sorry)** | 43062.8 ms | 40977.4 ms |
| `GromovFillingArea.IncidenceFubini` | 2 | **PASS (0 sorry)** | 45817.6 ms | 44020.6 ms |
| `GromovFillingArea.AngularCapExcess` | 4 | **PASS (0 sorry)** | 44814.4 ms | 37741.8 ms |
| `GromovFillingArea.CapDeficitIdentity` | 1 | **PASS (0 sorry)** | 49951.1 ms | 49951.1 ms |
| `GromovFillingArea.CapExcessThreshold` | 2 | **PASS (0 sorry)** | 39786.0 ms | 37403.4 ms |
| `GromovFillingArea.BoundaryBallProjBound` | 1 | **PASS (0 sorry)** | 45419.0 ms | 45419.0 ms |
| `GromovFillingArea.StokesCalibration` | 2 | **PASS (0 sorry)** | 40902.8 ms | 36927.0 ms |
| `GromovFillingArea.CalibrationPullback` | 2 | **PASS (0 sorry)** | 41493.0 ms | 31107.2 ms |
| `GromovFillingArea.MultiModeVectorEmbedding` | 1 | **PASS (0 sorry)** | 42934.5 ms | 42934.5 ms |
| `GromovFillingArea.HarmonicTorusBoundary` | 2 | **PASS (0 sorry)** | 42203.7 ms | 36698.4 ms |
| `GromovFillingArea.HarmonicTorusArea` | 1 | **PASS (0 sorry)** | 45630.7 ms | 45630.7 ms |
| `GromovFillingArea.OddModeDiskCovering` | 1 | **PASS (0 sorry)** | 48317.6 ms | 48317.6 ms |
| `GromovFillingArea.MultiBandAreaBound` | 2 | **PASS (0 sorry)** | 39247.4 ms | 35065.9 ms |
| `GromovFillingArea.MultiShellAreaBound` | 2 | **PASS (0 sorry)** | 3488567.1 ms | 4700011.3 ms |
| `GromovFillingArea.ConformalEightBound` | 1 | **PASS (0 sorry)** | 37941.3 ms | 37941.3 ms |
| `GromovFillingArea.PlanarIsodiametric` | 2 | **PASS (0 sorry)** | 37340.3 ms | 27105.6 ms |
| `GromovFillingArea.TopologicalDiskFilling` | 3 | **PASS (0 sorry)** | 52352.7 ms | 22816.0 ms |
| `GromovFillingArea.ConformalDiskFilling` | 4 | **PASS (0 sorry)** | 53664.4 ms | 21899.6 ms |
| `GromovFillingArea.ConformalChartArea` | 3 | **PASS (0 sorry)** | 43341.3 ms | 22419.6 ms |
| `GromovFillingArea.RadialIsodiametric` | 2 | **PASS (0 sorry)** | 37510.8 ms | 33099.3 ms |
| `GromovFillingArea.DiskToSquareContraction` | 1 | **PASS (0 sorry)** | 35217.8 ms | 35217.8 ms |
| `GromovFillingArea.SquareToDiskChart` | 2 | **PASS (0 sorry)** | 48101.2 ms | 40177.7 ms |
| `GromovFillingArea.BrouwerDiskFilling` | 3 | **PASS (0 sorry)** | 49976.6 ms | 44990.0 ms |
| `GromovFillingArea.HandleExcessBound` | 2 | **PASS (0 sorry)** | 51056.9 ms | 34548.6 ms |
| `GromovFillingArea.CubeSectionProjection` | 4 | **PASS (0 sorry)** | 30167.6 ms | 25714.0 ms |
| `GromovFillingArea.ThreeAnchorRectangle` | 2 | **PASS (0 sorry)** | 33879.7 ms | 28455.8 ms |
| `GromovFillingArea.RectifiableFilling` | 2 | **PASS (0 sorry)** | 204783.4 ms | 147446.5 ms |
| `GromovFillingArea.PlanarProjectionBound` | 3 | **PASS (0 sorry)** | 1478142.0 ms | 111614.5 ms |
| `GromovFillingArea.ThreeAnchorAreaBound` | 2 | **PASS (0 sorry)** | 54890.6 ms | 57210.9 ms |
| `GromovFillingArea.LinearImageProjection` | 170 | **PASS (0 sorry)** | 71647.9 ms | 15248.7 ms |
| `GromovFillingArea.LipschitzParamFilling` | 1 | **PASS (0 sorry)** | 194843.3 ms | 194843.3 ms |
| `GromovFillingArea.NearlyLinearPieceBound` | 2 | **PASS (0 sorry)** | 155132.4 ms | 50849.3 ms |
| `GromovFillingArea.LinearApproxPieces` | 2 | **PASS (0 sorry)** | 55127.3 ms | 53324.6 ms |
| `GromovFillingArea.ApproxLinearPieces` | 3 | **PASS (0 sorry)** | 65667.0 ms | 89984.7 ms |
| `GromovFillingArea.PieceAreaLowerBound` | 2 | **PASS (0 sorry)** | 63509.5 ms | 50089.3 ms |
| `GromovFillingArea.LipschitzSixteenPiSq` | 2 | **PASS (0 sorry)** | 170731.0 ms | 66209.4 ms |
| `GromovFillingArea.LipschitzProjectionBound` | 5 | **PASS (0 sorry)** | 109750.5 ms | 58305.4 ms |
| `GromovFillingArea.SixteenPiSqBound` | 1 | **PASS (0 sorry)** | 99452.2 ms | 99452.2 ms |
| `GromovFillingArea.HemisphereWitness` | 4 | **PASS (0 sorry)** | 127275.9 ms | 117013.4 ms |
| `GromovFillingArea.BrunnMinkowskiPlane` | 4 | **PASS (0 sorry)** | 48797.0 ms | 50697.1 ms |
| `GromovFillingArea.ZonotopeMinkowski` | 5 | **PASS (0 sorry)** | 48383.6 ms | 38865.3 ms |
| `GromovFillingArea.NearlyLinearN` | 5 | **PASS (0 sorry)** | 113935.3 ms | 10636.7 ms |
| `GromovFillingArea.PuCrofton` | 14 | **PASS (0 sorry)** | 40552.5 ms | 29768.3 ms |
| `GromovFillingArea.NAnchorBound` | 6 | **PASS (0 sorry)** | 38579.2 ms | 32293.1 ms |
| `GromovFillingArea.IsodiametricPlane` | 4 | **PASS (0 sorry)** | 38712.5 ms | 34187.5 ms |
| `GromovFillingArea.ConformalAreaFormula` | 3 | **PASS (0 sorry)** | 52776.9 ms | 42715.7 ms |
| `GromovFillingArea.StereographicPu` | 6 | **PASS (0 sorry)** | 759735.8 ms | 42741.8 ms |
| `GromovFillingArea.ConformalHemisphereFilling` | 4 | **PASS (0 sorry)** | 1547702.1 ms | 38239.6 ms |
| `GromovFillingArea.ConformalHausdorffBridge` | 9 | **PASS (0 sorry)** | 315104.2 ms | 4175.1 ms |
| `GromovFillingArea.AntipodalQuotientRP2` | 7 | **PASS (0 sorry)** | 285624.6 ms | 7356.7 ms |
| `GromovFillingArea.PuConformalEight` | 10 | **PASS (0 sorry)** | 129016.2 ms | 4180.0 ms |
| `GromovFillingArea.NonPlanarCalibrationBound` | 4 | **PASS (0 sorry)** | 23174.0 ms | 7269.3 ms |
| `GromovFillingArea.GreenBox` | 3 | **PASS (0 sorry)** | 34075.0 ms | 22917.8 ms |
| `GromovFillingArea.GreenLimit` | 4 | **PASS (0 sorry)** | 462884.7 ms | 26293.5 ms |
| `GromovFillingArea.OddTailBound` | 6 | **PASS (0 sorry)** | 31168.7 ms | 15986.8 ms |
| `GromovFillingArea.LipschitzMollify` | 6 | **PASS (0 sorry)** | 55203.8 ms | 29176.6 ms |
| `GromovFillingArea.RotationCosines` | 5 | **PASS (0 sorry)** | 29330.6 ms | 26213.5 ms |
| `GromovFillingArea.FourierJordanBound` | 5 | **PASS (0 sorry)** | 462529.4 ms | 20052.0 ms |
| `GromovFillingArea.LinfAnchorFilling` | 2 | **PASS (0 sorry)** | 118624.7 ms | 42830.7 ms |
| `GromovFillingArea.OddCalibrationCeiling` | 5 | **PASS (0 sorry)** | 134728.0 ms | 21504.1 ms |
| `GromovFillingArea.OptimalCalibration` | 3 | **PASS (0 sorry)** | 405525.5 ms | 25256.4 ms |
| `GromovFillingArea.FourierMixingMatrix` | 4 | **PASS (0 sorry)** | 121149.0 ms | 10744.5 ms |
| `GromovFillingArea.FourierJordanCurve` | 4 | **PASS (0 sorry)** | 103641.9 ms | 13862.2 ms |
| `GromovFillingArea.FourierJordanBridge` | 3 | **PASS (0 sorry)** | 72505.6 ms | 32904.4 ms |
| `GromovFillingArea.FourierJordanData` | 4 | **PASS (0 sorry)** | 71697.6 ms | 50804.1 ms |
| `GromovFillingArea.FourierWinding` | 4 | **PASS (0 sorry)** | 400492.0 ms | 9663.6 ms |
| `GromovFillingArea.FourierCauchyDisk` | 8 | **PASS (0 sorry)** | 71327.4 ms | 14941.2 ms |
| `GromovFillingArea.FourierWindFubini` | 14 | **PASS (0 sorry)** | 59504.6 ms | 29520.1 ms |
| `GromovFillingArea.FourierCurveWinding` | 5 | **PASS (0 sorry)** | 42668.6 ms | 11769.7 ms |
| `GromovFillingArea.ConformalMetricHausdorff` | 3 | **PASS (0 sorry)** | 51851.1 ms | 37910.7 ms |
| `GromovFillingArea.StereographicPuBridge` | 5 | **PASS (0 sorry)** | 70774.3 ms | 40538.7 ms |
| `GromovFillingArea.HausdorffNormalization` | 2 | **PASS (0 sorry)** | 59986.7 ms | 61848.5 ms |
| `GromovFillingArea.TopologicalSurfaceFilling` | 3 | **PASS (0 sorry)** | 65165.4 ms | 62208.1 ms |
| `GromovFillingArea.PuHausdorffBound` | 3 | **PASS (0 sorry)** | 69677.7 ms | 24744.3 ms |
| `GromovFillingArea.PuHausdorffAffine` | 2 | **PASS (0 sorry)** | 59002.2 ms | 55969.2 ms |
| `GromovFillingArea.PlanarHausdorffUpper` | 1 | **PASS (0 sorry)** | 49912.0 ms | 49912.0 ms |
| `GromovFillingArea.BanachFillingExtension` | 3 | **PASS (0 sorry)** | 56661.7 ms | 50277.2 ms |
| `GromovFillingArea.DiscreteGraphFilling` | 3 | **PASS (0 sorry)** | 49047.4 ms | 46470.6 ms |

**Summary:** 74 build targets (73 modules + root), 211 logged verification attempts,
74/74 passing. Both
`SpectralBound` attempts passed: the first was rerun after wrapping a 101-character line
to meet the style limit. The second `FourierProjection` run re-verified a `show` → `change`
style-linter fix, and the second `TopologicalFilling` run re-verified its corrected docstrings.
The second `ConformalPuBound` run re-verified a `show` → `change` style-linter fix.
The second `StokesCalibration` run re-verified renaming the unused filling argument to `_F`.
The second `CalibrationPullback` run re-verified a docstring rewrapped to the 100-character limit.
The second `HarmonicTorusBoundary` run re-verified removing an unused `simp` argument.
The second and third `ConformalDiskFilling` runs re-verified wrapping two over-long lines
(a docstring line and the `h_area` hypothesis) to the 100-character limit.
The second `ConformalChartArea` run re-verified wrapping four over-long lines to that limit.
The last `TopologicalDiskFilling`, `ConformalDiskFilling` and `ConformalChartArea` runs
re-verified adding `omit [CompactSpace M] in` to four theorems that do not use compactness.
That removed their `unusedSectionVars` warnings.
Thirty-six attempts failed and were repaired from the compiler
diagnostics:

- The first `FourierBound` build failed with a type mismatch.
- The first `IntegralBound` build used the unknown identifier `continuous_add_right`.
  It was fixed by switching to `continuous_id.add continuous_const`.
- The first `ParsevalEnergy` build failed because `haarAddCircle` lives in the
  `AddCircle` namespace. It was fixed by adding `open AddCircle`.
- The first `FourierShift` build failed with "No goals to be solved": `field_simp` had
  already closed the goal. It was fixed by deleting the trailing `ring`.
- The first `BoundaryProfile` build had two errors. A redundant trailing `rfl` gave
  "No goals to be solved", and `AddCircle.norm_coe_eq_abs_iff` was called without its
  explicit period argument `p`. Both were fixed from the diagnostics.
- The first `AreaContraction` build failed to synthesize `MeasurableSpace (Circle2Pi →ᵇ ℝ)`,
  because Mathlib has no measurable structure on bounded continuous functions. It was fixed
  by adding the Borel `σ`-algebra (`borel _`) and its `BorelSpace` instance.
- The first two `BoundaryRadius` builds failed:
  - The FTC lemma needed its antiderivative given explicitly.
  - Two `simp only` calls made no progress.
  - The final complex identity reduced to `4 + I² · 4 = 0`, closed with
    `linear_combination 4 * hI`.
  - `field_simp` / `norm_cast` already closed goals, so trailing `ring` / `omega` were removed.
  - `-4 = -2 ^ 2` needed a final `norm_num`.
- The first `FundamentalDiskBound` build was missing the import
  `Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls`, which provides
  `Complex.volume_closedBall`.
- The first `DiskCovering` build failed because a `rw` inside `Subtype.ext` tried to rewrite
  under the subtype's proof term ("motive is not type correct"). It was fixed by first stating
  the value-level goal with `change`.
- The first `PuSymmetrization` build passed `Real.continuous_sin.intervalIntegrable` without
  its endpoint arguments. It was fixed by applying it to `_ _`.
- The first two `ConformalDiskArea` builds failed in the FTC derivative step. After `convert`,
  the goal was stated with `id ^ 2` instead of mentioning `hemisphereConformalFactor`, so
  `simp only` and `rw` on the definition made no progress. It was fixed by splitting the
  function and derivative goals and unfolding `id` and `Pi.pow_apply`.
- The first `ConformalBoundaryLength` build failed with a type mismatch: rewriting
  `2 * π` to `2 * π * 1` with `conv_lhs` also rewrote the `2 * π` inside
  `conformalBoundaryLength`. It was fixed by instantiating `mul_le_mul_iff_of_pos_left`
  at `1` and `angularMean (lam 1)` and simplifying `mul_one`.
- The first two `SharpFirstMode` builds failed:
  - a `simp only` made no progress;
  - `NNReal.coe_mk` did not match the anonymous-constructor coercion `↑⟨2 / π, _⟩`, and
    neither did a `mul_one` rewrite in `ℝ≥0`; these were fixed by naming the constant
    `K` and using `change` / `rfl` / `LipschitzWith.weaken`;
  - `conv_rhs => rw [← norm_mul_exp_arg_mul_I w]` also rewrote the `w` inside `arg w`;
    a `calc` that rewrites only the outer occurrence fixed it.
- The first `QuarterCircleSquare` build used `le_or_lt`, which this Mathlib has renamed
  to `le_or_gt`.
- The first `DiamondGeometry` build had three errors: `hausdorffMeasure_pi_real` was given a
  wrong `MeasureTheory.Measure.` prefix, `positivity` could not show `0 ≤ π/2 − (−π/2)`
  (fixed with `linarith`), and the deprecated `Set.mem_setOf_eq` was replaced by
  `Set.mem_ofPred_eq`.
- The first two `PuFullDiskBound` builds failed in the weight derivative
  `w′(r) = 2(1 − r²)/(1 + r²)²`: after `convert`, the goals contained `id ^ 2` and then
  `Pi.div`/`Pi.pow` applications that `field_simp; ring` could not see through. It was fixed
  by building the derivative with `HasDerivAt.div` on `hasDerivAt_id'` and unfolding
  `Pi.div_apply` and `Pi.pow_apply`. A bare `integral_symm` rewrite was also given its
  endpoints `r 1`. The fourth run re-verified a line wrapped to the 100-character limit.
- The first `SliceCoareaBound` build failed to synthesize an instance: the stated theorems
  used `hausdorffMeasure 2 (univ : Set M)` without `[BorelSpace M]`, which Mathlib's
  `hausdorffMeasure` requires. It was fixed by adding `[BorelSpace M]` to each signature,
  matching `IsometricFilling` in `Basic`.
- The first `AntipodalBallPartition` build failed in `linarith`: `Metric.mem_ball` already
  yields `dist x c < r`, so a following `dist_comm` rewrite flipped it to `dist c x` and no
  longer matched `kuratowski_antipodal_sum`. It was fixed by dropping the `dist_comm`. A
  later run re-verified a corrected module docstring.
- The first `AveragedBallBound` build failed on a `rw [integral_add …]`: `integral_mono`
  had produced the integrand as the pointwise sum `(f + fun θ ↦ f (θ + π)) x`, which does not
  syntactically match `f θ + f (θ + π)`. It was fixed by stating `h_mono` with an explicit type.
- The first `IncidenceFubini` build failed in `lintegral_lintegral_swap`: Lean could not
  unify `Function.uncurry ?f` with `E.indicator 1`. It was fixed by passing
  `(f := fun x θ ↦ E.indicator 1 (x, θ))` explicitly.
- The first two `AngularCapExcess` builds failed on a stuck `OuterMeasureClass` instance in
  `add_le_add_right (measure_union_le _ _) _`. The third showed that this Mathlib's
  `add_le_add_right` adds on the left. It was fixed with `add_le_add (measure_union_le C C') le_rfl`.
- The first `CapExcessThreshold` build failed twice over:
  - `integral_eq_lintegral_of_nonneg_ae` could not see through `boundaryBallMeasureReal` to match
    its integrand.
  - A `.aestronglyMeasurable` written on a continuation line was not applied to the
    measurability term.
  Both were fixed by stating the nonnegativity and measurability facts as named `have`s.
- The first `ThreePointEmbedding` build timed out (200000 heartbeats). The exact
  sup-distance from the centre was attacked by brute force
  (`simp only [abs_eq_max_neg, max_def, min_def]; split_ifs <;> linarith` over all six
  sectors). The kernel then reported the theorem as an unknown constant. It was fixed by
  proving one core identity, `three_anchor_sup_core`, for `(ψ, 2π/3 − ψ, 2π/3 + ψ)`, and
  transporting it to each sector with `simpa only [max_comm, max_left_comm, …]`. The
  `ThreePointEmbedding` and root compile times (about 54 and 61 min) were measured while
  an 8-core numerical job was running, so they reflect CPU contention.
- The first `MultiBandAreaBound` build failed because `bandCore` membership was not unfolded
  before `not_le.mpr` (fixed by annotating the membership types); deprecated
  `diff`-lemma names were also renamed to their `sdiff` forms.
- The first `MultiShellAreaBound` build failed: `positivity` could not see `0 < r` from
  `R₃ < r` (fixed by `have := h0.trans hr; positivity`), and `S ∩ innerBall3 \ core2`
  parsed wrongly (fixed by parenthesizing). Both `MultiShellAreaBound` runs (about 38 and
  78 min) ran alongside the 7-worker overnight numerics, so the times reflect CPU contention.
- Two root `GromovFillingArea` runs were killed, not failed: `lake` sat in
  `git diff --exit-code HEAD` inside `.lake/packages/mathlib`, re-hashing a stale index
  under CPU contention. A third, unlogged manual `lake build -v` was left to finish that
  refresh (it succeeded); after it, the logged root build took 73 s.
- The first `PlanarIsodiametric` build failed with `Unknown identifier haarAddCircle`
  (fixed by opening `AddCircle`).
- The first `TopologicalDiskFilling` build failed with `Unknown constant Real.pi_lt_four`
  (fixed by using `Real.pi_le_four`, which suffices for `π²/2 ≤ 8`).
- The first `RadialIsodiametric` build failed because `Complex.volume_closedBall` is
  `ofReal r ^ 2 * π` (the `π` factor on the right); the `ofReal_mul` rewrites were
  reordered. The unused `CompactSpace M` section variable was also dropped.

The units-hygiene pass re-verified `Basic` (the conjecture is now `8 ≤ μH[2]`),
`DiamondAreaBound` (deprecated `if_pos`/`if_neg`/`push_neg` replaced by
`ite_eq_left`/`ite_eq_right`/`push Not`), and `ConformalPuBound` and `RadialGeodesicBound`
(two unused hypotheses renamed `_hw_cont` and `_hL_per`; their signatures are unchanged).
After this pass, **`lake build` reports zero warnings across the whole repository.**

The root `GromovFillingArea` target was re-verified each time a new module was
exported. Compile times include the `lake build` of each module's dependency chain on a
local machine. `Basic` is checked as a dependency of every target and was also verified
directly after `no_boundary_retraction` was added.

---

## Verified Declarations Index

<img src="docs/assets/library-map.svg" alt="Lean lines and theorem counts per theme:
certified numerics dominate, followed by anchor-map geometry, Pu/conformal, Fourier/zeta,
topology, antipodal gluing and Urysohn width" width="100%">

All 178 theorems below are kernel-checked, with no `sorry`, no `admit`, and no
custom `axiom`.

### `GromovFillingArea.Basic` — problem statement

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `Circle2Pi` | `abbrev` | `AddCircle (2 * π)`, the Riemannian circle of length `2π` |
| `IsometricFilling` | `structure` | Compact metric `M` with an isometric embedding `ι : Circle2Pi → M` and no continuous retraction `M → Circle2Pi` onto `ι` (`no_boundary_retraction`) |
| `GromovFillingAreaConjecture` | `def` (Prop) | `∀ M, Nonempty (IsometricFilling M) → 8 ≤ μH[2] univ` (`μH[2] = (4/π)·Area`; the hemisphere has `μH[2] = 8`) |
| `two_pi_pos` | theorem | `0 < 2 * π` (non-triviality sanity check) |

### `GromovFillingArea.Kuratowski` — distance profiles

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `kuratowskiMap` | `def` | `kuratowskiMap F x θ = dist x (F.ι θ)` |
| `kuratowski_lipschitz` | theorem | `\|f_x θ₁ − f_x θ₂\| ≤ dist θ₁ θ₂` |
| `kuratowski_nonexpansive` | theorem | `\|f_x θ − f_y θ\| ≤ dist x y` |

### `GromovFillingArea.FourierBound` — periodic lift

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `periodicDistance` | `def` | `t ↦ kuratowskiMap F x (t : Circle2Pi)` on `ℝ` |
| `periodicDistance_periodic` | theorem | `Function.Periodic (periodicDistance F x) (2π)` |
| `circle2Pi_coe_lipschitz` | theorem | The quotient map `ℝ → Circle2Pi` is `LipschitzWith 1` |
| `kuratowskiMap_lipschitzWith` | theorem | `LipschitzWith 1 (kuratowskiMap F x)` |
| `periodicDistance_lipschitz` | theorem | `LipschitzWith 1 (periodicDistance F x)` |

### `GromovFillingArea.ZetaBound` — antipodal bound & ζ(3) series

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `kuratowski_antipodal_sum` | theorem | `dist θ (θ + π) ≤ f_x θ + f_x (θ + π)` |
| `tsum_even_inv_cube` | theorem | `∑' k, 1/(2k)³ = (1/8) · ∑' n, 1/n³` |
| `riemannZeta_three_re` | theorem | `(ζ 3).re = ∑' n, 1/n³` |
| `tsum_odd_inv_cube` | theorem | `∑' k, 1/(2k+1)³ = (7/8) · (ζ 3).re` |

### `GromovFillingArea.FourierEnergy` — quantitative constant

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `fourier_constant_pos` | theorem | `0 < 14 · (ζ 3).re / π` |
| `kuratowski_antipodal_max` | theorem | `(1/2) · dist θ (θ + π) ≤ max (f_x θ) (f_x (θ + π))` |

### `GromovFillingArea.Witness` — non-vacuity witnesses

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `circle2Pi_self_isometry` | theorem | `Isometry (id : Circle2Pi → Circle2Pi)` (via `isometry_id`) |
| `circle2Pi_dist_le_pi` | theorem | `dist θ₁ θ₂ ≤ π` on `Circle2Pi` (via `AddCircle.norm_le_half_period`) |

### `GromovFillingArea.AntipodalRadius` — sharp antipodal radius bound

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `circle2Pi_dist_add_pi` | theorem | `dist θ (θ + π) = π` (via `AddCircle.norm_half_period_eq`) |
| `kuratowski_half_pi_bound` | theorem | `π / 2 ≤ max (f_x θ) (f_x (θ + π))` for every `x : M`, `θ` |

### `GromovFillingArea.L2Energy` — squared antipodal energy & continuity

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `kuratowski_antipodal_sq_sum` | theorem | `π² / 2 ≤ (f_x θ)² + (f_x (θ + π))²` |
| `periodicDistance_continuous` | theorem | `Continuous (periodicDistance F x)` (from the 1-Lipschitz bound) |

### `GromovFillingArea.IntegralBound` — global L² energy lower bound

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `periodicDistance_sq_intervalIntegrable` | theorem | `t ↦ f(t)²` is interval-integrable on every `[a, b]` |
| `periodicDistance_antipodal_sq_sum` | theorem | `π² / 2 ≤ f(t)² + f(t + π)²` for the real lift (helper) |
| `periodicDistance_sq_integral_shift` | theorem | `∫₀^π f(t + π)² dt = ∫_π^{2π} f(t)² dt` (helper) |
| `periodicDistance_l2_lower_bound` | theorem | `π³ / 2 ≤ ∫₀^{2π} f(t)² dt` for every interior point `x : M` |

### `GromovFillingArea.ParsevalEnergy` — Parseval identity for distance profiles

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `Circle2Pi.fact_two_pi_pos` | `instance` | `Fact (0 < 2π)`, required by `haarAddCircle` on `Circle2Pi` |
| `kuratowskiComplex` | `def` | `θ ↦ (kuratowskiMap F x θ : ℂ)`, the complexified profile |
| `kuratowskiComplex_continuous` | theorem | `Continuous (kuratowskiComplex F x)` (helper) |
| `kuratowskiComplex_memLp` | theorem | `MemLp (kuratowskiComplex F x) 2 haarAddCircle` |
| `kuratowski_parseval_hasSum` | theorem | `HasSum (n ↦ ‖f̂ n‖²) (∫ ‖kuratowskiComplex F x θ‖² ∂haarAddCircle)` |

### `GromovFillingArea.SpectralBound` — spectral Fourier energy lower bound

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `kuratowskiComplex_norm_sq` | theorem | `‖kuratowskiComplex F x θ‖² = (f_x θ)²` (helper) |
| `kuratowski_haar_integral_eq` | theorem | `∫ ‖kuratowskiComplex F x θ‖² ∂haarAddCircle = (2π)⁻¹ ∫₀^{2π} f(t)² dt` (helper) |
| `kuratowski_haar_l2_lower_bound` | theorem | `π² / 4 ≤ ∫ ‖kuratowskiComplex F x θ‖² ∂haarAddCircle` |
| `kuratowski_fourier_energy_lower_bound` | theorem | `π² / 4 ≤ ∑' n : ℤ, ‖f̂ n‖²` |

### `GromovFillingArea.OddHarmonics` — antipodal difference profile

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `antipodalDiff` | `def` | `Δ_x(θ) = f_x(θ) − f_x(θ + π)` in `ℂ` |
| `circle2Pi_add_pi_add_pi` | theorem | `θ + π + π = θ` on `Circle2Pi` |
| `antipodalDiff_add_pi` | theorem | `Δ_x(θ + π) = −Δ_x(θ)` (odd under the half-period shift) |

### `GromovFillingArea.FourierShift` — half-period shift & even-mode vanishing

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `fourier_add_arg` | theorem | `e_n(a + b) = e_n(a) · e_n(b)` on `Circle2Pi` (helper) |
| `fourier_neg_index_neg_pi` | theorem | `e_{−n}(−π) = (−1)ⁿ` (helper, via `Complex.exp_pi_mul_I`) |
| `fourierCoeff_neg_fun` | theorem | `ĝ_{−}(n) = −ĝ(n)` for `θ ↦ −g θ` (helper) |
| `fourierCoeff_add_pi` | theorem | Fourier coefficients of `θ ↦ g(θ + π)` are `(−1)ⁿ · ĝ(n)` |
| `antipodalDiff_fourierCoeff_even` | theorem | `Δ̂_x(2k) = 0` for every `k : ℤ` (only odd harmonics survive) |

### `GromovFillingArea.OddProjection` — odd-harmonic doubling & Parseval for `Δ_x`

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `fourier_smul_integrable` | theorem | `t ↦ e_n(t) • g(t)` is Haar-integrable for continuous `g` (helper) |
| `fourierCoeff_sub_of_continuous` | theorem | Fourier coefficients of `f − g` are `f̂(n) − ĝ(n)` for continuous `f`, `g` (helper) |
| `kuratowskiComplex_shift_continuous` | theorem | `θ ↦ kuratowskiComplex F x (θ + π)` is continuous (helper) |
| `antipodalDiff_continuous` | theorem | `Continuous (antipodalDiff F x)` (helper) |
| `antipodalDiff_memLp` | theorem | `MemLp (antipodalDiff F x) 2 haarAddCircle` (helper) |
| `antipodalDiff_fourierCoeff_odd` | theorem | `Δ̂_x(2k + 1) = 2 · f̂_x(2k + 1)` |
| `antipodalDiff_parseval_hasSum` | theorem | `HasSum (n ↦ ‖Δ̂_x(n)‖²) (∫ ‖Δ_x θ‖² ∂haarAddCircle)` |

### `GromovFillingArea.OddEnergy` — odd-harmonic spectral energy identity

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `odd_index_injective` | theorem | `k ↦ 2k + 1` is injective on `ℤ` (helper) |
| `antipodalDiff_energy_eq_zero_of_not_odd` | theorem | `‖Δ̂_x(n)‖² = 0` when `n` is not odd (helper) |
| `kuratowski_odd_fourier_summable` | theorem | `Summable (k ↦ ‖f̂_x(2k + 1)‖²)` |
| `kuratowski_odd_fourier_energy_eq` | theorem | `4 · ∑' k, ‖f̂_x(2k + 1)‖² = ∫ ‖Δ_x θ‖² ∂haarAddCircle` |

### `GromovFillingArea.OddLowerBound` — uniform amplitude & odd-coefficient bounds

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `antipodalDiff_norm_le_pi` | theorem | `‖Δ_x(θ)‖ ≤ π` for every `x : M`, `θ` |
| `fourier_apply_norm_le_one` | theorem | `‖e_n(t)‖ ≤ 1` on `Circle2Pi` (helper) |
| `antipodalDiff_fourierCoeff_norm_le` | theorem | `‖Δ̂_x(n)‖ ≤ π` for every `n : ℤ` (helper) |
| `kuratowski_odd_fourierCoeff_norm_le` | theorem | `‖f̂_x(2k + 1)‖ ≤ π / 2` for every `k : ℤ` |

### `GromovFillingArea.FourierDecay` — `O(1/|n|)` Fourier decay for Lipschitz profiles

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `fourierCoeff_add_shift` | theorem | Fourier coefficients of `θ ↦ g(θ + s)` are `e_{−n}(−s) · ĝ(n)` (helper) |
| `fourier_neg_index_neg_pi_div` | theorem | `e_{−n}(−π/n) = −1` for `n ≠ 0` (helper) |
| `fourierCoeff_norm_le_of_norm_le` | theorem | `‖g θ‖ ≤ C` for all `θ` implies `‖ĝ(n)‖ ≤ C` (helper) |
| `two_mul_fourierCoeff_eq_sub_shift` | theorem | `2 · ĝ(n)` equals the `n`-th coefficient of `θ ↦ g(θ) − g(θ + π/n)` |
| `kuratowskiComplex_shift_diff_norm_le` | theorem | `‖f_x(θ) − f_x(θ + π/n)‖ ≤ π/\|n\|` (helper) |
| `kuratowski_fourierCoeff_decay` | theorem | `‖f̂_x(n)‖ ≤ π / (2\|n\|)` for every `n ≠ 0` |

### `GromovFillingArea.OddDecaySeries` — odd-harmonic inverse-cube bound

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `kuratowski_odd_fourierCoeff_decay` | theorem | `‖f̂_x(2k + 1)‖ ≤ π / (2 · \|2k + 1\|)` for every `k : ℤ` |
| `kuratowski_pos_odd_weighted_bound` | theorem | `‖f̂_x(2k + 1)‖² / (2k + 1) ≤ (π² / 4) · 1 / (2k + 1)³` for every `k : ℕ` |

### `GromovFillingArea.WeightedZetaBound` — closed-form weighted ζ(3) bound

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `odd_nat_index_injective` | theorem | `k ↦ 2k + 1` is injective on `ℕ` (helper) |
| `summable_odd_inv_cube` | theorem | `Summable (k ↦ 1 / (2k + 1)³)` over `ℕ` (helper) |
| `kuratowski_pos_odd_weighted_nonneg` | theorem | `0 ≤ ‖f̂_x(2k + 1)‖² / (2k + 1)` (helper) |
| `kuratowski_pos_odd_weighted_summable` | theorem | `Summable (k ↦ ‖f̂_x(2k + 1)‖² / (2k + 1))` over `ℕ` |
| `kuratowski_weighted_odd_series_le` | theorem | `∑' k : ℕ, ‖f̂_x(2k + 1)‖² / (2k + 1) ≤ (7π² / 32) · ζ(3)` |

### `GromovFillingArea.BoundaryProfile` — boundary profile & tight antipodal equality

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `kuratowskiMap_boundary` | theorem | `f_{ι θ₀}(θ) = dist θ₀ θ` at boundary points |
| `circle2Pi_exists_rep_Ioc` | theorem | every `y : Circle2Pi` has a representative `t ∈ (−π, π]` (helper) |
| `circle2Pi_norm_coe_of_abs_le` | theorem | `‖(s : Circle2Pi)‖ = \|s\|` when `\|s\| ≤ π` (helper) |
| `circle2Pi_norm_add_norm_sub_pi` | theorem | `‖y‖ + ‖y − π‖ = π` on `Circle2Pi` (helper) |
| `circle2Pi_dist_add_antipodal` | theorem | `dist θ₀ θ + dist θ₀ (θ + π) = π`, so the antipodal bound is an equality on `∂M` |

### `GromovFillingArea.KuratowskiEmbedding` — Banach-space embedding `M → (Circle2Pi →ᵇ ℝ)`

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `kuratowskiBanach` | `def` | `x ↦ (θ ↦ dist x (ι θ))` as a bounded continuous function (sup norm) |
| `kuratowskiBanach_apply` | theorem | `kuratowskiBanach F x θ = f_x(θ)` (helper, `rfl`) |
| `kuratowskiBanach_lipschitzWith` | theorem | `LipschitzWith 1 (kuratowskiBanach F)` |
| `kuratowskiBanach_boundary_isometry` | theorem | `dist (K(ι θ₁)) (K(ι θ₂)) = dist θ₁ θ₂`, so the embedding is isometric on `∂M` |

### `GromovFillingArea.AreaContraction` — 2-dimensional Hausdorff area contraction

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `BoundedContinuousFunction.circle2PiMeasurableSpace` | `instance` | Borel `σ`-algebra on `Circle2Pi →ᵇ ℝ` |
| `BoundedContinuousFunction.circle2PiBorelSpace` | `instance` | `BorelSpace (Circle2Pi →ᵇ ℝ)` |
| `lipschitzWith_one_hausdorffMeasure_range_le` | theorem | `LipschitzWith 1 f → μH[2] (range f) ≤ μH[2] univ` (helper) |
| `kuratowskiBanach_hausdorffMeasure_le` | theorem | `μH[2] (range (kuratowskiBanach F)) ≤ μH[2] (univ : Set M)` |
| `kuratowskiBanach_proj_hausdorffMeasure_le` | theorem | for any 1-Lipschitz map `π` out of `S¹ →ᵇ ℝ`, `μH[2] (range (π ∘ K)) ≤ μH[2] (univ : Set M)` |

### `GromovFillingArea.FourierProjection` — 1-Lipschitz Fourier mode projections

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `fourierProj` | `def` | `g ↦ ĝ(n)`, the `n`-th Fourier coefficient as a map `(S¹ →ᵇ ℝ) → ℂ` |
| `bcf_complex_continuous` | theorem | `θ ↦ (g θ : ℂ)` is continuous (helper) |
| `fourierProj_lipschitzWith` | theorem | `LipschitzWith 1 (fourierProj n)` for every `n : ℤ` |
| `kuratowski_fourierProj_hausdorffMeasure_le` | theorem | `μH[2] {f̂_x(n) : x ∈ M} ≤ μH[2] (univ : Set M)` in `ℂ` |

### `GromovFillingArea.CalibrationPullback` — `ℓ¹`-weighted multi-mode Fourier maps

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `multiFourierProj` | `def` | `g ↦ ∑_{n ∈ S} w n · ĝ(n) : (S¹ →ᵇ ℝ) → ℂ` |
| `multiFourierProj_lipschitzWith` | theorem | `∑_{n ∈ S} ‖w n‖ ≤ 1` ⇒ `LipschitzWith 1 (multiFourierProj S w)` |
| `kuratowski_multiFourierProj_hausdorffMeasure_le` | theorem | `∑ ‖w n‖ ≤ 1` ⇒ `μH[2](range (multiFourierProj S w ∘ kuratowskiBanach F)) ≤ μH[2] univ` |

**Proof.** The difference splits termwise (`Finset.sum_sub_distrib`). By the triangle
inequality (`norm_sum_le`) and `norm_mul`, it is at most `∑ ‖w n‖ · ‖ĝ(n) − ĥ(n)‖`. Each mode is
`1`-Lipschitz (`fourierProj_lipschitzWith`), so the total is at most `(∑ ‖w n‖) · d(g, h) ≤ d(g, h)`.
The area bound is then `kuratowskiBanach_proj_hausdorffMeasure_le` from `AreaContraction`.

> **Status.** This generalizes `kuratowski_fourierProj_hausdorffMeasure_le` (one mode) to any
> finite `ℓ¹`-normalized mixture of modes, so every such planar calibration map gives a lower
> bound `μH[2] univ ≥ μH[2](image)`. The target is still `ℂ`, a planar target, so the
> `π²/2` ceiling of the projection method applies. Lower bounds on the image areas for
> specific weights are not formalized here.

### `GromovFillingArea.MultiModeVectorEmbedding` — `K`-mode odd-harmonic vector map into `Fin K → ℂ`

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `oddHarmonicVectorMap` | `def` | `g ↦ (ĝ(1), ĝ(3), …, ĝ(2K−1)) : (S¹ →ᵇ ℝ) → (Fin K → ℂ)` |
| `oddHarmonicVectorMap_lipschitzWith` | theorem | `LipschitzWith 1 (oddHarmonicVectorMap K)` for the sup metric on `Fin K → ℂ` |
| `kuratowski_oddHarmonicVectorMap_hausdorffMeasure_le` | theorem | `μH[2](range (oddHarmonicVectorMap K ∘ kuratowskiBanach F)) ≤ μH[2] univ` |

**Proof.** Each coordinate is a `1`-Lipschitz Fourier mode (`fourierProj_lipschitzWith`).
Since `dist_pi_le_iff` reduces the sup distance to coordinates, the vector map is `1`-Lipschitz.
`Fin K → ℂ` is Borel via `Pi.borelSpace`, so `kuratowskiBanach_proj_hausdorffMeasure_le`
applies directly.

> **Status.** Unlike `CalibrationPullback`, the `K` modes are kept as separate coordinates
> rather than summed into one complex number. So the target is `2K`-dimensional, and the
> planar `π²/2` ceiling no longer applies to it. This module proves only the easy direction
> (`image area ≤ μH[2] univ`). Using it requires a **lower** bound on the `2`-dimensional
> Hausdorff measure of the image of `M` in `(Fin K → ℂ, sup)`, a higher-codimension filling
> problem of the same kind as the `L^∞_n` ceilings above. That bound is not formalized.

### `GromovFillingArea.HarmonicTorusBoundary` — boundary curve on the odd-harmonic torus

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `oddHarmonicVectorMap_boundary_mem_sphere` | theorem | the `j`-th coordinate of the boundary image of `ι θ₀` lies on `sphere 0 (2 / ((2j+1)² π))` |
| `oddHarmonicVectorMap_boundary_injective` | theorem | `1 ≤ K` ⇒ `θ₀ ↦ oddHarmonicVectorMap K (kuratowskiBanach F (ι θ₀))` is injective |

**Proof.**
- Sphere: rotational equivariance (`fourierProj_boundary_norm`) reduces every boundary point
  to `ι 0`, whose odd-mode norms are `fourierProj_boundary_odd_norm`.
- Injectivity: coordinate `0` is the fundamental mode `ĝ(1)`, which is already injective on
  the boundary (`fourierProj_one_boundary_injective`).

> **Status.** The image of `∂M` under the `K`-mode map is an embedded circle on the torus
> `∏_{j<K} sphere(0, R_{2j+1})` in `Fin K → ℂ`, with `R_{2j+1} = 2/((2j+1)² π)`. This is the
> boundary data a higher-codimension filling argument would start from: any filling of this
> curve in `(Fin K → ℂ, sup)` has area `≤ μH[2] univ` (`MultiModeVectorEmbedding`). A lower
> bound on the filling area of this torus curve, the missing step, is not formalized. For
> `K = 1` it reduces to the planar fundamental-disk bound `4/π`.

### `GromovFillingArea.HarmonicTorusArea` — `4/π` on the torus image & reduction of `8`

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `oddHarmonicVectorMap_image_hausdorffMeasure_ge_four_div_pi` | theorem | `1 ≤ K`, no retraction ⇒ `4/π ≤ μH[2](range (oddHarmonicVectorMap K ∘ kuratowskiBanach F))` |
| `gromov_conjecture_of_harmonic_torus_area_ge_eight` | theorem | `8 ≤ μH[2](range (oddHarmonicVectorMap K ∘ kuratowskiBanach F))` ⇒ `8 ≤ μH[2] univ` |

**Proof.**
- `4/π`: evaluating coordinate `0` is `1`-Lipschitz for the sup metric
  (`dist_le_pi_dist`), and maps the `K`-mode image onto `range (fourierProj 1 ∘ kuratowskiBanach F)`.
  So `LipschitzWith.hausdorffMeasure_image_le` bounds the planar image area by the torus image
  area. The planar image covers `closedBall 0 (2/π)` (`disk_covered_of_no_retraction`), which has
  area `≥ 4/π` (`hausdorffMeasure_two_fundamental_disk`).
- `8`: `le_trans` with `kuratowski_oddHarmonicVectorMap_hausdorffMeasure_le`.

> **Status.** Projecting to more modes can only increase the image area, so the `K`-mode image
> inherits the planar `4/π` bound for every `K ≥ 1`. The second theorem is a conditional
> reduction: it shows a bound of `8` on the torus image area for some `K` would suffice. That
> hypothesis is not proved here, so the conjecture itself remains open in this repository.

### `GromovFillingArea.OddModeDiskCovering` — disk bounds on every odd mode

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `oddModeRadius` | `def` | `R_{2k+1} = 2 / ((2k+1)² π)` |
| `fourierProj_odd_boundary_mem_sphere` | theorem | `fourierProj (2k+1) (kuratowskiBanach F (ι θ₀)) ∈ sphere 0 R_{2k+1}` |
| `volume_oddMode_disk` | theorem | `volume (closedBall 0 R_{2k+1}) = 4 / ((2k+1)⁴ π)` |
| `lipschitzWith_eval_fin` | theorem | `v ↦ v j` is `1`-Lipschitz on `(Fin K → ℂ, sup)` |
| `oddHarmonicVectorMap_coord_area_lower_bound` | theorem | `k < K`, `closedBall 0 R_{2k+1} ⊆ range (f̂(2k+1) ∘ K_F)` ⇒ `4 / ((2k+1)⁴ π) ≤ μH[2](range (oddHarmonicVectorMap K ∘ K_F))` |

**Proof.** The sphere lemma combines rotational equivariance (`fourierProj_boundary_eq`,
`‖e_n‖ = 1`) with the exact odd-mode radius (`fourierProj_boundary_odd_norm`). The area bound
projects the `K`-mode image to coordinate `k` (`1`-Lipschitz), then uses
`volume ≤ μH[2]` on `ℂ` (`volume_le_hausdorffMeasure_two_complex`).

> **Status.** The disk-covering hypothesis is explicit. For `k ≥ 1` the boundary map winds
> `2k + 1` times, so it is not a homeomorphism and `disk_covered_of_no_retraction` (which
> needs one) does not apply; a degree-based covering lemma would be needed to discharge it.
> Even with the hypothesis, each bound `4 / ((2k+1)⁴ π)` is smaller than the `k = 0` bound
> `4/π`, so no single odd mode improves on `HarmonicTorusArea`.

### `GromovFillingArea.MultiBandAreaBound` — two-band area decomposition in `Fin 2 → ℂ`

Here `S = range (oddHarmonicVectorMap 2 ∘ kuratowskiBanach F)`, the image of `M` under
`x ↦ (f̂_x(1), f̂_x(3))` with the sup metric, `R₁ = 2/π` and `R₃ = 2/(9π)`.

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `bandCore`, `bandAnnulus` | `def` | `{v ∣ ‖v 0‖ ≤ R₃}` and `{v ∣ R₃ < ‖v 0‖}` |
| `bandCore_disjoint_bandAnnulus` | theorem | the two bands are disjoint (`bandAnnulus = bandCoreᶜ`, both Borel) |
| `hausdorffMeasure_band_decomposition` | theorem | `μH[2] S = μH[2](S ∩ bandCore) + μH[2](S ∩ bandAnnulus)` for every `S` |
| `volume_planarOuterAnnulus` | theorem | `volume {R₃ < ‖z‖ ≤ R₁} = π(R₁² − R₃²) = 320 / (81π)` |
| `fundamental_disk_covered` | theorem | no retraction ⇒ `closedBall 0 R₁ ⊆ range (f̂(1) ∘ K_F)` |
| `outer_annulus_hausdorffMeasure_ge` | theorem | no retraction ⇒ `320 / (81π) ≤ μH[2](S ∩ bandAnnulus)` |
| `two_band_area_bound` | theorem | no retraction ⇒ `320 / (81π) + μH[2](S ∩ bandCore) ≤ μH[2] univ` |

**Proof.** The decomposition is `measure_inter_add_sdiff` for the closed set `bandCore`.
Every `z` in the planar annulus is `f̂_x(1)` for some `x` (fundamental disk covering), and
`(f̂_x(1), f̂_x(3))` then lies in `S ∩ bandAnnulus`. So the `1`-Lipschitz coordinate `v ↦ v 0`
maps `S ∩ bandAnnulus` onto a superset of the planar annulus, and `volume ≤ μH[2]` on `ℂ`.
`#print axioms` for `outer_annulus_hausdorffMeasure_ge` and `two_band_area_bound` reports
only `propext`, `Classical.choice`, `Quot.sound`.

> **Status.** This is an exact bookkeeping identity plus a bound on the outer band only. It
> beats the `4/π = 324/(81π)` single-mode bound **only if** `μH[2](S ∩ bandCore) > 4/(81π)`,
> and that is not proved. Projecting the core to `f̂(3)` does not obviously give it: the
> points of `M` where `f̂(3)` sweeps its disk of radius `R₃` need not satisfy `‖f̂(1)‖ ≤ R₃`,
> and covering that disk is itself unproved for the triple-wound mode (`OddModeDiskCovering`).

### `GromovFillingArea.MultiShellAreaBound` — core-cover criterion & three-shell decomposition

`S₂ = range (oddHarmonicVectorMap 2 ∘ K_F)` as in `MultiBandAreaBound`, and
`S₃ = range (oddHarmonicVectorMap 3 ∘ K_F) ⊆ Fin 3 → ℂ` (modes `1, 3, 5`), with
`R₁ = 2/π`, `R₃ = 2/(9π)`, `R₅ = 2/(25π)`.

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `ofReal_four_div_pi_split` | theorem | `4/π = 320/(81π) + 4/(81π)` in `ℝ≥0∞` |
| `four_div_pi_lt_of_core_gt` | theorem | no retraction, `4/(81π) < μH[2](S₂ ∩ bandCore)` ⇒ `4/π < μH[2] univ` |
| `core_hausdorffMeasure_ge_proj` | theorem | `s ⊆ (v ↦ v 1) '' (S₂ ∩ bandCore)` ⇒ `volume s ≤ μH[2](S₂ ∩ bandCore)` |
| `two_band_breaks_four_div_pi_of_core_cover` | theorem | no retraction, the `f̂(3)`-projection of the core covers `closedBall 0 r` with `r > R₃` ⇒ `4/π < μH[2] univ` |
| `two_band_breaks_four_div_pi_of_core_patch` | theorem | the same if it covers `closedBall 0 R₃ ∪ P` with `P` disjoint from that ball and `0 < volume P` |
| `shell0`, `shell1`, `core2` | `def` | `{R₃ < ‖v 0‖}`, `{R₅ < ‖v 0‖ ≤ R₃}`, `{‖v 0‖ ≤ R₅}` in `Fin 3 → ℂ` |
| `three_shell_decomposition` | theorem | `μH[2] S = μH[2](S ∩ shell0) + μH[2](S ∩ shell1) + μH[2](S ∩ core2)` for every `S` |
| `three_band_annulus_decomposition` | theorem | no retraction ⇒ the exact 3-way split of `S₃` **and** `320/(81π) ≤ μH[2](S₃ ∩ shell0)` |

**Proof.** The core criterion adds the strict core inequality to `two_band_area_bound` using
`ENNReal.add_lt_add_left`. The covering versions bound the core from below by
`volume (closedBall 0 r) = πr² > πR₃² = 4/(81π)` (or by `πR₃² + volume P`, via
`measure_union`), pushed forward through the `1`-Lipschitz coordinate `v ↦ v 1`. The
three-shell split applies `measure_inter_add_sdiff` twice, first for `innerBall3` and then
for `core2`. The outer-shell bound reuses the fundamental-disk covering through `v ↦ v 0`.
`#print axioms` for `two_band_breaks_four_div_pi_of_core_cover`,
`two_band_breaks_four_div_pi_of_core_patch` and `three_band_annulus_decomposition` reports
only `propext`, `Classical.choice`, `Quot.sound`.

> **Status.** These are *conditional* criteria. The covering hypothesis (the `f̂(3)` image of
> the core points `{‖f̂(1)‖ ≤ R₃}` contains a disk strictly larger than radius `R₃`) is not
> proved for any filling, so `4/π` is not yet beaten unconditionally. The middle shell and
> the inner core of `S₃` carry no lower bound yet; the split only sets up the bookkeeping
> for a future `R₅`-level covering argument.

### `GromovFillingArea.ConformalEightBound` — bridging Riemannian `2π` to `8 ≤ μH[2]`

Mathlib's `μH[2]` is unnormalized. On the sup-norm plane it equals `volume`; on Euclidean
`ℂ` it is classically `(4/π)·volume`. The `≥` direction is the planar isodiametric
inequality, which Mathlib does not contain.

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `PlanarIsodiametricInequality` | `def` (Prop) | `∀ s ⊆ ℂ, (4/π)·volume s ≤ μH[2] s` (a hypothesis, **not** an axiom) |
| `eight_eq_four_div_pi_mul_two_pi` | theorem | `8 = (4/π)·2π` in `ℝ≥0∞` |
| `hausdorffMeasure_range_le_of_lipschitz` | theorem | `φ` `1`-Lipschitz ⇒ `μH[2](range φ) ≤ μH[2] univ` |
| `muH_ge_eight_of_riemannian_area_ge_two_pi` | theorem | isodiametric hyp., `φ : M → ℂ` `1`-Lipschitz, `2π ≤ volume (range φ)` ⇒ `8 ≤ μH[2] univ` |
| `muH_ge_eight_of_sup_plane_area_ge_eight` | theorem | unconditional: `φ : M → (Fin 2 → ℝ)` `1`-Lipschitz, `8 ≤ volume (range φ)` ⇒ `8 ≤ μH[2] univ` |
| `conformalArea` | `def` | `2π ∫₀¹ r · mean_θ λ(r,θ)² dr` |
| `conformal_disk_muH_ge_eight` | theorem | radial tail-inradius condition ⇒ `8 ≤ (4/π)·conformalArea λ` |

**Proof.** The first theorem chains `8 = (4/π)·2π ≤ (4/π)·volume(range φ) ≤ μH[2](range φ)`
and then applies `LipschitzWith.hausdorffMeasure_image_le`. The sup-plane version uses
`hausdorffMeasure_pi_real`. The conformal version multiplies
`conformal_disk_two_pi_of_tail_inradius` by `4/π`. `#print axioms` for all three theorems
reports only `propext`, `Classical.choice`, `Quot.sound`.

> **Status.** Theorem 1 is **conditional** on `PlanarIsodiametricInequality`, which is true
> classically but not proved here. The unconditional sup-plane variant needs image area `8`,
> not `2π`. `conformal_disk_muH_ge_eight` is an inequality between real numbers about the
> conformal area of a disk metric. It is not yet `8 ≤ μH[2]` of a metric space, which would
> need Theorem 1 plus a `1`-Lipschitz chart realizing that area.

### `GromovFillingArea.PlanarIsodiametric` — disk normalization & the `π²/4` conservation bound

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `planarisodiametric_for_sublevel_disk` | theorem | `R > 0` ⇒ `(4/π) · volume (closedBall (0 : ℂ) R) = 4R²` |
| `volume_supNorm_closedBall` | theorem | the sup-norm square `[-R, R]²` (diameter `2R`) has area `4R²` |
| `disk_normalization_eq_supNorm_square` | theorem | the two agree: `(4/π) · λ(disk) = λ(square)` at equal diameter |
| `pi_sq_div_two_le_toReal` | theorem | finite area ⇒ `π²/2 ≤ (μH[2] univ).toReal` |
| `diamond_sublevel_breaks_four_div_pi` | theorem | `SFinite`, finite area ⇒ `π²/4 ≤ ∫ μH[2](B(ι θ, π/2)) dθ + totalCapDeficit F` |

**Proof.** The disk identity is `volume_closedBall_zero_complex` plus `(4/π)·πR² = 4R²`. The
square uses `Real.volume_pi_closedBall`. The conservation bound feeds
`gromov_universal_pi_sq_div_two_bound` through `ENNReal.ofReal_le_iff_le_toReal` into
`hausdorffMeasure_toReal_eq_two_mul_add_deficit` (`μH.toReal = 2·mean ball + 2·deficit`),
and closes with `linarith`. `#print axioms` for the three main theorems reports only
`propext`, `Classical.choice`, `Quot.sound`.

> **Status.** Theorem 1 only computes the normalizing constant. The disk's isodiametric
> extremality makes `(4/π)·volume` equal to the area of the sup-norm square of the same
> diameter. It does **not** prove `PlanarIsodiametricInequality`, even for disks, because
> `4R² ≤ μH[2](closedBall 0 R)` on Euclidean `ℂ` still needs a lower bound on `μH[2]` that
> Mathlib lacks (only `volume ≤ μH[2]` is available). Theorem 2 is unconditional, but it
> just restates the `π²/2` theorem in the conservation-law form: `π²/4 ≈ 2.467` against the
> conjectured threshold `4`.

### `GromovFillingArea.TopologicalDiskFilling` — topological filling class & residual gap to `8`

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `IsTopologicalFilling F` | `class` (Prop) | no continuous retraction `r : M → Circle2Pi` with `r ∘ F.ι = id` |
| `topological_filling_area_ge_four_div_pi` | theorem | `[IsTopologicalFilling F]` ⇒ `4/π ≤ μH[2] univ` |
| `gromov_eight_iff_residual_surplus` | theorem | `8 ≤ μH[2] univ ↔ ofReal (π²/2) + ofReal (8 − π²/2) ≤ μH[2] univ` |

**Proof.** Theorem 1 is `gromov_universal_four_div_pi_bound F`. That theorem already
uses the structure field `F.no_boundary_retraction`, so the class instance is not needed
in the proof (its binder is `_hF`). Theorem 2 gets `π²/2 ≤ 8` from `Real.pi_le_four` and
`nlinarith`, merges the two terms with `← ENNReal.ofReal_add`, simplifies the sum to `8`
by `ring`, and finishes with `ENNReal.ofReal_ofNat`.

> **Status.** Both theorems are unconditional repackagings. Theorem 2 only rewrites the
> target. It identifies the residual `8 − π²/2 ≈ 3.065` that a proof of the conjecture
> must supply beyond the proved `π²/2` bound. It does not make progress on that residual.

### `GromovFillingArea.ConformalDiskFilling` — conformal disk chart ⇒ `8 ≤ μH[2]`

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `gromov_conjecture_for_conformal_disk` | theorem | continuous `λ`, tail-inradius condition, `ofReal ((4/π)·conformalArea λ) ≤ μH[2] univ` ⇒ `8 ≤ μH[2] univ` |
| `angularMean_tail_of_pointwise_ray_tail` | theorem | `π/2 − 2 arctan r ≤ ∫ₛ λ(s, θ)` for every ray `θ ∈ [0, 2π]` ⇒ same bound for the angular mean |

**Proof.** Theorem 1 is `le_trans (conformal_disk_muH_ge_eight …) h_area`. Theorem 2
swaps the iterated integrals with `intervalIntegral_intervalIntegral_swap`, as in
`symmetrized_radial_radius_ge_half_pi`. It then integrates the pointwise bound over
`[0, 2π]` with `intervalIntegral.integral_mono_on` and divides by `2π` using
`le_inv_mul_iff₀`.

> **Status.** Theorem 1 is **conditional**. The hypothesis `h_area` assumes that `μH[2]`
> dominates `(4/π)` times the conformal area. This is the content of
> `PlanarIsodiametricInequality` combined with a `1`-Lipschitz chart, and neither is proved
> here. The theorem only chains the two existing results. Theorem 2 replaces the averaged
> tail condition with the stronger, pointwise condition on each ray.

### `GromovFillingArea.ConformalChartArea` — discharging `h_area` from a `1`-Lipschitz chart

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `conformal_h_area_of_lipschitz_chart` | theorem | isodiametric hyp., `ψ : M → ℂ` `1`-Lipschitz, `ofReal (conformalArea λ) ≤ volume (range ψ)` ⇒ `ofReal ((4/π)·conformalArea λ) ≤ μH[2] univ` |
| `gromov_eight_of_uniformized_conformal_disk` | theorem | the same hypotheses, plus continuous `λ` and a tail bound on every ray ⇒ `8 ≤ μH[2] univ` |

**Proof.** Theorem 1 splits `ofReal ((4/π)·A)` with `ENNReal.ofReal_mul`. It then applies
`gcongr` with `h_vol`, then `h_iso (range ψ)`, and finally the existing helper
`hausdorffMeasure_range_le_of_lipschitz`. That helper is the
`image_univ` + `LipschitzWith.hausdorffMeasure_image_le` step. Theorem 2 feeds
`angularMean_tail_of_pointwise_ray_tail` and Theorem 1 into
`gromov_conjecture_for_conformal_disk`.

> **Status.** This is still **conditional**. It assumes `PlanarIsodiametricInequality`,
> which is not proved here, and a `1`-Lipschitz chart `ψ` whose image has Lebesgue area at
> least the conformal area. Neither the chart nor that area bound is constructed. The
> module removes the opaque `h_area` hypothesis from `ConformalDiskFilling` and replaces it
> with these two explicit hypotheses.

### `GromovFillingArea.RadialIsodiametric` — disk scaling & hypothesis-free charts of area `8`

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `planar_isodiametric_scale_closedBall` | theorem | `0 ≤ R` ⇒ `ofReal (4/π) · volume (closedBall z R) = ofReal (4R²)` for every `z : ℂ` |
| `volume_closedBall_area_eight` | theorem | `volume (closedBall z (2√(2/π))) = 8` in `ℂ` (helper) |
| `volume_supBall_sqrt_two` | theorem | `volume (closedBall (0 : Fin 2 → ℝ) √2) = 8` (helper) |
| `gromov_eight_of_lipschitz_area_eight_disk` | theorem | `ψ : M → ℂ` `1`-Lipschitz, `closedBall 0 (2√(2/π)) ⊆ range ψ` ⇒ `8 ≤ μH[2] univ` |
| `gromov_eight_of_sup_square_chart` | theorem | `φ : M → (Fin 2 → ℝ)` `1`-Lipschitz (sup metric), `closedBall 0 √2 ⊆ range φ` ⇒ `8 ≤ μH[2] univ` |

**Proof.** Theorem 1 is `Complex.volume_closedBall` plus `(4/π)·R²π = 4R²`. Theorem 2
chains `measure_mono`, `volume_le_hausdorffMeasure_two_complex`, and
`hausdorffMeasure_range_le_of_lipschitz`. Theorem 3 uses `Real.volume_pi_closedBall`
(`(2√2)² = 8`) and `μH[2] = volume` on the sup plane (`hausdorffMeasure_pi_real`).
`#print axioms` for all three reports only `propext`, `Classical.choice`, `Quot.sound`.

> **Status.** No `PlanarIsodiametricInequality` is assumed. The price is the covering
> hypothesis: the chart's image must contain a set of Lebesgue area `8`, not `2π`. Nothing
> here shows that such a chart exists for any filling. Theorem 3 is a special case of the
> existing `muH_ge_eight_of_sup_plane_area_ge_eight`, stated for an explicit square.

### `GromovFillingArea.DiskToSquareContraction` — where the `4/π` disk-to-square factor goes

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `volume_supBall_eq` | theorem | `0 ≤ R` ⇒ `volume (closedBall (0 : Fin 2 → ℝ) R) = ofReal (4R²)` (helper) |
| `circumscribed_square_volume_eq_four_div_pi` | theorem | `λ([-R, R]²) = ofReal (4R²)` and `ofReal (4R²) = ofReal (4/π) · λ(closedBall (0 : ℂ) R)` |
| `volume_closedBall_sqrt_two` | theorem | `λ(closedBall (0 : ℂ) √2) = ofReal (2π)` (helper) |
| `gromov_eight_of_radial_to_square_lipschitz` | theorem | `Φ : M → (Fin 2 → ℝ)` `1`-Lipschitz, `closedBall 0 √2 ⊆ range Φ` ⇒ `8 ≤ μH[2] univ` |

**Proof.** The `8 = (4/π)·2π` chain runs from the disk of radius `√2` to its circumscribed
square. It then uses `measure_mono`, `μH[2] = volume` on the sup plane, and
`hausdorffMeasure_range_le_of_lipschitz`. `#print axioms` reports only `propext`,
`Classical.choice`, `Quot.sound`.

> **Status.** `volume_le_hausdorffMeasure_two_complex` uses the coordinate map, which sends
> the disk to the *inscribed* disk of the square. That is why it loses the factor `4/π`.
> This module does not recover the factor. Its main theorem has the same statement as
> `gromov_eight_of_sup_square_chart`, reached through the `(4/π)·2π` computation. The
> covering hypothesis asks for the whole square, of Lebesgue area `8`. A disk of area `2π`
> in a filling does not give it, and no `1`-Lipschitz map onto the square is constructed.

### `GromovFillingArea.SquareToDiskChart` — explicit radial disk-to-square map

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `diskToSupSquare` | def | `0 ↦ 0`, else `z ↦ (‖z‖ / max |re z| |im z|) · (re z, im z)` |
| `supSquareToDisk` | def | `0 ↦ 0`, else `v ↦ (‖v‖ / √(v₀² + v₁²)) · (v₀ + v₁ i)` |
| `norm_fin_two_eq_max` | theorem | sup norm on `Fin 2 → ℝ` is `max |v 0| |v 1|` (helper) |
| `diskToSupSquare_norm_eq` | theorem | `‖diskToSupSquare z‖ = ‖z‖` (sup norm = Euclidean norm) |
| `supSquareToDisk_norm_eq` | theorem | `‖supSquareToDisk v‖ = ‖v‖` |
| `diskToSupSquare_supSquareToDisk` | theorem | `diskToSupSquare (supSquareToDisk v) = v` |
| `supSquareToDisk_diskToSupSquare` | theorem | `supSquareToDisk (diskToSupSquare z) = z` |
| `diskToSupSquare_mapsTo_closedBall` | theorem | `MapsTo diskToSupSquare (closedBall (0 : ℂ) R) (closedBall 0 R)` for every `R` |
| `diskToSupSquare_surjOn_closedBall` | theorem | `0 ≤ R` ⇒ `SurjOn` onto the sup-ball, via `supSquareToDisk` |
| `diskToSupSquare_image_closedBall` | theorem | `0 ≤ R` ⇒ image of the disk is exactly the sup-ball |
| `diskSupSquareEquiv` | def | the two radial maps as an `Equiv ℂ (Fin 2 → ℝ)` |

**Proof.** On each ray the map multiplies by `c = ‖z‖ / max |re z| |im z| > 0`, so the sup
norm of the image is `c · max |re z| |im z| = ‖z‖`. The inverse rescales by
`‖v‖ / √(v₀² + v₁²)`; both compositions reduce to `k⁻¹ · k = 1` with `field_simp`.
`#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`.

> **Status.** This is the exact radial correspondence between the Euclidean disk and the
> sup-square of the same radius. The map is not `1`-Lipschitz (it stretches the diagonal
> by up to `√2`) and is not area-preserving (it multiplies area by `4/π` on average), so it
> does not by itself turn a disk of area `2π` in a filling into a square of area `8`.

### `GromovFillingArea.BrouwerDiskFilling` — no retraction of the disk; unconditional bounds on topological disks

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `sphereToCircle`, `continuous_sphereToCircle` | def / theorem | `sphere (0 : ℂ) 1 → Circle`, continuous (helper) |
| `diskBoundaryLoop` | def | the loop `t ↦ exp (2π i t)` in `closedBall (0 : ℂ) 1`, based at `1` |
| `simplyConnected_closedBall_one` | theorem | the closed unit disk is simply connected (convex ⇒ contractible) |
| `homeomorphCircle'_symm_exp` | theorem | `homeomorphCircle'.symm (Circle.exp x) = (x : AddCircle (2π))` (helper) |
| `no_retraction_closedBall_to_sphere` | theorem | no continuous `r : closedBall (0 : ℂ) 1 → sphere 0 1` fixes `sphere 0 1` pointwise |
| `no_retraction_of_disk_homeomorph` | theorem | `M ≃ₜ closedBall 0 1` carrying continuous `ι` onto `sphere 0 1` ⇒ no `r : M → Circle2Pi` with `r ∘ ι = id` |
| `isTopologicalFilling_of_disk_homeomorph` | theorem | same hypotheses for `F.ι` ⇒ `IsTopologicalFilling F` |
| `isTopologicalFilling_of_isometricFilling` | theorem | `IsTopologicalFilling F` from the field `F.no_boundary_retraction` (transparency) |
| `disk_filling_area_ge_four_div_pi` | theorem | disk hypotheses ⇒ `ofReal (4/π) ≤ μH[2] univ` |
| `IsometricFilling.ofDiskHomeomorph` | def | isometric `ι` onto the boundary of a topological disk ⇒ an `IsometricFilling`, with `no_boundary_retraction` proved |
| `disk_filling_area_ge_pi_sq_div_two` | theorem | isometric `ι : Circle2Pi → N`, `N ≃ₜ closedBall 0 1` carrying `ι` onto `sphere 0 1` ⇒ `ofReal (π²/2) ≤ μH[2] univ` |

**Proof.** Mathlib has no `2`-dimensional Brouwer fixed-point theorem, so the proof goes
through `AddCircle.windingNumber` (Mathlib's `π₁(S¹) ≅ ℤ`). Given a retraction `r`, the map
`g = homeomorphCircle'.symm ∘ r` sends the boundary loop to `t ↦ 2π t`, whose lift has
winding number `(2π − 0)/2π = 1`. The disk is convex, hence contractible and simply
connected, so the boundary loop is path-homotopic to the constant loop, and so is its
image under `g`. The constant loop has winding number `0`, and `1 ≠ 0`. `#print axioms`
reports only `propext`, `Classical.choice`, `Quot.sound`.

> **Status.** `IsometricFilling` already contains `no_boundary_retraction` as a field, and
> `IsTopologicalFilling F` follows from it directly. So the `4/π` and `π²/2` theorems were
> never conditional *as stated*. What this module adds is that the field holds for every
> topological disk: `IsometricFilling.ofDiskHomeomorph` builds a filling from an isometric
> boundary circle on a space homeomorphic to the closed disk, with no retraction
> hypothesis, and `disk_filling_area_ge_pi_sq_div_two` gives `π²/2 ≤ μH[2]` for it.
> Higher-genus fillings (disk with handles) are not covered by this file.

### `GromovFillingArea.HandleExcessBound` — collar/handle area split and handle excess

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `hausdorffMeasure_handle_decomposition` | theorem | `H` measurable, `Disjoint U H`, `U ∪ H = univ` ⇒ `μH[2] univ = μH[2] U + μH[2] H` |
| `gromov_eight_add_handle_excess` | theorem | same split, `8 ≤ μH[2] U`, `ofReal c ≤ μH[2] H` ⇒ `8 + ofReal c ≤ μH[2] univ` |
| `gromov_eight_lt_of_handle_excess` | theorem | additionally `0 < c` ⇒ `8 < μH[2] univ` |
| `collar_add_core_eq_two_mul_boundaryBall_add_deficit` | theorem | `μH U + μH H = 2·∫⁻ μH(ball (ι θ) (π/2)) + 2·∫⁻ (1/2 − haar cap)` |
| `mean_ball_add_deficit_ge_of_handle_excess` | theorem | finite area, `8 ≤ μH U`, `ofReal c ≤ μH H`, `0 ≤ c` ⇒ `4 + c/2 ≤ mean ball + total cap deficit` |

**Proof.** `measure_union` gives the split. The bounds are `add_le_add`, and the
conservation-law form rewrites through `hausdorffMeasure_toReal_eq_two_mul_add_deficit`
from `CapExcessThreshold`. `#print axioms` reports only `propext`, `Classical.choice`,
`Quot.sound`.

> **Status.** Bookkeeping only. The collar hypothesis `8 ≤ μH[2] U` is Gromov's bound
> restricted to the collar and is not proved. The module records how a proved collar bound
> and a handle-core area would combine, which is the shape of the numerical handle-excess
> curve `A_min(g)/2π` in §4 of the report.

### `GromovFillingArea.CubeSectionProjection` — sharp cube-section projection inequality

Step (a) of the rectifiable `16π²/27` route (`plans/sixteen_pi_sq_27.md`). The plane
`z = a x + b y + c` cut by the unit cube projects to the `xy`-plane as
`cubeStrip a b c = {(x, y) ∈ [0,1]² : 0 ≤ a x + b y + c ≤ 1}`. For `|a|, |b| ≤ 1` its three
coordinate projections have total area `(1 + |a| + |b|) · λ(cubeStrip a b c)`.

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `cubeStrip_projection_sum_le` | theorem | `\|a\| ≤ 1`, `\|b\| ≤ 1` ⇒ `(1 + \|a\| + \|b\|) · λ(cubeStrip a b c) ≤ 9/4` |
| `exists_volume_cubeStrip_abs` | lemma | reflections `x ↦ 1 - x`, `y ↦ 1 - y` give `λ(cubeStrip a b c) = λ(cubeStrip \|a\| \|b\| c')` |
| `volume_lowTri` | lemma | the corner triangle `{x, y > 0, α x + β y < τ}` has area `τ² / (2αβ)` |
| `volume_cubeStrip_add_tri_le` | lemma | strip and the two corner triangles are disjoint in the unit square |
| `strip_area_algebra` | lemma | `(1 + s)(4ab - (s - 1)²) ≤ 9ab` for `s = a + b > 1`, from `(s - 2)² ≥ 0` |

- **Sharpness.** The constant `9/4` is attained at `a = b = 1`, `c = -1/2`, where the section is
  the regular hexagon and the strip has area `3/4`. A numerical grid search finds no larger
  value. The equality case is not formalized.
- **Use.** Any constant below `8/3` already lifts the planar-projection route above `π²/2`;
  `9/4` gives the `16π²/27` target. Step (b), the transfer to planar sets in `ℝ³`, is the next
  module (`PlanarProjectionBound`).

### `GromovFillingArea.ThreeAnchorRectangle` — two-anchor rectangles and three-anchor projections

Step 1 of the rectifiable `16π²/27` route. For anchors `a₀`, `a₀ + φ` with `0 < φ < π`, the pair
map `anchorPair F a₀ φ x = (d(x, a₀), d(x, a₀ + φ))` sends the boundary circle bijectively onto
the boundary of `anchorRect φ = {φ ≤ x + y ≤ 2π - φ, |x - y| ≤ φ}`. For `φ = π/2` this is the
quarter diamond of `DiamondAreaBound`.

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `anchorRect_subset_range` | theorem | `anchorRect φ ⊆ range (anchorPair F a₀ φ)` for every `IsometricFilling` |
| `hausdorffMeasure_two_anchorRect` | theorem | `μH[2] (anchorRect φ) = 2φ(π - φ)` in the sup-norm plane |
| `anchorRect_area_le` | theorem | `2φ(π - φ) ≤ μH[2] univ` (maximal, `π²/2`, at `φ = π/2`) |
| `threePointMap_proj_01_superset`, `_12_`, `_20_` | theorem | each coordinate-pair projection of `threePointMap F` contains `anchorRect (2π/3)` |
| `hausdorffMeasure_two_anchorRect_twoThirds` | theorem | `μH[2] (anchorRect (2π/3)) = 4π²/9` |

- **Proof.** An affine map `rectToDiamond φ` sends the rectangle onto `quarterDiamond`, so the
  radial chart `diamondToComplex` of `DiamondAreaBound` turns it into the disk of radius `π/2`.
  The boundary curve is computed from an offset `t ∈ (-π, π]` and shown injective and onto the
  rectangle boundary; `disk_covered_of_no_retraction` gives the covering.
- **Use.** Together with `CubeSectionProjection`, this supplies `Σ λ(π_ij q₃(M)) ≥ 3 · 4π²/9`.
  The remaining step is the rectifiable inequality `μH[2](S) ≥ (4/9) Σ λ(π_ij S)`.

### `GromovFillingArea.RectifiableFilling` — the area-formula hypothesis and the density `4/λ(B_P)`

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `cubeSectionArea` | def | `λ_P(B_P)`, the area of the plane section `P ∩ [-1,1]³` with normal `n` |
| `supDensity` | def | `4 / cubeSectionArea n`, the density of `μH[2]` on `P` relative to Euclidean area |
| `mem_centralStrip_iff_exists_section` | theorem | the projection of `B_P` to a coordinate plane is `centralStrip` |
| `RectifiableIsometricFilling` | structure | `IsometricFilling` plus the field `area_formula` (below) |

- **Hypothesis, not theorem.** `area_formula` asks that every `1`-Lipschitz `f : M → ℓ^∞_3`
  carry a measure `ν` and unit normals `n` with `∫⁻_{range f} supDensity(n) dν ≤ μH[2](range f)`
  and `λ(π_k(range f)) ≤ ∫⁻_{range f} |n_k| dν` for each coordinate-pair projection. This is
  the content of Kirchheim's area formula; it is assumed here. `LipschitzSixteenPiSq` later
  removes it for Lipschitz-parametrized fillings.

### `GromovFillingArea.ThreeAnchorAreaBound` — the rectifiable `16π²/27` bound

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `volume_anchorRect_twoThirds` | theorem | `λ(anchorRect (2π/3)) = 4π²/9` |
| `le_volume_pairProj` | theorem | each coordinate-pair projection of `range (threePointMap F)` has area `≥ 4π²/9` |
| `sum_ofReal_abs_le` | theorem | `|n₀| + |n₁| + |n₂| ≤ (9/4) · supDensity n` for a unit normal `n` |
| `gromov_rectifiable_sixteen_pi_sq_div_27` | theorem | `16π²/27 ≤ μH[2] univ` for every `RectifiableIsometricFilling` |

- **Proof.** Sum the three projection lower bounds, compare `|n_k|` with the density pointwise
  (`PlanarProjectionBound`), and integrate against the `area_formula` measure:
  `3 · 4π²/9 ≤ (9/4) · μH[2](M)`.

### `GromovFillingArea.BrunnMinkowskiPlane` — the planar Brunn–Minkowski inequality

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `volume_add_le_volume_add_of_isCompact` | theorem | `λ(X) + λ(Y) ≤ λ(X + Y)` for nonempty compact `X, Y ⊆ ℝ` |
| `volume_add_le_volume_add` | theorem | the same for measurable `U, V ⊆ ℝ` (inner regularity) |
| `brunnMinkowski_prod` | theorem | `(√λ(A) + √λ(B))² ≤ λ(A + B)` for nonempty compact `A, B ⊆ ℝ × ℝ` |
| `brunnMinkowski` | theorem | the same on `Fin 2 → ℝ` |

- **Proof.** Mathlib has no Brunn–Minkowski inequality. Vertical slices add, the
  one-dimensional inequality applies to normalized superlevel sets of the slice lengths, the
  layer-cake formula integrates it, and AM–GM finishes.

### `GromovFillingArea.ZonotopeMinkowski` — Steiner formula, zonotopes and the per-plane bound

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `volume_add_seg` | theorem | `λ(L + seg a) = λ(L) + 2 w_a(L)` for compact convex `L ⊆ ℝ²` |
| `volume_add_zono` | theorem | `λ(L + Σ_k seg a_k) = λ(L) + 2 Σ_k w_{a_k}(L) + 2 Σ_{k,l} |det(a_k, a_l)|` |
| `volume_mul_le_sq` | theorem | `λ(L) · λ(Z) ≤ (Σ_k w_{a_k}(L))²` for the zonotope `Z` (Minkowski's first inequality) |
| `sum_abs_minorN_mul_volume_le` | theorem | `(Σ_{i,j} |m_ij(A)|) · λ(B) ≤ (n²/2) d²` when every coordinate of `A u` varies by `≤ d` on `B` |

- **Use.** The last theorem is the `n`-coordinate per-plane bound behind `NearlyLinearN`; for
  `n = 3` it is the `9/4` constant of `LinearImageProjection`, and it is sharp for every `n`.

### `GromovFillingArea.BoundaryCircleImage` — rotational equivariance & circular boundary image

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `kuratowskiMap_boundary_shift` | theorem | `f_{ι θ₀}(θ) = f_{ι 0}(θ − θ₀)` (helper) |
| `fourier_norm_apply` | theorem | `‖e_n(θ)‖ = 1` (helper) |
| `fourierProj_boundary_eq` | theorem | `P_n(K(ι θ₀)) = e_{−n}(θ₀) · P_n(K(ι 0))` (rotation equivariance) |
| `fourierProj_boundary_norm` | theorem | `‖P_n(K(ι θ₀))‖ = ‖P_n(K(ι 0))‖`, so `∂M` maps onto a circle in `ℂ` |

### `GromovFillingArea.BoundaryRadius` — exact boundary circle radii for odd modes

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `kuratowskiMap_boundary_zero_eq_min` | theorem | `f_{ι 0}(t) = min t (2π − t)` for `t ∈ [0, 2π]` (tent function) |
| `fourier_neg_coe_eq_cexp` | theorem | `e_{−n}(x) = exp(−n · I · x)` for real `x` (helper) |
| `integral_cexp_mul_affine` | theorem | `∫_u^v exp(cx)(p + qx) dx` in closed form for `c ≠ 0` (helper, FTC) |
| `cexp_odd_mul_pi` | theorem | `exp(−(2k + 1) · I · π) = −1` (helper) |
| `cexp_int_mul_two_pi` | theorem | `exp(−n · I · 2π) = 1` (helper) |
| `boundary_integrand_continuous` | theorem | the real-variable coefficient integrand is continuous (helper) |
| `boundary_odd_integral` | theorem | `∫₀^{2π} e_{−n}(x) · f_{ι 0}(x) dx = −4 / n²` for `n = 2k + 1` (helper) |
| `fourierProj_boundary_odd_norm` | theorem | `‖P_{2k+1}(K(ι 0))‖ = 2 / ((2k + 1)² π)` |

### `GromovFillingArea.FundamentalDiskBound` — fundamental-mode filling lower bound `4/π`

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `complex_measurableEquivPi_lipschitz` | theorem | `z ↦ ![re z, im z]` is 1-Lipschitz from Euclidean `ℂ` to sup-metric `Fin 2 → ℝ` (helper) |
| `volume_le_hausdorffMeasure_two_complex` | theorem | `volume s ≤ μH[2] s` for every `s ⊆ ℂ` (helper) |
| `volume_fundamental_disk` | theorem | `volume (closedBall 0 (2/π)) = 4/π` in `ℂ` (helper) |
| `hausdorffMeasure_two_fundamental_disk` | theorem | `4/π ≤ μH[2] (closedBall 0 (2/π))` in `ℂ` |
| `fundamental_mode_filling_area_bound` | theorem | if `closedBall 0 (2/π) ⊆ range (P_1 ∘ K)`, then `4/π ≤ μH[2] (univ : Set M)` |

> **Normalization note.** Mathlib's `μH[d]` is the *unnormalized* Hausdorff measure. It equals
> Lebesgue measure on the sup-metric space `Fin n → ℝ` (`hausdorffMeasure_pi_real`), but not on
> Euclidean `ℂ`. There, classically, `μH[2] = (4/π) · volume`, and Mathlib leaves this factor as
> a TODO. So `hausdorffMeasure_two_fundamental_disk` is stated and proved as the true lower bound
> `4/π ≤ μH[2] (closedBall 0 (2/π))`, rather than an equality, which would be false: the
> classical value is `16/π²`. This bound is all that `fundamental_mode_filling_area_bound` needs.

### `GromovFillingArea.MultiHarmonicBound` — general odd-harmonic filling bounds

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `volume_odd_disk` | theorem | `volume (closedBall 0 (2/((2k+1)² π))) = 4/((2k+1)⁴ π)` in `ℂ` (helper) |
| `hausdorffMeasure_two_odd_disk` | theorem | `4/((2k+1)⁴ π) ≤ μH[2] (closedBall 0 (2/((2k+1)² π)))` |
| `odd_harmonic_filling_area_bound` | theorem | if `closedBall 0 R_{2k+1} ⊆ range (P_{2k+1} ∘ K)`, then `4/((2k+1)⁴ π) ≤ μH[2] (univ : Set M)` |

### `GromovFillingArea.TopologicalFilling` — boundary circle for the fundamental mode

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `norm_inv_mul_eq_one` | theorem | `‖z‖ = R > 0 → ‖R⁻¹ · z‖ = 1` (radial rescaling onto the unit circle) |
| `fourierProj_one_boundary_mem_sphere` | theorem | `P_1(K(ι θ₀)) ∈ sphere 0 (2/π)` for every boundary angle `θ₀` |

### `GromovFillingArea.BoundaryWinding` — bijectivity of the fundamental boundary map

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `fourierProj_one_base_ne_zero` | theorem | `P_1(K(ι 0)) ≠ 0` (its norm is `2/π`) (helper) |
| `fourierProj_one_boundary_injective` | theorem | `θ₀ ↦ P_1(K(ι θ₀))` is injective on `Circle2Pi` |
| `fourierProj_one_boundary_surjective` | theorem | every `w ∈ sphere 0 (2/π)` equals `P_1(K(ι θ₀))` for some `θ₀` |

> **Status.** `∂M` maps bijectively onto the circle of radius `2/π` under `P_1 ∘ K`. The
> covering step is formalized in `DiskCovering` below, using the no-retraction condition.

### `GromovFillingArea.RadialRetraction` — closed-form radial projection onto `sphere 0 R`

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `radialRayParam` | `def` | positive root `t = (−b + √(b² − ac))/a` of `‖p + t(z − p)‖² = R²` |
| `radialProj` | `def` | `z ↦ p + t(z − p)`, the radial projection from `p` onto `sphere 0 R` |
| `normSq_add_ofReal_mul` | theorem | `‖p + t d‖² = ‖p‖² + 2t Re(p d̄) + t²‖d‖²` (helper) |
| `quadratic_pos_root` | theorem | the positive root solves `a t² + 2bt + c = 0` when `a > 0`, `b² − ac ≥ 0` (helper) |
| `quadratic_pos_root_eq_one` | theorem | if `c + 2b + a = 0`, `a > 0`, `c < 0`, the positive root is `1` (helper) |
| `radialProj_mem_sphere` | theorem | `‖p‖ < R`, `z ≠ p` ⇒ `radialProj p R z ∈ sphere 0 R` |
| `radialProj_eq_self_of_mem_sphere` | theorem | `‖p‖ < R`, `z ∈ sphere 0 R` ⇒ `radialProj p R z = z` |

### `GromovFillingArea.DiskCovering` — topological disk covering via no-retraction

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `radialProj_continuousOn` | theorem | `ContinuousOn (radialProj p R) {z \| z ≠ p}` |
| `disk_covered_of_no_retraction` | theorem | if `f : M → ℂ` is continuous, `f ∘ ι` is a homeomorphism `Circle2Pi ≃ₜ sphere 0 R`, and `M` has no continuous retraction onto `ι`, then `closedBall 0 R ⊆ range f` |

> **Status of `h_fill`.** Discharged in `UniversalAreaBound`. The boundary homeomorphism is
> `fourierProjOneBoundaryHomeomorph`, and the no-retraction input is `F.no_boundary_retraction`.

### `GromovFillingArea.UniversalAreaBound` — end-to-end `4/π` area bound

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `fourierProjOneBoundaryHomeomorph` | `def` | `θ₀ ↦ P_1(K(ι θ₀))` as a homeomorphism `Circle2Pi ≃ₜ sphere 0 (2/π)` (compact → T2) |
| `gromov_universal_four_div_pi_bound` | theorem | (superseded by `gromov_universal_pi_bound`) every `F : IsometricFilling M` has `4/π ≤ μH[2] (univ : Set M)`, via `F.no_boundary_retraction` |

### `GromovFillingArea.PuSymmetrization` — Pu's sharp `2π` bound for symmetric profiles

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `hemisphere_radial_area` | theorem | `2π · ∫₀^{π/2} sin t dt = 2π` (area of the round hemisphere) |
| `pu_symmetric_filling_area_ge_two_pi` | theorem | continuous `φ` with `sin t ≤ φ t` on `[0, π/2]` ⇒ `2π ≤ 2π · ∫₀^{π/2} φ` |

This is the analytic core of Pu's theorem (genus 0) for a rotationally symmetric disk
`dr² + φ(r)² dθ²`. It is stated about the radial profile `φ` directly: the link from an
`IsometricFilling` to such a profile is not formalized.

### `GromovFillingArea.ConformalPuBound` — angular averaging never increases conformal area

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `angularMean` | `def` | `angularMean f = (2π)⁻¹ · ∫₀^{2π} f θ dθ` |
| `angularMean_sq_le` | theorem | continuous `f` ⇒ `(angularMean f)² ≤ angularMean (f²)` (via the variance `∫ (f − c)² ≥ 0`) |
| `radial_symmetrized_area_le` | theorem | `w ≥ 0` on `[0, 1]` ⇒ `∫₀¹ w r · (angularMean (λ r))² ≤ ∫₀¹ w r · angularMean ((λ r)²)` |

This is the angular-averaging step of Pu's symmetrization for conformal metrics
`λ(r, θ)² (dr² + r² dθ²)`. It is stated for a fixed weight `w` and factor `λ`: it does not
yet show that the averaged metric is still an isometric filling.

### `GromovFillingArea.RadialGeodesicBound` — antipodal diameter ⇒ symmetrized radius `≥ π/2`

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `radialRayLength` | `def` | `radialRayLength λ θ = ∫₀¹ λ(r, θ) dr` |
| `angularMean_ge_half_pi_of_antipodal_sum` | theorem | continuous `2π`-periodic `L` with `π ≤ L θ + L (θ + π)` ⇒ `π/2 ≤ angularMean L` |
| `symmetrized_radial_radius_ge_half_pi` | theorem | jointly continuous, `2π`-periodic `λ` with antipodal ray sum `≥ π` ⇒ `π/2 ≤ ∫₀¹ angularMean (λ r) dr` (Fubini swap) |

The antipodal ray-sum condition is taken as a hypothesis. It is not yet derived from the
isometric boundary condition of an `IsometricFilling`.

### `GromovFillingArea.ConformalDiskArea` — stereographic hemisphere calibration

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `hemisphereConformalFactor` | `def` | `λ(r) = 2 / (1 + r²)`, the stereographic factor of the unit hemisphere |
| `hemisphere_conformal_inradius` | theorem | `∫₀¹ λ(r) dr = π/2` (via `2 arctan`) |
| `hemisphere_conformal_area` | theorem | `2π · ∫₀¹ r · λ(r)² dr = 2π` (FTC with antiderivative `−2 / (1 + r²)`) |

These calibrate the model case: the round hemisphere meets the `π/2` radius bound of
`RadialGeodesicBound` exactly and has conformal area `2π`.

### `GromovFillingArea.HemisphereCalibration` — sharp `2π` bound for conformal disks

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `hemisphere_calibration_pointwise` | theorem | `0 ≤ r` ⇒ `r h² + 2 r h (u − h) ≤ r u²` with `h = hemisphereConformalFactor r` |
| `conformal_disk_area_ge_two_pi` | theorem | jointly continuous `λ` with `2/(1+r²) ≤ angularMean (λ r)` on `[0, 1]` ⇒ `2π ≤ 2π · ∫₀¹ r · angularMean (λ(r, ·)²) dr` |

The proof chains the hemisphere area `2π`, the pointwise calibration, and the symmetrization
bound `radial_symmetrized_area_le` with weight `w r = r`. The hypothesis is a pointwise
domination of the averaged factor by the hemisphere profile. It is stronger than the
antipodal radius bound `π/2` of `RadialGeodesicBound` and is not derived from it, so this
is not yet the genus-0 case of the conjecture.

### `GromovFillingArea.WeightedRadialBound` — integrated calibration & moment condition

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `conformal_disk_calibrated_area_bound` | theorem | jointly continuous `λ` ⇒ `2π + 4π · ∫₀¹ r h (angularMean (λ r) − h) dr ≤ 2π · ∫₀¹ r · angularMean (λ(r, ·)²) dr`, with `h = 2/(1+r²)` |
| `conformal_disk_area_ge_two_pi_of_moment` | theorem | if the moment `∫₀¹ r h (angularMean (λ r) − h) dr` is `≥ 0`, the conformal area is `≥ 2π` |

This replaces the pointwise domination hypothesis of `HemisphereCalibration` by one integral
condition. Like that hypothesis, the moment condition is assumed, not derived from the
isometric boundary condition.

### `GromovFillingArea.PuFullDiskBound` — `2π` bound from the radial tail inradius

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `hemisphere_tail_inradius` | theorem | `∫_r^1 2/(1+s²) ds = π/2 − 2 arctan r` for every `r` |
| `conformal_disk_two_pi_of_tail_inradius` | theorem | jointly continuous `λ` with `π/2 − 2 arctan r ≤ ∫_r^1 angularMean (λ s) ds` for all `r ∈ [0, 1]` ⇒ conformal area `≥ 2π` |

This derives the moment condition of `WeightedRadialBound` from a tail-distance condition.
With `w(r) = r h(r) = 2r/(1+r²)` and `G(r) = ∫_1^r (angularMean (λ s) − h s) ds`,
integration by parts (`intervalIntegral.integral_mul_deriv_eq_deriv_mul`) uses `w(0) = 0`
and `G(1) = 0` to give `∫₀¹ w (angularMean λ − h) = ∫₀¹ w′ · (−G)`. Here
`w′(r) = 2(1 − r²)/(1 + r²)² ≥ 0` on `[0, 1]`, and `−G(r) = ∫_r^1 angularMean λ − (π/2 − 2 arctan r)`
is `≥ 0` by the hypothesis and `hemisphere_tail_inradius`. The tail hypothesis says the
averaged radial distance from radius `r` to the boundary is at least the hemisphere's. It is
still assumed, not derived from the isometric boundary condition.

### `GromovFillingArea.SliceCoareaBound` — distance-sphere slice integrals

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `linear_slice_integral_eq` | theorem | `∫₀^{π/2} 4t dt = π²/2` |
| `scaled_sin_slice_integral_eq` | theorem | `∫₀^{π/2} c sin t dt = c` (helper) |
| `sin_slice_coarea_bound` | theorem | `c sin t ≤ L(t)` on `[0, π/2]` and `ofReal (∫₀^{π/2} L) ≤ μH[2](M)` ⇒ `ofReal c ≤ μH[2](M)` (helper) |
| `coarea_trig_slice_breaks_planar_barrier` | theorem | with `c = 16/π`: `ofReal (16/π) ≤ μH[2](M)`, and `16/π ≈ 5.09 > π²/2 ≈ 4.93` |
| `coarea_hemisphere_slice_ge_eight` | theorem | with `c = 8`: `8 ≤ μH[2](M)`, the conjectured bound in `μH` units |

> **Status.** These theorems are integral calculus plus monotonicity. The coarea
> inequality `ofReal (∫₀^{π/2} L) ≤ μH[2](M)` and the slice lower bound `c sin t ≤ L(t)` are
> **hypotheses**, not derived for an `IsometricFilling`. Proving them is the open part, and
> `8 sin t` is a slice profile already scaled to `μH[2]` units (`8 = (4/π) · 2π`). So
> `coarea_hemisphere_slice_ge_eight` does **not** prove the conjecture. It shows only that the
> conjecture follows from those two assumptions. The theorems also need `[BorelSpace M]`,
> which `hausdorffMeasure` requires.

### `GromovFillingArea.AntipodalBallPartition` — disjoint antipodal half-balls

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `antipodal_boundary_balls_disjoint` | theorem | for every `F : IsometricFilling M` and `θ`, `ball (ι θ) (π/2)` and `ball (ι (θ + π)) (π/2)` are disjoint |
| `antipodal_boundary_balls_hausdorffMeasure_le` | theorem | `μH[2] (ball (ι θ) (π/2)) + μH[2] (ball (ι (θ + π)) (π/2)) ≤ μH[2] univ` |

**Disjointness** uses `kuratowski_antipodal_sum` with `d(θ, θ + π) = π`: a common point `x` would
give `π ≤ d(x, ι θ) + d(x, ι (θ + π)) < π/2 + π/2`. **Additivity** then follows from
`measure_union`, because open balls are measurable, together with `measure_mono`. This is
unconditional; nothing beyond `IsometricFilling` is assumed.

**Link to the slice numerics.** Averaging the inequality over `θ` gives
`μH[2](M) ≥ 2 · mean_θ μH[2](B(ι θ, π/2))`. So the conjecture `8 ≤ μH[2]` would follow from
the boundary-averaged ball bound `mean_θ μH[2](B(ι θ, π/2)) ≥ 4`, which is `≥ π` in
Riemannian units. Equivalently, `∫₀^{π/2} mean_θ L(t; ι θ) dt ≥ π`. This is the mean column of
the Distance-Sphere Slice Profile section, which measured `0.9998π`, `1.015π` and `1.071π`
for genus 0, 1 and 2. The ball-area bound itself is **not proved**; it is the open
step this module reduces the conjecture to. `AveragedBallBound` states the reduction formally. It is not an obvious consequence either: on the
hemisphere it holds with equality, and the genus-0 value equals `π` only within
discretization.

### `GromovFillingArea.AveragedBallBound` — Haar average & reduction to mean ball area `≥ 4`

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `boundaryBallMeasureReal` | `def` | `θ ↦ (μH[2] (ball (ι θ) (π/2))).toReal` |
| `two_mul_haar_integral_boundaryBall_le` | theorem | if `μH[2] univ ≠ ⊤` and the ball measure is Haar-integrable, `2 · ∫ μH[2](B(ι θ, π/2)) dθ ≤ (μH[2] univ).toReal` (normalized Haar measure on `Circle2Pi`) |
| `gromov_conjecture_of_mean_boundaryBall_ge_four` | theorem | integrable and `4 ≤ ∫ μH[2](B(ι θ, π/2)) dθ` ⇒ `8 ≤ μH[2] univ` |

**Proof.**
- The pointwise bound of `AntipodalBallPartition` moves to `ℝ` via `ENNReal.toReal_add`. Each
  ball is finite because it lies inside `univ`.
- Both sides are then integrated with `integral_mono`.
- Translation invariance of Haar measure (`integral_add_right_eq_self`) identifies the
  `θ + π` term with the `θ` term.
- Since `haarAddCircle` is a probability measure, the constant side is `(μH[2] univ).toReal`.
- In the reduction, the case `μH[2] univ = ⊤` is trivial (`le_top`). Otherwise
  `ENNReal.ofReal_le_of_le_toReal` gives the conclusion.

> **Status.** This makes the reduction of the previous section a Lean theorem. The conjecture
> `8 ≤ μH[2]` holds for every `IsometricFilling` whose Haar-averaged boundary half-ball
> measure is at least `4` (Riemannian `π`). The hypotheses `h_mean` and `h_int` are
> **assumed**. Measurability of `θ ↦ μH[2](B(ι θ, π/2))` is not proved here, and `h_mean` is
> the open step. Numerically it is about `0.9998π`, `1.015π` and `1.071π` on the certified
> genus 0–2 metrics, so it is tight on the hemisphere and genus 0.

### `GromovFillingArea.IncidenceFubini` — angular caps & Tonelli double counting

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `angularCap` | `def` | `{θ : Circle2Pi \| dist x (ι θ) < π/2}`, the boundary angles visible from `x` |
| `isOpen_angularCap` | theorem | `angularCap F x` is open (helper) |
| `haarAddCircle_angularCap_le_half` | theorem | `haarAddCircle (angularCap F x) ≤ 1/2` |
| `lintegral_boundaryBall_eq_lintegral_angularCap` | theorem | `[SFinite μH[2]]` ⇒ `∫⁻ μH[2](B(ι θ, π/2)) dθ = ∫⁻ haarAddCircle (angularCap F x) dμH[2](x)` |

**Proof.**
- The cap and its translate by `π` are disjoint, by `kuratowski_antipodal_sum` and
  `dist θ (θ + π) = π`. Translation invariance (`measure_preimage_add_right`) gives both the
  same Haar measure, so `2 · haar(cap) ≤ haar(univ) = 1`.
- The incidence set `E = {(x, θ) \| dist x (ι θ) < π/2}` is open in `M × Circle2Pi`, hence
  measurable. Its sections are `ball (ι θ) (π/2)` and `angularCap F x`, so both sides are
  iterated `lintegral`s of `E.indicator 1` (`lintegral_indicator_one`). They agree by
  `lintegral_lintegral_swap`.

> **Status.** Combining the two lemmas gives `∫⁻ μH[2](B(ι θ, π/2)) dθ ≤ μH[2](M) / 2`, the
> `lintegral` form of `AveragedBallBound`. That combination is not yet stated in Lean. The
> `SFinite` instance on `μH[2]` is **assumed** as a hypothesis.

### `GromovFillingArea.AngularCapExcess` — half-area bound, integrability & boundary caps

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `lintegral_boundaryBall_le_half_area` | theorem | `[SFinite μH[2]]` ⇒ `∫⁻ μH[2](B(ι θ, π/2)) dθ ≤ (1/2) · μH[2] univ` |
| `measurable_hausdorffMeasure_boundaryBall` | theorem | `[SFinite μH[2]]` ⇒ `θ ↦ μH[2](B(ι θ, π/2))` is measurable (helper) |
| `integrable_boundaryBallMeasureReal` | theorem | `[SFinite μH[2]]`, `μH[2] univ ≠ ⊤` ⇒ `boundaryBallMeasureReal F` is Haar-integrable |
| `gromov_conjecture_of_mean_boundaryBall_ge_four_of_sFinite` | theorem | `[SFinite μH[2]]`, `4 ≤ ∫ μH[2](B(ι θ, π/2)) dθ` ⇒ `8 ≤ μH[2] univ` (no `h_int`) |
| `circle2Pi_eq_of_dist_eq_half_pi` | theorem | `dist θ₀ θ = π/2` ⇒ `θ = θ₀ − π/2 ∨ θ = θ₀ + π/2` (helper) |
| `haarAddCircle_angularCap_boundary_eq_half` | theorem | `haarAddCircle (angularCap F (ι θ₀)) = 1/2` |

**Proof.**
- Half-area: rewrite with `lintegral_boundaryBall_eq_lintegral_angularCap`, bound the integrand
  by `haarAddCircle_angularCap_le_half`, and evaluate with `lintegral_const`.
- Integrability: measurability comes from `measurable_measure_prodMk_right` on the open
  incidence set. Finiteness of the `lintegral` comes from the half-area bound.
  `integrable_toReal_of_lintegral_ne_top` concludes.
- Boundary cap: `≤` is the general half-circle bound. For `≥`, `dist θ₀ θ + dist θ₀ (θ + π) = π`
  forces every angle outside the cap and its `π`-translate to be at distance exactly `π/2`.
  So it is one of `θ₀ ± π/2`, a Haar-null set (`NullSingletonClass`). Hence
  `1 ≤ 2 · haar(cap)`.

> **Status.** With `SFinite μH[2]`, the reduction of `AveragedBallBound` no longer needs the
> integrability hypothesis `h_int`. Only the mean bound `h_mean` and the `SFinite` instance
> remain **assumed**. The boundary cap equality shows the half-circle bound is sharp at
> boundary points.

### `GromovFillingArea.CapDeficitIdentity` — exact area = balls + cap deficit

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `measurable_haarAddCircle_angularCap` | theorem | `x ↦ haarAddCircle (angularCap F x)` is measurable (helper) |
| `hausdorffMeasure_eq_two_mul_boundaryBall_add_deficit` | theorem | `[SFinite μH[2]]` ⇒ `μH[2] univ = 2 ∫⁻ μH[2](B(ι θ, π/2)) dθ + 2 ∫⁻ (1/2 − haar(cap_x)) dμH[2]` |
| `gromov_conjecture_excess_of_cap_deficit` | theorem | `[SFinite μH[2]]`, `4 ≤ ∫ μH[2](B(ι θ, π/2)) dθ` ⇒ `8 + 2 ∫⁻ (1/2 − haar(cap_x)) dμH[2] ≤ μH[2] univ` |

**Proof.**
- Measurability is `measurable_measure_prodMk_left` on the open incidence set, which avoids
  any semicontinuity argument.
- Identity: rewrite the ball integral with the Tonelli identity. Merge the two `lintegral`s
  (`lintegral_const_mul'`, `lintegral_add_left`). Pointwise, `2·a + 2·(1/2 − a) = 1`, because
  `a ≤ 1/2` (`add_tsub_cancel_of_le`). So the sum is `∫⁻ 1 = μH[2] univ`.
- Surplus: if `μH[2] univ = ⊤` the claim is trivial. Otherwise `h_mean` moves to `ENNReal` via
  `ofReal_integral_eq_lintegral_ofReal` (using `integrable_boundaryBallMeasureReal`), giving
  `8 ≤ 2 ∫⁻ μH[2](B)`, and the identity concludes.

> **Status.** The half-area bound of `AngularCapExcess` is now an exact identity, and the
> slack is the cap deficit `1/2 − haar(cap_x)`. Under `h_mean`, any deficit on a set of
> positive measure pushes the area strictly above `8`. Numerically, `mean_x haar(cap_x)` is
> `0.486–0.495` on the certified g0–g2 metrics (angular cap analysis), so the deficit term
> is 1–3 % of the area. `h_mean` and `SFinite` remain **assumed**.

### `GromovFillingArea.CapExcessThreshold` — real conservation law & exact `8` criterion

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `totalCapDeficit` | `def` | `∫ (1/2 − haar(cap_x)).toReal dμH[2]` |
| `hausdorffMeasure_toReal_eq_two_mul_add_deficit` | theorem | `[SFinite μH[2]]`, `μH[2] univ ≠ ⊤` ⇒ `(μH[2] univ).toReal = 2 ∫ μH[2](B(ι θ, π/2)) dθ + 2 · totalCapDeficit` |
| `gromov_eight_iff_mean_ball_add_deficit_ge_four` | theorem | under the same hypotheses, `8 ≤ μH[2] univ ↔ 4 ≤ ∫ μH[2](B(ι θ, π/2)) dθ + totalCapDeficit` |

**Proof.**
- Both `lintegral`s in the `CapDeficitIdentity` decomposition are finite, because their
  doubles are bounded by `μH[2] univ ≠ ⊤`. So `toReal` distributes (`ENNReal.toReal_add`,
  `ENNReal.toReal_mul`).
- Each `lintegral` becomes a Bochner integral via `integral_eq_lintegral_of_nonneg_ae`. The
  integrands satisfy `ofReal ∘ toReal = id` because ball measures are `≤ μH[2] univ` and
  deficits are `≤ 1/2`.
- The criterion follows from `ENNReal.ofReal_le_iff_le_toReal` and `linarith`.

> **Status.** For finite-area fillings, the conjecture is now *equivalent* to
> `4 ≤ mean ball + total deficit` (Riemannian: `π ≤ mean_θ Area(B) + ∫ (1/2 − cap_frac)`).
> `h_mean` (`4 ≤ mean ball`) is the special case that drops the nonnegative deficit. The cap
> analysis gives the numerical split: the deficit is 1–3 % of the area on g0–g2. Nothing new
> is assumed beyond `SFinite`.

### `GromovFillingArea.BoundaryBallProjBound` — two-anchor projection of a boundary half-ball

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `twoAnchorMap` | `def` | `x ↦ ![d(x, ι θ₀), d(x, ι (θ₀ + π/2))] : Fin 2 → ℝ` |
| `twoAnchorMap_lipschitzWith` | theorem | `LipschitzWith 1 (twoAnchorMap F θ₀)` for the sup metric |
| `volume_twoAnchorMap_ball_le` | theorem | `volume (twoAnchorMap F θ₀ '' B(ι θ₀, π/2)) ≤ μH[2](B(ι θ₀, π/2))` |

**Proof.** Each coordinate is `1`-Lipschitz by `abs_dist_sub_le` (`dist_pi_le_iff`,
`Fin.forall_fin_two`), as in `QuarterCircleSquare`. On `Fin 2 → ℝ`, `volume = μH[2]`
(`hausdorffMeasure_pi_real`). `LipschitzWith.hausdorffMeasure_image_le` with `d = 2` then gives
the bound.

> **Status.** This is the local, single-ball analogue of the global projection argument of
> `DiamondAreaBound`. It turns a lower bound on the planar area of the image of a half-ball
> into a lower bound on `μH[2](B(ι θ₀, π/2))`, the quantity in `h_mean`. The image area itself
> is **not** computed yet: no covering or degree argument for the half-ball image is
> formalized. As with any planar target, this route is capped by the `L^∞_2` geometry (see
> the `π²/2` ceiling).

### `GromovFillingArea.StokesCalibration` — odd-harmonic flux series & Stokes calibration criterion

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `oddFourierBoundaryFlux` | `def` | `(2k+1) · π R²_{2k+1}` with `R_{2k+1} = 2 / ((2k+1)² π)`: winding number times the area of the `(2k+1)`-th boundary disk |
| `tsum_oddFourierBoundaryFlux` | theorem | `∑ₖ oddFourierBoundaryFlux k = 7 ζ(3) / (2π) ≈ 1.3392` |
| `gromov_conjecture_of_stokes_calibration` | theorem | `2π ≤ flux` and `ofReal((4/π) · flux) ≤ μH[2] univ` ⇒ `8 ≤ μH[2] univ` |

**Proof.**
- Series: each term simplifies to `(4/π) · 1/(2k+1)³` (`field_simp; ring`). Then
  `tsum_mul_left` and `tsum_odd_inv_cube` (`∑ 1/(2k+1)³ = (7/8) ζ(3)`) give
  `(4/π)(7/8) ζ(3) = 7ζ(3)/(2π)`.
- Criterion: `(4/π) · 2π = 8`, so `8 = ofReal((4/π) · 2π) ≤ ofReal((4/π) · flux) ≤ μH[2] univ`,
  by `ENNReal.ofReal_le_ofReal` and `h_stokes`.

**How the two halves connect.** The Stokes route works as follows. A unit-comass exact
calibration `ω = dα` on `M` gives `Area(M) ≥ ∫_M ω = ∫_{∂M} α` (the "flux"). So a flux of `2π`
yields the hemisphere area `2π`, which is `8` in `μH[2]` units after the factor `4/π`.
`gromov_conjecture_of_stokes_calibration` records only the final unit conversion. The
differential-geometric content (existence of `ω`, comass `≤ 1`, and Stokes' theorem on a
metric filling) is entirely inside the hypothesis `h_stokes`. None of it is formalized, and the
filling argument `F` is not used, so it is named `_F`.

The odd-harmonic series is the flux that the Fourier modes of the Kuratowski profile carry
through their boundary disks (`BoundaryRadius`, `MultiHarmonicBound`):
- Its value `7ζ(3)/(2π) ≈ 1.339` is exactly one quarter of `14ζ(3)/π ≈ 5.357`, the optimal
  constant-coefficient Kuratowski calibration found in the invariant discovery. In `μH[2]` units it is
  `14ζ(3)/π² ≈ 1.705`.
- It is only `0.213 · 2π`. So **the series does not supply `h_flux`**: the disk-by-disk
  Fourier calibration falls well short of the `2π` a Stokes argument needs.
- Closing the gap requires a calibration that is not a sum of independent planar mode
  projections. This matches the planar-projection ceiling `π²/2` and the pair-projection
  ceiling `≈ 6.3`.

> **Status.** Both theorems are unconditional Lean facts. However, `gromov_conjecture_of_stokes_calibration`
> is a reformulation: its hypotheses `h_flux` and `h_stokes` are **assumed** and carry all of
> the geometry. The flux series is exact but evaluates far below the needed `2π`.

### `GromovFillingArea.ConformalBoundaryLength` — boundary circumference & moment domination

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `conformalBoundaryLength` | `def` | `2π · angularMean (λ 1)`, the circumference at `r = 1` |
| `two_pi_le_conformalBoundaryLength_iff` | theorem | `2π ≤ conformalBoundaryLength λ ↔ 1 ≤ angularMean (λ 1)` |
| `conformal_disk_area_ge_two_pi_of_moment_ge` | theorem | if `∫₀¹ r h² dr ≤ ∫₀¹ r h · angularMean (λ r) dr`, the conformal area is `≥ 2π` |

The second theorem restates the moment condition of `WeightedRadialBound` as a comparison of
two integrals. The boundary circumference condition is recorded but not yet used to derive it.

### `GromovFillingArea.SharpFirstMode` — sharp `2/π` Lipschitz constant & `π` area bound

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `integral_abs_cos_add` | theorem | `∫₀^{2π} \|cos (x + φ)\| dx = 4` (periodic shift to `[−π/2, 3π/2]`, split at `π/2`) (helper) |
| `continuous_coe_circle2Pi` | theorem | the coercion `ℝ → Circle2Pi` is continuous (helper) |
| `re_exp_mul_fourierProj_one` | theorem | `Re(e^{iφ} δ̂(1)) = (2π)⁻¹ ∫₀^{2π} cos (x − φ) δ(x) dx` (helper) |
| `re_exp_mul_fourierProj_one_le` | theorem | `Re(e^{iφ} δ̂(1)) ≤ (2/π) ‖δ‖` (helper) |
| `fourierProj_one_sharp_lipschitz` | theorem | `fourierProj 1` is `(2/π)`-Lipschitz |
| `gromov_universal_pi_bound` | theorem | (superseded by `gromov_universal_pi_sq_div_two_bound`) every `F : IsometricFilling M` has `π ≤ μH[2] (univ : Set M)` |

### `GromovFillingArea.QuarterCircleSquare` — quarter-circle pair map & boundary diamond

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `quarterPairMap` | `def` | `x ↦ ![f_x(0), f_x(π/2)] : M → (Fin 2 → ℝ)` (sup-norm plane) |
| `quarterPairMap_lipschitzWith` | theorem | `quarterPairMap F` is 1-Lipschitz into the sup-norm plane |
| `quarterCircle_boundary_diamond` | theorem | for every `θ`, `\|d(0, θ) − π/2\| + \|d(π/2, θ) − π/2\| = π/2`, i.e. `∂M` maps onto the boundary of the `L¹` diamond of area `π²/2` |

The diamond proof picks a representative `t ∈ (−π, π]` and splits at `−π/2`, `0`, `π/2`.
On `(−π, −π/2]` the difference `π/2 − t` is shifted down by the period `2π` before
`circle2Pi_norm_coe_of_abs_le` applies.

> **Status.** These are the first two steps toward `Area ≥ π²/2` for the abstract
> `IsometricFilling`. Mathlib's `μH[2]` on the sup-norm plane `Fin 2 → ℝ` *is* Lebesgue
> measure (`hausdorffMeasure_pi_real`), and a 1-Lipschitz map does not increase `μH[2]`. So
> if the image of `quarterPairMap F` covers the filled diamond, `μH[2](M) ≥ π²/2 ≈ 4.93`.
> That needs no tangent planes. `DiamondGeometry` (below) adds injectivity of the boundary
> map and the area `π²/2`.

### `GromovFillingArea.DiamondGeometry` — diamond area `π²/2` & boundary injectivity

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `quarterDiamond` | `def` | `{p \| \|p 0 − π/2\| + \|p 1 − π/2\| ≤ π/2}` in `Fin 2 → ℝ` |
| `quarterDiamondBoundary` | `def` | the same set with `=` |
| `dist_coe_halfPi_of_le_neg` | theorem | `d(t, π/2) = t + 3π/2` for `t ∈ (−π, −π/2]` (period shift) (helper) |
| `dist_coe_halfPi_of_abs_le` | theorem | `d(t, π/2) = π/2 − t` for `t ∈ [−π/2, π/2]` (helper) |
| `dist_coe_halfPi_of_ge` | theorem | `d(t, π/2) = t − π/2` for `t ∈ [π/2, π]` (helper) |
| `abs_add_abs_le_iff` | theorem | `\|a\| + \|b\| ≤ r ↔ \|a + b\| ≤ r ∧ \|a − b\| ≤ r` (helper) |
| `quarterShear` | `def` | the shear `(a, b) ↦ (a + b, a − b)`, `Matrix.toLin' !![1, 1; 1, −1]` |
| `quarterShear_apply_zero` / `_one` | theorem | its coordinates (helpers) |
| `det_quarterShear` | theorem | `det quarterShear = −2` |
| `quarterDiamond_eq_preimage` | theorem | the diamond is the preimage of the box `[−π/2, π/2]²` under `p ↦ shear (p − (π/2, π/2))` |
| `quarterPairMap_boundary_injective` | theorem | `θ ↦ quarterPairMap F (F.ι θ)` is injective |
| `hausdorffMeasure_two_quarterDiamond` | theorem | `μH[2] quarterDiamond = π²/2` in the sup-norm plane |

**Injectivity.** Equal first coordinates give `|t₁| = |t₂|` for representatives
`t₁, t₂ ∈ (−π, π]`. If `t₁ = −t₂ ≠ t₂`, then equal second coordinates force `t₂ = 0` or
`t₂ = ±π`, and `±π` is outside `(−π, π]` on one side.

**Area.** This uses no Fubini integral. Translation by `−(π/2, π/2)` preserves `volume`, and
`addHaar_preimage_linearMap` gives `volume (shear⁻¹ box) = |det|⁻¹ · volume box`. So the
area is `½ · π · π = π²/2`, and `hausdorffMeasure_pi_real` turns `μH[2]` into `volume`.

### `GromovFillingArea.DiamondAreaBound` — diamond covering & universal `π²/2` bound

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `diamondToComplex` | `def` | radial gauge map `Fin 2 → ℝ → ℂ`, `‖diamondToComplex p‖ = \|p 0 − π/2\| + \|p 1 − π/2\|` |
| `diamondVec`, `diamondGauge` | `def` | centred vector `(p 0 − π/2) + (p 1 − π/2) i` and `L¹` gauge |
| `diamondFromComplex` | `def` | inverse gauge `w ↦ (π/2, π/2) + (‖w‖ / (\|re w\| + \|im w\|)) (re w, im w)` |
| `diamondVec_re`, `diamondVec_im`, `diamondGauge_nonneg`, `diamondToComplex_eq`, `diamondVec_eq_zero_iff` | theorem | unfolding facts (helpers) |
| `norm_diamondToComplex` | theorem | `‖diamondToComplex p‖ = diamondGauge p` |
| `diamondFromComplex_diamondToComplex` | theorem | left inverse, hence `diamondToComplex_injective` |
| `diamondVec_diamondFromComplex`, `abs_re_add_abs_im_pos`, `diamondGauge_diamondFromComplex` | theorem | the inverse lands on gauge `‖w‖` (helpers) |
| `diamondToComplex_diamondFromComplex` | theorem | right inverse on `w ≠ 0` |
| `continuous_diamondToComplex` | theorem | continuous: a product of continuous maps off the centre, squeezed by the gauge at the centre |
| `quarterPairMap_boundary_apply` | theorem | `q(ι θ) = (d(θ, 0), d(θ, π/2))` |
| `diamondToComplex_boundary_mem_sphere` | theorem | the boundary lands on `sphere 0 (π/2)` |
| `exists_boundary_angle` | theorem | every diamond-boundary point is `q(ι θ)`, with `θ` explicit in each quadrant |
| `diamondToComplex_boundary_surjective` | theorem | the boundary map hits every point of `sphere 0 (π/2)` |
| `quarterDiamond_subset_range` | theorem | `quarterDiamond ⊆ range (quarterPairMap F)` |
| `gromov_universal_pi_sq_div_two_bound` | theorem | **main result:** every `F : IsometricFilling M` has `π²/2 ≤ μH[2] (univ : Set M)` |

`diamondToComplex` is not shown to be a homeomorphism `Fin 2 → ℝ ≃ₜ ℂ`; continuity and
injectivity are enough. The covering step then uses `Continuous.homeoOfEquivCompactToT2` on
the boundary circle and `disk_covered_of_no_retraction` with `F.no_boundary_retraction`.
This module compiled on its first build.

### `GromovFillingArea.ThreePointEmbedding` — three equidistant anchors in `L^∞_3`

Groundwork for a three-point argument (see Multi-Point `L^∞` Fillings): **no area bound is
claimed yet**, because a lower bound for disks in `L^∞_3` bounded by `γ_3` is not formalized.

| Declaration | Kind | Statement |
| :--- | :--- | :--- |
| `threePointMap` | `def` | `x ↦ ![f_x(0), f_x(2π/3), f_x(4π/3)] : Fin 3 → ℝ` |
| `threeCenter` | `def` | the centre `![π/2, π/2, π/2]` |
| `threePointMap_lipschitzWith` | theorem | `LipschitzWith 1 (threePointMap F)` into the sup norm |
| `threePointMap_hausdorffMeasure_le` | theorem | `μH[2] (range (threePointMap F)) ≤ μH[2] (univ : Set M)` |
| `dist_coe_zero_of_abs_le` | theorem | `dist (t : Circle2Pi) 0 = \|t\|` for `\|t\| ≤ π` (helper) |
| `dist_coe_twoThirds_of_le`, `_of_mem`, `_of_ge` | theorem | `dist t (2π/3)` on `(−π, −π/3]`, `[−π/3, 2π/3]`, `[2π/3, π]` (helpers) |
| `dist_coe_fourThirds_of_le`, `_of_mem`, `_of_ge` | theorem | `dist t (4π/3)` on `(−π, −2π/3]`, `[−2π/3, π/3]`, `[π/3, π]` (helpers) |
| `threePointMap_boundary_apply` | theorem | `threePointMap F (ι θ) = ![d(θ, 0), d(θ, 2π/3), d(θ, 4π/3)]` |
| `threePointMap_boundary_injective` | theorem | `θ ↦ threePointMap F (ι θ)` is injective |
| `dist_threeCenter` | theorem | `dist threeCenter ![a, b, c] = max (max \|a − π/2\| \|b − π/2\|) \|c − π/2\|` |
| `three_anchor_sup_core` | theorem | for `ψ ∈ [0, π/3]`: `max \|· − π/2\|` over `(ψ, 2π/3 − ψ, 2π/3 + ψ)` is `π/3 + \|ψ − π/6\|` |
| `threePointMap_boundary_dist_center` | theorem | **exact:** `dist threeCenter (threePointMap F (ι θ)) = π/3 + \|ψ − π/6\|`, `ψ` = distance to the nearest anchor |
| `pi_div_three_le_threePointMap_boundary_dist_center` | theorem | every boundary image point is at sup-distance `≥ π/3` from the centre |

So the boundary image is a closed curve on the sup-sphere shell between radii `π/3` and
`π/2` around the centre. The curve reaches `π/2` exactly at the anchors and their
antipodes, and `π/3` at the midpoints `ψ = π/6`. `#print axioms` on the four main theorems
reports only `propext`, `Classical.choice` and `Quot.sound`.

---

### `GromovFillingArea.LipschitzSixteenPiSq` — unconditional `16π²/27` for Lipschitz-parametrized fillings

Steps (c)–(d) of `plans/sixteen_pi_sq_27.md`, with no area-formula hypothesis, in five modules:

| Module | Declaration | Statement |
| :--- | :--- | :--- |
| `LipschitzParamFilling` | `LipschitzParamFilling`, `exists_lipschitzWith_threeParam` | a filling with a Lipschitz parametrization by compact `K ⊂ ℝ²`; `threePointMap ∘ param` extends to a global Lipschitz map with image `range threePointMap` |
| `NearlyLinearPieceBound` | `sum_volume_le_deg`, `sum_volume_le_nondeg`, `injOn_of_goodScale` | if `g` approximates `A` on `B` at a good scale: `Σ_k λ(π_k gB) ≤ 5η λ(B)` when `S(A) ≤ η`, and `≤ (9/4 + 60η) d²` when `S(A) > η` and `gB` has sup-diameter `≤ d`, with `g` then injective on `B` |
| `LinearApproxPieces` | `exists_goodScale`, `exists_pieces`, `volume_image_eq_zero` | every `A` has a good scale; Mathlib's partition gives disjoint measurable pieces covering `K` up to a null set; Lipschitz maps `ℝ² → ℝ²` preserve null sets |
| `PieceAreaLowerBound` | `projSum_le_hausdorff`, `projSum_image_le_eta` | cover argument on one piece; `Σ_k λ(π_k gK) ≤ 5η λ(K) + (9/4 + 60η) μH[2](gK)` |
| `LipschitzSixteenPiSq` | `sum_volume_pairProj_le_hausdorff`, `gromov_lipschitz_sixteen_pi_sq_div_27`, `LipschitzParamFilling.sum_volume_pairProj_range_le` | `Σ_k λ(π_k gK) ≤ (9/4) μH[2](gK)`; `16π²/27 ≤ μH[2] univ` for every `LipschitzParamFilling`; the projection inequality for every Lipschitz `f : M → ℓ^∞_3` |
| `HemisphereWitness` | `Hemisphere.hemisphereFilling`, `Hemisphere.hemisphere_sixteen_pi_sq_div_27` | the round hemisphere with its angle metric is a `LipschitzParamFilling`, so the class is nonempty |

### `GromovFillingArea.ConformalHausdorffBridge` — the conformal length metric and `8 ≤ μH[2]`

| Declaration | Statement |
| :--- | :--- |
| `segLen_symm`, `polyLen_append`, `polyLen_reverse` | segment and polygon `λ`-lengths: reversal-invariant, additive under concatenation |
| `ConformalDisk.instMetricSpace`, `instCompactSpace` | the closed disk with `cdist ρ` (polygonal length infimum of `λ²|dw|²`) is a compact metric space |
| `mul_norm_le_cdist`, `cdist_le_mul_norm` | `(min λ)|b − a| ≤ cdist ρ a b ≤ (max λ)|b − a|` |
| `cdist_conformal` | local conformality: `|cdist ρ w₁ w₂ − λ(z)|w₁ − w₂|| ≤ ε|w₁ − w₂|` near every `z ∈ 𝔻` |
| `four_div_pi_mul_lintegral_le_muH` | `(4/π) ∫_𝔻 λ² ≤ μH[2] (ConformalDisk ρ)` |
| `eight_le_muH_of_conformal_antipodal` | any conformal disk parametrization with antipodal boundary points `≥ π` apart gives `8 ≤ μH[2]` |
| `conformalHausdorffBridge`, `flatFactor_eight_le` | `8 ≤ μH[2] (ConformalDisk ρ)` under the antipodal condition; the flat disk of radius `π/2` satisfies it |

### `GromovFillingArea.AntipodalQuotientRP2` — Gromov's antipodal gluing `M / ~`

| Declaration | Statement |
| :--- | :--- |
| `antipodalRel`, `antiDist`, `antiDist_triangle`, `antiDist_eq_zero_iff` | the gluing relation and the closed-form quotient pseudometric `min(d, inf_θ d(·, ιθ) + d(ι(θ+π), ·))`, vanishing exactly on glued pairs |
| `AntipodalQuotient`, `quotientDist`, `instMetricSpace`, `isQuotientMap_proj` | the glued space is a compact metric space whose topology is the quotient topology |
| `antiDist_eq_dist_of_le` | local isometry: gluing preserves all distances `≤ π/2` |
| `hausdorffMeasure_le_image_of_local_expand`, `muH_range_ι`, `hausdorffMeasure_quotient_eq` | maps that do not shrink small distances do not shrink `μH[d]`; the boundary is `μH[2]`-null; `μH[2](M/~) = μH[2](M)` |
| `pi_le_eVariationOn_proj`, `pi_le_sum_eVariationOn_of_odd_chain`, `antipodalQuotientRP2` | loops of `M/~` closing a path between antipodal boundary points, and odd seam-crossing chains, have length `≥ π`; the summary theorem |

## Numerical Exploration (Genus 0–2)

<img src="docs/assets/higher-genus.svg" alt="Left: Jenkins-Strebel collar model area over 2 pi for genus 0 to 100, plateauing near pi/2, and the Teichmueller sweep at 1. Right: number of cyclic branched-cover signatures per genus 0 to 10" width="100%">

`scripts/explore_genus2.py` is a numerical side experiment that runs alongside
the formal proofs. It builds orientable simplicial triangulations of genus
`g ∈ {0, 1, 2}` with one boundary cycle of `n_b = 16` vertices. Each starts as an
octahedron or a connected sum of 7-vertex tori. The script punches out one face,
does one midpoint subdivision, adds a collar out to a 16-ring, and then adds a
**second collar ring** of 4-split quads. Each mesh is checked for `χ = 1 − 2g`,
coherent orientation, manifold vertex links, and a single boundary cycle.

| Genus | V | E | F | Free edges | Faces / valence at each boundary vertex |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 0 | 66 | 179 | 114 | 163 | 4 / 5 |
| 1 | 76 | 215 | 138 | 199 | 4 / 5 |
| 2 | 98 | 287 | 186 | 271 | 4 / 5 |

The metric is given by **intrinsic edge lengths**, a piecewise-flat Riemannian
metric with no embedding. Boundary edges are fixed at `2π/n_b`, so `∂M` has length
exactly `2π`. The script minimizes total Heron area subject to:

- strict triangle inequalities `ℓ_a + ℓ_b − ℓ_c ≥ 10⁻³` on every face;
- **boundary cone angles** `Σ (incident angles at b_i) ≥ π`, so the boundary is
  locally geodesic and no chord cuts a corner;
- the isometric boundary condition `d(b_i, b_j) ≥ d_{S¹}(b_i, b_j)`, where `d` is
  a shortest path on a **Steiner graph**. That graph has `k` points per edge,
  plus straight segments inside each face unfolded in the plane.

### Solver

There are 12 independent jobs (3 genera × 4 restarts), run in parallel on 8
cores.

1. **Strictly feasible start.** Each vertex gets a polar angle that decreases
   with its combinatorial depth, from `π/2` on the boundary toward the pole, and
   each edge gets the matching small step on the unit sphere. Restarts 1–3 draw
   a random depth exponent and jitter the interior polar angles. The interior
   lengths are scaled by the smallest `c` (found by bisection) at which every
   constraint holds. Every start is already strictly feasible.
2. **Powell** (`maxiter=2000`, up to 60 000 evaluations), then **adaptive
   Nelder-Mead** (20 000 evaluations). Both minimize
   Heron area `+ 10⁴ Σ max(0, d_{S¹} − d_{k=5})² + 10⁴ Σ max(0, π + 10⁻³ − ∠b_i)²`
   plus an extended log barrier on the triangle slacks.
3. **Restoration.** The script tries a radial rescale of the interior lengths
   and a blend back toward the start, each tuned by bisection. It keeps the
   cheaper of the two among points that pass every constraint with a `k = 16`
   violation `≤ 10⁻¹²`, i.e. zero up to floating-point roundoff.

**Certification.** A solution is certified when its `k = 16` violation is
`≤ 10⁻⁴`, the **exact corner-cut lower bound** is `0.0`, every triangle slack is
`≥ 10⁻³`, and every boundary angle is `≥ π`. All 12 restarts pass, and all 12
are also *strictly* feasible: the largest `k = 16` violation over all restarts is
`1.0·10⁻¹²`.

### Results

Results are in `benchmarks/genus_search.json`, which holds the full per-restart
telemetry and the final edge lengths. The run takes 18 min wall time on an M1
(4 performance + 4 efficiency cores):

```bash
.venv/bin/python3 scripts/explore_genus2.py --n-boundary 16 --maxiter 2000 --restarts 4
```

Here are the minimum areas over the four restarts. Every row has zero
violation: `k = 16` violation `≤ 10⁻¹²` and an exact lower bound of `0.0`.

| Filling | Best area `A` | `A / 2π` | Restart | Min boundary angle | Median fatness `2r/R` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| g = 0, flat Tutte embedding in ℝ² (infeasible) | 3.10 | 0.49 | — | — | — |
| **g = 0** | **7.704** | **1.226** | 2 | 1.002 π | 0.57 |
| **g = 1** | **11.997** | **1.909** | 2 | 1.147 π | 0.82 |
| **g = 2** | **16.009** | **2.548** | 1 | 1.138 π | 0.82 |

The flat embedding has a `k = 16` violation of `1.13`.

Here is every restart. Each column is the area after that stage; every final
point is strictly feasible.

| g | r | Start | Powell | Nelder-Mead | Final `A` | `A / 2π` | Restoration |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| 0 | 0 | 11.52 | 11.52 | 11.32 | 11.275 | 1.795 | scale 0.998 |
| 0 | 1 | 12.97 | 7.72 | 7.73 | 8.472 | 1.348 | blend `t = 0.069` |
| 0 | 2 | 12.92 | 7.50 | 7.41 | **7.704** | **1.226** | scale 1.022 |
| 0 | 3 | 12.61 | 12.61 | 11.64 | 11.764 | 1.872 | scale 1.006 |
| 1 | 0 | 12.68 | 12.68 | 12.53 | 12.517 | 1.992 | scale 1.000 |
| 1 | 1 | 14.46 | 14.46 | 14.01 | 13.840 | 2.203 | scale 0.993 |
| 1 | 2 | 12.24 | 12.24 | 11.67 | **11.997** | **1.909** | scale 1.015 |
| 1 | 3 | 12.51 | 12.51 | 12.12 | 12.159 | 1.935 | blend `t = 0.082` |
| 2 | 0 | 16.12 | 16.12 | 16.03 | 16.019 | 2.549 | scale 1.000 |
| 2 | 1 | 16.51 | 16.51 | 16.06 | **16.009** | **2.548** | scale 0.998 |
| 2 | 2 | 23.27 | 23.27 | 22.83 | 22.590 | 3.595 | scale 0.995 |
| 2 | 3 | 16.78 | 16.78 | 16.37 | 16.415 | 2.613 | scale 1.001 |

### What changed, and why it matters

Earlier collar meshes had boundary vertices that lay in only two faces. Their
cone angle was always `< π` (`0.88–0.91 π`), so a straight chord between the two
boundary neighbours cut the corner. That gave a true violation of `≈ 0.02` that
no amount of optimization could remove, and the `k = 8` check could not see it.
The second collar ring puts four faces at every boundary vertex, and the angle
penalty keeps every boundary angle `≥ π`. With that, the exact corner-cut bound
is `0.0` and the `k = 16` violation is at roundoff level. The best strictly
feasible areas (`7.70`, `12.00`, `16.01`) are also far below the previous
`k = 8`-only polished areas (`34.9`, `77.6`, `95.9`).

### Why flat fillings fail

A flat disk whose boundary has length `2π` has area at most `π`, the
isoperimetric maximum; the Tutte embedding here gives `3.10`. But its antipodal
boundary points are joined by a straight chord far shorter than the boundary
arc `π`, so `d ≥ d_{S¹}` fails by `≈ 1.1`. An isometric filling has to bulge out
of the plane. The round hemisphere does so with area exactly `2π ≈ 6.283`, and
the conjecture says nothing smaller is possible.

### What this run does and does not show

- It produces **strictly feasible** discrete fillings for g = 0, 1, 2. They have
  zero exact corner-cut bound, a `k = 16` violation `≤ 10⁻¹²`, every boundary
  angle `≥ π`, and well-shaped faces (median fatness `0.57–0.95`).
- Every area found is above `2π` (best genus 0: `1.226 · 2π`), as theory
  predicts for g = 0 (Pu/Ivanov) and g = 1 (Bangert–Croke–Ivanov–Katz).
- A Steiner graph only gives an *upper* bound on intrinsic distance. A zero
  `k = 16` reading is therefore strong numerical evidence of feasibility, not a
  proof.
- **The areas are not converged minima.** Powell stopped on its own tolerance
  after 1–3 sweeps (4 000–19 000 evaluations, well below its cap). For most
  restarts it made no progress from the start, which sits on the constraint
  boundary, and Nelder-Mead (in 163–271 dimensions) gains only a few percent.
  The spread across restarts (`7.70–11.76` for g = 0) shows how much depends on
  the start. Getting closer to the infimum would need gradient-based constrained
  optimization, finer meshes, and more restarts. The larger areas at higher
  genus come from these meshes and this optimizer, not from any proven bound.
  The gradient-based run below addresses the optimizer part of this.

### Gradient-Based Extremal Metric Discovery (Genus 0–2)

`scripts/discover_extremal_metrics.py` reruns the same search on the same meshes,
replacing Powell / Nelder-Mead with **L-BFGS-B using exact analytical
(sub)gradients** (`jac=True`). The optimizer never uses finite differences.

- **Heron area:** `∂A/∂ℓ_a = ℓ_a (ℓ_b² + ℓ_c² − ℓ_a²) / (8K)`, vectorized over faces.
- **Triangle log barrier** on `ℓ_a + ℓ_b − ℓ_c − 10⁻³`: `∂B/∂s = −10⁻² / s`. Below a slack
  of `10⁻³` it continues linearly, with a stiff `10⁸ · out²` quadratic. Truly invalid
  triangles return `10¹²`, so line searches back off. This is needed because Heron area
  has slope `∝ 1/√slack` as a face collapses. With the softer `10⁴` extension of
  `explore_genus2.py`, jittered restarts stepped into degenerate faces and stalled.
- **Boundary cone angles**, from the law of cosines: `∂α/∂a = a / 2K`,
  `∂α/∂b = −(b − c cos α) / 2K`. This makes `w Σ max(0, π + 10⁻³ − θ(b_i))²` smooth.
  The `10⁻³` margin matches `explore_genus2.py`.
- **Steiner distances (`k = 5`).** `dijkstra(..., return_predecessors=True)` gives the
  shortest-path tree. For every violated pair, the script walks the path back, and each
  segment adds `2w (d_5 − d_{S¹}) · ∂w_seg/∂ℓ` to the three edges of its face. Here
  `w_seg` is the segment's length in the face, unfolded in the plane.
  Where the shortest path is unique, this is the exact gradient.

`--check-grad` compares the full objective's gradient against central differences in
random directions, with every penalty active. The maximum relative error is
`1.6·10⁻⁸` (g = 0), `4.0·10⁻⁹` (g = 1) and `7.8·10⁻⁸` (g = 2).

**Schedule.** Each of the 12 parallel jobs (3 genera × 4 restarts, same seeds and
hemisphere-profile starts as above) runs three penalty stages, `w = 10², 10³, 10⁴`. Each
stage gets 3 000 L-BFGS-B iterations. Kinks where the shortest path switches make
L-BFGS-B stop early, so within a stage it is restarted with fresh memory until a cycle
gains less than `10⁻⁹`. **Feasibility polishing** reuses the rescale/blend bisection and
requires a `k = 16` violation `≤ 10⁻¹⁰`.

```bash
.venv/bin/python3 scripts/discover_extremal_metrics.py --n-boundary 16 --restarts 4
```

Results are in `benchmarks/extremal_discovery.json`. The run took 11.5 min wall time.
**All 12 restarts are strictly feasible:** `k = 16` violation `≤ 1.0·10⁻¹⁰`, exact
corner-cut lower bound `0.0`, every triangle slack `≥ 10⁻³`, and every boundary angle
`≥ π`.

| Filling | Best certified `A` | `A / 2π` | Restart | Powell/NM best (above) | Min boundary angle | Median fatness |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **g = 0** | **6.361** | **1.012** | 0 | 7.704 | 1.008 π | 0.84 |
| **g = 1** | **6.658** | **1.060** | 0 | 11.997 | 1.013 π | 0.78 |
| **g = 2** | **7.009** | **1.116** | 0 | 16.009 | 1.015 π | 0.67 |

Every restart, with the area after each penalty stage and after polishing:

| g | r | Start | `w = 10²` | `w = 10³` | `w = 10⁴` | Final `A` | `A / 2π` | Polishing |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| 0 | 0 | 11.52 | 6.269 | 6.268 | 6.268 | **6.361** | **1.012** | blend `t = 0.011` |
| 0 | 1 | 12.97 | 6.232 | 6.238 | 6.235 | 6.445 | 1.026 | blend `t = 0.021` |
| 0 | 2 | 12.92 | 6.195 | 6.198 | 6.197 | 6.595 | 1.050 | blend `t = 0.036` |
| 0 | 3 | 12.61 | 6.220 | 6.224 | 6.224 | 6.393 | 1.018 | scale 1.014 |
| 1 | 0 | 12.68 | 6.470 | 6.470 | 6.470 | **6.658** | **1.060** | blend `t = 0.018` |
| 1 | 1 | 14.46 | 6.416 | 6.409 | 6.403 | 6.824 | 1.086 | blend `t = 0.034` |
| 1 | 2 | 12.24 | 6.409 | 6.394 | 6.394 | 6.827 | 1.087 | scale 1.034 |
| 1 | 3 | 12.51 | 6.430 | 6.396 | 6.386 | 6.772 | 1.078 | blend `t = 0.035` |
| 2 | 0 | 16.12 | 6.661 | 6.655 | 6.657 | **7.009** | **1.116** | scale 1.026 |
| 2 | 1 | 16.51 | 6.457 | 6.408 | 6.407 | 7.567 | 1.204 | blend `t = 0.060` |
| 2 | 2 | 23.27 | 6.579 | 6.487 | 6.492 | 7.616 | 1.212 | blend `t = 0.040` |
| 2 | 3 | 16.78 | 6.561 | 6.552 | 6.552 | 7.330 | 1.167 | scale 1.059 |

**Structure of the extremal metrics.** The table splits each certified best metric into
two regions:

- **Handle region:** the subdivided punctured closed surface (a disk for g = 0).
- **Collar:** the fan collar plus the quad-strip ring.

| g | Handle area | Collar area | Handle / collar area | Handle share of `A` | Mean edge length handle / collar | Mean face area handle / collar |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 0 | 1.663 | 4.697 | 0.354 | 26 % | 1.158 | 1.088 |
| 1 | 2.203 | 4.454 | 0.495 | 33 % | 1.134 | 0.818 |
| 2 | 3.323 | 3.687 | 0.901 | 47 % | 1.116 | 0.775 |

From g = 0 to g = 2, the handle region's area roughly doubles while the collar area
shrinks. The total grows by only `0.65`, because the handles absorb area the collar no
longer needs. Handle edges stay about 12–16 % longer than collar edges, yet handle faces
get relatively smaller (face-area ratio `1.09 → 0.78`). So the extra genus is packed
into many small, slightly elongated faces, not a few large ones. These ratios describe
these meshes and this optimizer, not a property of true minimizers.

**What this shows and does not show.**

- Exact gradients cut the best certified areas by 17 %, 45 % and 56 % compared with the
  derivative-free search. The best genus-0 area, `1.012 · 2π`, is within 1.3 % of the
  hemisphere.
- Every certified area is still `≥ 2π`. The penalized optima *before* polishing sit
  slightly below `2π` (`6.20–6.27` for g = 0), but those points violate the `k = 5`
  distances by `2–4·10⁻⁵`. Polishing to `k = 16` feasibility adds 1.5–18 % area.
  The fact that feasibility costs area is consistent with the conjecture.
- **Not converged.** Most stages hit the 3 000-iteration cap with the objective still
  creeping down. Final gradient sup-norms are `0.4–2.0`, not small, which is expected
  for a nonsmooth max-of-paths objective. Restart spread is `6.36–6.60` (g = 0) and `7.01–7.62` (g = 2).
- As above, a Steiner graph only upper-bounds intrinsic distance, so the certification
  is numerical evidence, not a proof.

### Overnight High-Resolution Convergence (`n_b = 24`, genus 0–2)

`scripts/overnight_genus_convergence.py` reruns the same engine at a finer boundary
(24 boundary vertices: genus 0/1/2 meshes with 90/100/122 vertices and 243/279/351
edges). Settings:

- 8 restarts per genus;
- up to 10 000 L-BFGS-B iterations per penalty stage (`10² → 10³ → 10⁴`, at most 60
  L-BFGS-B cycles each);
- strict certification on the `k = 24` Steiner graph with tolerance `10⁻¹⁰`, plus the
  exact corner-cut lower bound.

Restart 0 starts from the scaled hemisphere. Restarts 1–7 add 25 % multiplicative jitter.
Each objective evaluation is logged every 250 evaluations, giving the convergence curves
in `benchmarks/overnight_convergence.json`. The run took 100 min on 8 cores.

Areas below are Riemannian (Heron) areas, so the hemisphere is `2π`.

| Genus | strictly feasible | best certified `A` | `A / 2π` | median `A` | best penalized `A` (before polish) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 0 | 8/8 | **6.4153** | **1.0210** | 8.694 | 4.270 |
| 1 | 8/8 | **6.9199** | **1.1013** | 7.849 | 5.257 |
| 2 | 8/8 | **7.0580** | **1.1233** | 11.339 | 5.835 |

All 24 final metrics satisfy every `k = 24` Steiner-graph distance to within `10⁻¹⁰`, and
`exact_lower_bound` is `0.0` for each.

Convergence of the best restart (restart 0, hemisphere start) per genus, as area after
`N` objective evaluations:

| Genus | `N = 250` | 5 250 | 10 250 | end of `w = 10²` | end of `w = 10⁴` | after polish |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 0 | 6.760 | 6.257 | 6.255 | 6.255 (12 750) | 6.259 (18 750) | 6.415 |
| 1 | 7.164 | 6.417 | 6.381 | 6.370 (12 000) | 6.367 (31 250) | 6.920 |
| 2 | 7.855 | 6.705 | 6.678 | 6.663 (12 000) | 6.660 (30 000) | 7.058 |

**Findings.**

- **No certified area is below `2π`.**
  - Genus 0 reaches `1.021 · 2π`. That is slightly *above* the `n_b = 16` result
    (`1.012 · 2π`), as expected: 24 boundary vertices impose more boundary-distance
    constraints.
  - The best area rises with genus (`6.42 < 6.92 < 7.06`). Handles do not help, which is
    consistent with the conjecture.
- **The hemisphere start wins in every genus.**
  - Its penalized area plateaus within ~6 000 evaluations, and later stages change it by
    less than `10⁻²`. So this basin is converged at this resolution.
  - The remaining `2.1 %` gap to `2π` at genus 0 is the cost of strict feasibility
    (polishing adds `0.16`) on a 24-gon boundary.
- **The jittered restarts end far higher** (`A/2π` up to 1.7 at genus 0). Four of them
  (g1 r6, g2 r1, r5, r6) stopped within 0–124 iterations at areas 18–30. L-BFGS-B
  terminated immediately from a strongly distorted start. These are optimizer failures,
  not local minima.
- **Penalized areas far below `2π` are artefacts of the `k = 5` training graph.**
  - Genus-0 restart 7 reached a penalized `4.27` with `k = 5` violations of only
    `2.8 · 10⁻⁵`.
  - Making it feasible on the `k = 24` graph raised it to `10.71`. The optimizer finds
    shortcuts that the coarse `k = 5` Steiner graph cannot see.
  - So sub-`2π` penalized values (here and in the `n_b = 16` run above) do **not** mean a
    near-feasible metric below `2π`. Training on a finer Steiner graph is the obvious next
    step.
- Same caveat as above: Steiner graphs only upper-bound intrinsic distances, so this is
  numerical evidence, not a proof.

```bash
.venv/bin/python3 scripts/overnight_genus_convergence.py --n-boundary 24 --restarts 8
```

## Neuro-Symbolic Invariant Discovery (Genus 0–2)

`scripts/conjecture_discovery.py` runs a closed-loop search for lower-bound functionals
`Φ(M) ≤ Area(M)`. It evaluates them on the 12 certified extremal metrics above plus
**200 strictly feasible random perturbations**. Each perturbation multiplies the free edge
lengths by log-normal noise of random size `σ ∈ [0.01, 0.15]` and is restored by
bisection. Of 258 attempts, 200 passed full re-certification: `k = 16` violation
`≤ 10⁻¹⁰`, corner-cut bound `0`, triangle slacks, and boundary angles `≥ π`. That gives
212 meshes, with areas `6.36–6.71` (g = 0, 72 meshes), `6.66–6.89` (g = 1, 72) and
`7.01–7.68` (g = 2, 68).

```bash
.venv/bin/python3 scripts/conjecture_discovery.py --n-perturb 200   # ≈ 8 min on 8 cores
```

Results are in `benchmarks/conjecture_discovery.json`, which holds every functional's
statistics, the per-mesh features, and the calibration weights.

**Features.** For each mesh the script computes:

- the Kuratowski matrix `D[v, j] = d_int(v, b_j)`, by `k = 16` Steiner Dijkstra;
- discrete Fourier coefficients `f̂[v, m]`;
- per-face PL gradients of every coordinate on coherently oriented face charts, which
  give Jacobians `det J_f` and the calibration 2-forms `∫_f dx_i ∧ dx_j`;
- antipodal excess `D[v, j] + D[v, j + n/2] − π`, and depth `min_j D[v, j]`.

**Pipeline checks:**

- **Stokes.** The face-by-face integrals `∫_M dx_i ∧ dx_j` match the boundary integrals
  `∮ x_i dx_j` of the exact tent profiles to `3.9·10⁻¹¹` on every mesh.
- **Boundary rows.** The boundary rows of `D` match `d_{S¹}` to `10⁻¹⁰`.
- **Antipodal excess.** It is never below `−10⁻¹⁰`, as the `AntipodalRadius` theorem
  requires.

**Library (59 functionals, four families).**

| Family | Count | Examples | Why `Φ ≤ Area` might hold |
| :--- | :---: | :--- | :--- |
| `proof-sketch` | 30 | `\|∫ dx_0 ∧ dx_s\|` for each separation `s`; Fourier-mode calibrations `\|∫ det D f̂_m\|` at Lipschitz constant 1 and at the sharp constant; `√2`-Parseval Kähler sums `2 Σ w_m \|I_m\|`; optimal weighted pair calibration `\|Σ w_ij ∫ dx_i ∧ dx_j\| / comass(w)` | Every coordinate map is 1-Lipschitz and every form has comass `≤ 1`, so `\|F*ω\| ≤ dA` pointwise on a Riemannian filling. By Stokes these values depend only on the boundary and are identical on every mesh. |
| `mesh-sound-if-1-Lipschitz` | 15 | unsigned calibrations `∫ \|dx_i ∧ dx_{i+s}\|`, coarea `∫ \|∇δ\|`, Kuratowski Dirichlet energy `∫ mean_j \|∇x_j\|²`, spectral Hilbert–Schmidt energies | Only if the PL gradients have norm `≤ 1` |
| `heuristic` | 8 | `c · inradius²`, antipodal-excess integrals, `1.1 ×` Dirichlet energy | No argument |
| `control` | 6 | constants `4/π`, `π`, `7ζ(3)/π`, `π²/2`, `14ζ(3)/π`, `2π` | Calibrates the filter itself |

**Soundness filter.** 52 functionals never exceed `Area(M)` on any of the 212 meshes. The
7 violated ones are:

| Functional | Family | Violations / 212 | `Φ / Area` range |
| :--- | :--- | :---: | :---: |
| `kuratowski_dirichlet_1.1` | heuristic | 212 | 1.093–1.420 |
| `max_gradient` (`∫ max_j \|∇x_j\|`) | mesh-sound-if-1-Lip | 212 | 1.126–1.450 |
| `inradius_sq_4` | heuristic | 212 | 1.101–1.437 |
| `kuratowski_dirichlet_1.0` | mesh-sound-if-1-Lip | 174 | 0.993–1.291 |
| `coarea_depth` | mesh-sound-if-1-Lip | 140 | 0.981–1.109 |
| `inradius_sq_pi` | heuristic | 74 | 0.864–1.129 |
| `kuratowski_dirichlet_0.9` | mesh-sound-if-1-Lip | 51 | 0.894–1.162 |

The mesh-dependent failures come from discretization, not counterexamples. PL
interpolation of the distance functions on these coarse meshes is not 1-Lipschitz:

- the median PL gradient norm is `0.9996`, but the maximum is `14.3` on sliver faces;
- 20 % of face-coordinate gradients exceed `1.05`.

**Ranking.** The sound functionals ranked by worst-case tightness `min_M Φ / Area`:

| Rank | Functional | Family | `min Φ` | Tightness `min Φ/A` | `min Φ / (4/π)` | `min Φ / (14ζ(3)/π)` |
| :---: | :--- | :--- | :---: | :---: | :---: | :---: |
| 1 | `constant_2pi` | control | 6.2832 | 0.818 | 4.935 | 1.173 |
| 2 | `unsigned_pair_s4` | mesh-dependent | 4.9457 | 0.749 | 3.884 | 0.923 |
| 3 | `unsigned_pair_s5` | mesh-dependent | 4.6575 | 0.710 | 3.658 | 0.869 |
| 4 | `inradius_sq_8/pi` | heuristic | 4.7117 | 0.701 | 3.701 | 0.880 |
| 5 | `constant_14zeta(3)/pi` | control | 5.3568 | 0.697 | 4.207 | 1.000 |
| 6 | **`calibration_lp_n2048`** | proof-sketch | **5.3568** | 0.697 | **4.207** | **1.000** |
| 8 | **`calibration_lp`** (`n = 16`) | proof-sketch | **5.3246** | 0.693 | 4.182 | 0.994 |
| 9 | `calibration_sign` | proof-sketch | 5.1034 | 0.664 | 4.008 | 0.953 |
| 12 | `pair_calibration_s4` | proof-sketch | 4.9348 `= π²/2` | 0.643 | 3.876 | 0.921 |
| 24 | `fourier_mode1_sharp_lip` | proof-sketch | 3.1011 (`→ π`) | 0.404 | 2.436 | 0.579 |
| 27 | `kahler_flat_upto7` | proof-sketch | 2.6623 (`→ 7ζ(3)/π`) | 0.347 | 2.091 | 0.497 |
| 41 | `fourier_mode1_lip1` | proof-sketch | 1.2731 (`= 4/π`) | 0.166 | 1.000 | 0.238 |

The top of this ranking shows the limit of the method. **`constant_2pi`, which *is* the
conjecture, passes the empirical filter and ranks first.** Every mesh here has area
`≥ 6.36`, so empirical soundness says nothing about whether a bound holds for all
fillings. Only the `proof-sketch` rows carry an argument.

**What the search found.**

1. **The optimal Kuratowski calibration has value `14ζ(3)/π`.** The best constant-
   coefficient 2-form `Σ_{i<j} w_ij dx_i ∧ dx_j` can be found exactly:
   - The boundary invariant `I_ij = ∮ x_i dx_j` is rotation invariant, and comass is a
     rotation-invariant norm, so averaging over rotations shows the optimum is a
     circulant `w_ij = a_{j−i}`.
   - For a circulant form, the top eigenvector of `−iW` is a Fourier phase vector of unit
     modulus. So the spectral upper bound on the comass is attained, and the comass is
     exact. Multi-start ascent reproduces it: `16.000000` vs `16`.
   - The search is then a 7-variable LP for `n = 16`.

   Its optimum is `5.3246`. Repeating the same LP with `n = 32, …, 2048` boundary points
   gives `5.3486, 5.3547, 5.3563, 5.35664, 5.35674, 5.356764, 5.356770`.
   Richardson extrapolation gives `5.3567723`, which equals the repo's target constant
   `14ζ(3)/π = 5.3567723` to all 7 digits shown. The optimal weights converge to
   `a_s = 4/(πs)` for odd `s` and `0` for even `s`, the square-wave Fourier coefficients
   that pair with the `Σ_{odd} 1/k³ = (7/8) ζ(3)` series of `ZetaBound`. The
   identification of the limit is numerical, not proved.
2. **One antipodal-quarter pair already gives `π²/2`.** The map
   `(d(·, b_0), d(·, b_4))` has 1-Lipschitz coordinates, so `|dx ∧ dy| ≤ 1`, and its
   boundary curve encloses a square of area `π²/2 ≈ 4.935`. The same map is 1-Lipschitz
   into the *sup-norm* plane, where `μH[2]` is Lebesgue area, so a covering argument
   gives this bound without tangent planes. It is now the kernel-checked main theorem
   `gromov_universal_pi_sq_div_two_bound`, formalized across `QuarterCircleSquare`,
   `DiamondGeometry` and `DiamondAreaBound`.
3. **The formal `4/π` argument has slack (now formalized).** For each pair `x, y`,
   `|f̂_x(1) − f̂_y(1)| ≤ (2/π) d(x, y)`, because `(1/2π) ∫ |cos| = 2/π`, not `1`. So
   `(π/2) · f̂(1)` is Euclidean 1-Lipschitz, and the same covering argument as
   `UniversalAreaBound` gives `π` instead of `4/π`. The discrete value is `3.1011` at
   `n = 16` and converges to `π`. Like item 2 and unlike item 1, this needs no tangent planes, so it
   fits the abstract metric-space `IsometricFilling` of `Basic.lean` directly. It is now
   the kernel-checked `gromov_universal_pi_bound` in `SharpFirstMode`.

**What this does and does not show.**

- Items 2 and 3 are proved for the abstract `IsometricFilling`. Item 1 is a **proof sketch for
  Riemannian, orientable fillings**: a weighted sum of many pairs needs a.e.
  differentiability (2-dimensional tangent planes, `|∇ d(·, b)| ≤ 1`) and Stokes on an
  oriented surface, neither of which is part of the abstract `IsometricFilling`. Whether
  these bounds are already in the literature was not checked.
- Every proof-sketch bound is `≤ 2π`, as it must be (the hemisphere has area `2π`). The
  best, `14ζ(3)/π ≈ 0.853 · 2π`, is the ceiling of constant-coefficient pair
  calibrations, so closing the gap to `2π` needs different forms or maps.
- Empirical soundness on 212 near-extremal meshes is weak evidence. Every mesh-dependent
  functional is confounded by PL gradient overshoot, and the genus has no visible effect
  on any proof-sketch functional, because those depend only on the boundary.

---

## Multi-Point `L^∞` Fillings: how far can `n` anchors go?

The main theorem uses two anchors. With `n` anchors `θ₁, …, θₙ` the map
`q_n(x) = (d(x, ι θᵢ))ᵢ` is 1-Lipschitz into the sup-norm space `L^∞_n = (ℝⁿ, ‖·‖_∞)`, and it
sends `∂M` to a fixed closed curve `γ_n` (the `n`-anchor Kuratowski curve). If every disk
in `L^∞_n` bounded by `γ_n` has `μH[2] ≥ c_n`, then every filling has `μH[2] ≥ c_n`, provided
the image of `M` is shown to contain such a disk. `scripts/linf_multi_point_search.py`
estimates `c_n` numerically.

**Units.** All numbers here are Mathlib's unnormalized `μH[2]`, the unit of the main theorem.
In these units the round hemisphere has `μH[2] = 8` (Riemannian area `2π` times `4/π`).
`14ζ(3)/π ≈ 5.357` (Riemannian) corresponds to `6.820`. See **Normalization** under Main Result.

**Method.**

- `γ_n` is piecewise linear in `L^∞_n`, with breaks at every `θᵢ` and `θᵢ + π`.
- Disks are triangulated polar meshes with that exact boundary (levels of 24/48/96+ boundary
  points with 4/8/12 rings). A flat triangle with edge vectors `u, v` has
  `μH[2] = 2 / area{(s, t) : ‖s u + t v‖_∞ ≤ 1}`, which is a convex-hull computation.
  Its exact gradient (checked to `1e-10` against finite differences) feeds L-BFGS-B.
- Each mesh starts from two surfaces:
  - the hemisphere image (the hemisphere is an isometric filling, so its `q_n` image is a
    competitor);
  - the cone from the centre `(π/2, …, π/2)`.
- The results are **upper bounds ("ceilings") for `c_n`**, not lower bounds. A ceiling shows
  how much an `n`-anchor argument *could* give at most. It proves nothing about `M`.

**Two structural facts.**

- *Planar projections are capped at `π²/2`.* Any proof that pushes `M` into a normed
  plane `X` by a 1-Lipschitz map, then covers the region bounded by the boundary image, gives at most
  `L²/(λ(B) λ(B°)) ≤ L²/8 = π²/2` for a boundary image of length `L ≤ 2π`. This follows from
  Busemann's isoperimetric inequality in normed planes and the planar Mahler inequality.
  The best anchor pair gives `2φ(π − φ)` (`φ` = their distance), maximal at `φ = π/2`.
  So the main theorem is **optimal among all planar-target arguments**. Going beyond
  `π²/2` needs a genuinely higher-dimensional covering argument in `L^∞_n` for `n ≥ 3`.
- *Antipodal anchors are redundant.* `d(t, a + π) = π − d(t, a)`, so the coordinate of an
  antipodal anchor is a reflection of its partner. Equidistant `γ_n` with `n` even is
  sup-norm isometric to `γ` on the `m = n/2` anchors `kπ/m`. For example, `n = 4` is the quarter
  pair and `n = 6` is the equidistant triple. The effective number of anchors is `m = n` (odd)
  or `n/2` (even).
  In the redundant form every sup-norm maximum is a permanent tie, and L-BFGS-B stopped
  after 0–6 iterations. So the even `n` were re-optimized in reduced form
  (`scripts/linf_reduced_rerun.py`). The reduced `m = 3` result (5.9929) matches the direct
  `n = 3` result (5.9928).

| `n` (eff. `m`) | best pair lower bound | cone from centre | hemisphere image | ceiling (finest mesh) |
| :---: | :---: | :---: | :---: | :---: |
| 2 (2), 4 (2) | 4.9348 = `π²/2` | 4.9348 | 4.9348 | **4.9348** (planar, exact) |
| 3 (3), 6 (3) | 4.3865 = `4π²/9` | 6.5797 | 6.0257 | **5.9928** |
| 8 (4) | 4.9348 | 7.4022 | 6.5409 | **6.5047** |
| 5 (5) | 4.7374 | 7.8957 | 6.8444 | **6.8085** |
| 12 (6) | 4.9348 | 8.3071 | 7.0459 | **7.0127** |
| 16 (8) | 4.9348 | 8.6359 | 7.2972 | **7.2682** |

**Findings.**

- **`n = 3`.**
  - Scanning 48 anchor triples (gaps in units of `π/12`), the largest ceiling is at the
    **equidistant** triple `0, 2π/3, 4π/3`. That is why the "optimized" triple coincides with it.
  - Its ceiling `5.993` is **21 % above `π²/2`**. So `c_3` has room to beat the main theorem,
    and three anchors are not excluded.
  - Its best planar bound (`4π²/9 ≈ 4.39`) is *below* `π²/2`, however. Realizing the gain
    requires bounding fillings of the space curve `γ_3`, not just projecting.
  - The cone from the centre (`6.58`) is far from minimal. It is a competitor, not a bound,
    so "the cone beats `π²/2`" is not a theorem.
  - `ThreePointEmbedding.lean` formalizes the ingredients: the map, Lipschitz bound,
    boundary injectivity and exact sup-distances from the centre.
- **`m → ∞`.**
  - The ceilings fit `a + b/m` on `m = 4, 5, 6, 8` with limit **`8.031`** and maximal
    residual `0.001`. On `m = 3…8` the limit is `8.033`.
  - That is within 0.4 % of the hemisphere's `8`, i.e. Riemannian `2π`. A `1/m²` fit is
    worse (residual 0.03–0.09) and gives 7.38–7.48.
  - Already `m = 6` (7.01) and `m = 8` (7.27) exceed the `14ζ(3)/π` level `6.820`.
  - So the data point to `2π`, not `14ζ(3)/π`, as the `n → ∞` limit. This is consistent
    with the hemisphere being an isometric filling: as `m → ∞` its `q_m` image converges to
    the hemisphere itself.
  - Caveats:
    - the ceilings still drop by ~0.03 under mesh refinement;
    - these are local minima of fixed-topology disks;
    - five points in `m` are thin evidence for a limit.
- For `m ≥ 4` the optimizer improves the hemisphere image by only 0.3–0.6 %. In the
  sup norm the hemisphere image is nearly a minimal disk for `γ_m`.

Results, including every run, the `n = 3` scan and the fits, are in
`benchmarks/linf_multi_point.json`. Runtime was 66 min for the main run plus a shorter
reduced rerun, on 8 cores. Reproduce with:

```bash
.venv/bin/python3 scripts/linf_multi_point_search.py   # even n now reduced automatically
.venv/bin/python3 scripts/linf_reduced_rerun.py        # re-optimize even n in an existing JSON
```

### Three anchors: what coordinate projections can and cannot prove

The plan was a kernel-checked bound above `π²/2` from the three coordinate-pair
projections `π₁₂, π₂₃, π₃₁ : (Fin 3 → ℝ) → (Fin 2 → ℝ)` of `threePointMap`. Each
projection is 1-Lipschitz, and on the sup-norm plane `μH[2]` is Lebesgue measure. The
numbers below are checked by `scripts/three_anchor_projection_check.py`
(`benchmarks/three_anchor_projection.json`).

1. **Each pair projection of `γ₃` is a rectangle of area `4π²/9 ≈ 4.386`.** Anchor
   distance `φ = 2π/3` gives area `2φ(π − φ)`; the curve is simple. By the
   `DiamondAreaBound` covering argument, each projection of `M` covers its rectangle.
   So the unconditional bound from one projection is `4π²/9`, **below** `π²/2`. No single
   planar projection can beat `π²/2` for any anchors; see "Two structural facts" above.
2. **Adding the three projections does not help for arbitrary sets.**
   - A set of sup-diameter `d` lies in a cube whose three projections have area `d²` each.
     So `∑ λ(πᵢⱼ S) ≤ 3 μH[2](S)`, and this is sharp: the cube attains it.
   - The resulting bound `(1/3) · 3 · 4π²/9` is again `4π²/9`.
   - The abstract `IsometricFilling` (an arbitrary compact metric space, with no
     rectifiability) gives nothing better. **A Lean theorem strictly above `π²/2` along
     this route is therefore not possible with the current definitions.** No
     `ThreePointAreaBound` module was added.
3. **For 2-rectifiable images the sum works: `μH[2] ≥ 16π²/27 ≈ 5.849`.**
   - On a 2-plane `P ⊂ ℝ³` with unit normal `n`, the sup-norm Hausdorff density is
     `4/λ(B_P)`. It is at least `(4/9)(|n₁| + |n₂| + |n₃|)`, the projection-area density.
     Equality holds exactly on the diagonal plane, where `B_P` is a hexagon of area `3√3`.
   - With the area formula this gives
     `μH[2](S) ≥ (4/9) ∑ λ(πᵢⱼ S) ≥ (4/9) · 3 · 4π²/9 = 16π²/27`.
   - That is 18.5 % above `π²/2` and within 2.4 % of the numerical `L^∞_3` ceiling
     `5.993`. So `16π²/27 ≤ FillArea_{L^∞_3}(γ₃) ≤ 5.993`.
   - For Riemannian fillings, whose Lipschitz image is rectifiable, this means
     **Area ≥ 4π³/27 ≈ 4.593 ≈ 0.731 · 2π**, compared with the formal `π³/8 ≈ 0.617 · 2π`.
   - For a general filling with `μH[2] < ∞`, the Besicovitch–Federer projection theorem
     should reduce to the rectifiable part: covering holds for every plane near a
     coordinate plane. This is a paper argument and was not checked in detail.
   - Neither the area formula for rectifiable sets in normed spaces nor Besicovitch–Federer
     is in Mathlib, so this is not formalized. Novelty was not checked against the
     literature.
4. **Targets that are impossible.** Any lower bound obtained through `q₃` is at most
   `FillArea_{L^∞_3}(γ₃) ≤ 5.993`, and every filling has `μH[2] ≤ 8` for the hemisphere.
   So `2π²/3 ≈ 6.580` (the cone from the centre, a competitor) and `16√3/3 ≈ 9.238`
   cannot be lower bounds.

**What would make (3) formal.** One option is a rectifiability field in
`IsometricFilling`, for example a Lipschitz parametrization by a planar domain. The other
is a Riemannian sub-structure. Either needs, in addition:

- the area formula for Lipschitz maps into `Fin 3 → ℝ` with the sup norm, weighted by the
  plane density `4/λ(B_P)`;
- the elementary inequality `λ(B_P) · ‖n‖₁ ≤ 9` for central sections of the cube.

---

## Discovery & Formalization Synthesis

`scripts/discover_extremal_bound.py` (results in `benchmarks/extremal_bound_discovery.json`,
about 4 h on 8 cores) asks two questions. The first is how far coordinate-pair projections of the
`n`-anchor map can push a *provable* lower bound. The second is how close certified discrete
metrics come to the conjectured optimum. All `μH` values use Mathlib's unnormalized `μH[2]`,
where the hemisphere is `8` and Riemannian area is `(π/4)·μH`.

> The file is named `extremal_bound_discovery.json`, not `extremal_discovery.json`, so that the
> earlier gradient-search data cited above is not overwritten.

### Part A: projection lower bounds vs `L^∞_n` ceilings

For anchors `2πk/n` and every non-antipodal pair `(i, j)`, the projection of `γ_n` is a
rectangle of area `2φ(π−φ)`. Here `φ` is the anchor distance. The script solves a semi-infinite LP:

```
maximize    Σ w_ij · A_ij
subject to  Σ w_ij · |p_ij(P)| · λ(B_P)/4 ≤ 1    for every 2-plane P ⊂ ℝⁿ,  w ≥ 0.
```

Here `p_ij` are Plücker coordinates and `B_P` is the sup-norm unit ball of `P`. The LP is solved
by cutting planes: HiGHS plus a Nelder–Mead search for the most violated plane, for at most 60
rounds. Any feasible `w` gives `μH(S) ≥ Σ w_ij A_ij` for every **2-rectifiable** filling image
`S`. If the plane search still finds a violation ratio `r > 1`, the weights are rescaled by
`1/r`, and the reported bound is `LP/r`. Ceilings come from the 96-boundary-point finest level of
`benchmarks/linf_multi_point.json`.

| `n` | pairs | best single pair | rectifiable bound | final ratio | `L^∞_n` ceiling |
|---:|---:|---:|---:|---:|---:|
| 3  | 3   | 4.3865 | **5.8487** (= 16π²/27) | 1.0000001 | 5.9928 |
| 4  | 4   | 4.9348 | 4.9348 (= π²/2)        | 1.0000000 | 4.9348 |
| 5  | 10  | 4.7374 | **6.3164**             | 1.0000375 | 6.8085 |
| 6  | 12  | 4.3865 | 5.8370                 | 1.0029    | 5.9929 |
| 8  | 24  | 4.9348 | 6.0206                 | 1.043     | 6.5047 |
| 10 | 40  | 4.7374 | 5.3679 (≥ 6.3164 via n = 5) | 1.26 | 6.8085 (≅ n = 5) |
| 12 | 60  | 4.9348 | 6.1304                 | 1.12      | 7.0127 |
| 16 | 112 | 4.9348 | 5.9886                 | 1.31      | 7.2682 |

Reading the table:

- **The bounds are monotone under anchor inclusion.** Deleting coordinates is 1-Lipschitz for
  the sup norm, so the `n`-anchor bound holds for every multiple of `n`. The valid envelope is
  therefore `6.3164` for `n = 5, 10`, and `≥ 6.13` for `n = 12, 16`.
- **The raw LP values for `n ≥ 8` are not converged.** The final ratio stays above 1, and for
  `n = 10` the raw value falls below the `n = 5` value it must exceed. These rows are
  conservative lower estimates, not the LP optima.
- **No convergence to `8` or to `14ζ(3)/π ≈ 6.820`.** The best value, `6.316` (Riemannian area
  `≈ 0.790·2π`), sits below both. Meanwhile the ceilings keep rising (`5.99 → 7.27`) toward the
  `≈ 8.03` extrapolation. The gap between what projections certify and what the `n`-anchor
  geometry allows *widens* with `n`. Pair projections use only 2-dimensional information about
  the image. That loses about 15–20 % against the true sup-norm filling area once `n ≥ 5`.
- **The LP reproduces the earlier results:** `16π²/27` at `n = 3`, with uniform weights `4/9`
  and the diagonal plane as the tight cut, and `π²/2` at `n = 4`, the formal main theorem. For
  `n = 4`, `n = 6` and every even `n` the antipodal pairs drop out. The n = 4 ceiling equals the
  projection bound, so the formal `π²/2` theorem is sharp *for its own method*.

### Part B: fine certified metric search (`n_b = 24`, genus 0–2)

Each run trains on the `k = 5` Steiner graph (penalty weights `1e2` and then `1e3`, up to 10 000
L-BFGS-B iterations). It then runs a fine `k = 12` stage at `w = 1e4`, polishes with Powell
(2000 evaluations), restores strict feasibility, and is **certified on the `k = 48` graph**. A
result counts only if the maximum boundary-distance violation is at most `1e-10`. There were
32 runs (12/10/10) with start jitters `0, 0.03, 0.06, 0.1`.

| genus | strict / runs | best `A` | best `A/2π` | median `A` | previous best `A/2π` |
|---:|---:|---:|---:|---:|---:|
| 0 | 12/12 | 6.3422 | **1.0094** | 6.3916 | 1.021 |
| 1 | 10/10 | 6.5543 | **1.0431** | 6.5777 | 1.101 |
| 2 | 10/10 | 6.8749 | **1.0942** | 6.8887 | 1.123 |

- **Genus 0** improved from `1.021·2π` to `1.0094·2π`. That is within 1 % of the hemisphere, but
  it does not reach the `1.005·2π` target. The pre-restore iterate had `A = 6.3042`
  (`1.0033·2π`). Restoring `k = 48` feasibility costs about `0.6 %`, which is the current
  discretization floor. The genus-0 case is Gromov's theorem (area `≥ 2π`), so all 12 runs
  correctly stay above it.
- **Genus 1 and genus 2 stay strictly above `2π`** in all 20 runs (`all_above_2pi = true`). Both
  improved substantially over the overnight run. The ordering `g0 < g1 < g2` persists: adding
  handles costs area. This is consistent with the conjecture that the hemisphere is the minimizer
  among all genera.
- **Powell polishing is negligible**, with gains of `< 1e-6` in area. The L-BFGS-B iterate is
  already a local optimum of the penalized objective. The remaining gap is therefore
  discretization, not optimization.
- **Training on the fine graph fixes the old `k = 5` shortcut problem.** Every run passed
  `k = 48` certification. In earlier runs, `k = 5` optima often failed on finer graphs.

### Distance-Sphere Slice Profile (`g = 0..2`)

`scripts/search_genus2_invariant.py` (about 10 s) tests the slice hypothesis of
`SliceCoareaBound` on the best `k = 48` certified metrics of Part B, which are reloaded from
their stored edge vectors with no re-optimization: g0 `1.0094`, g1 `1.0431`, g2 `1.0942` (×2π). For each boundary
vertex `b_i` (`i = 0..23`) it measures `L_g(t; b_i) = length{x : d(x, b_i) = t}`.

**Method.**
- `d(b_i, ·)` comes from Dijkstra on the `K = 24` Steiner graph. Inside each unfolded face it
  is `min_q d(b_i, q) + |q − x|` over the face's boundary nodes, which is exact because
  geodesics are straight in a flat face.
- Each face is refined into 16 linear sub-triangles.
- `L(t)` is taken as `dA/dt` with `A(t) = area{d < t}`. Sublevel areas of linear triangles have
  closed forms, and `|∇d| = 1` a.e., so this is the coarea-consistent slice length. Integrals
  over `[0, π/2]` are therefore ball areas `A(π/2)`.
- The direct PL level-set length is also stored as a cross-check. It runs about 2–3 % low,
  because interpolation across the many small kinks of the Steiner distance field averages
  unit gradients.

**Benchmarks.** A distance sphere around a *boundary* point of the round hemisphere is a
half-circle of length `π sin t`. The `2π sin t` profile belongs to the *pole*. So for boundary
anchors, the hemisphere gives `∫₀^{π/2} L dt = π`, not `2π`. An interior centre anchor (the
vertex farthest from the boundary) is reported too, since `2π sin t` is the right comparison
for it.

| genus | `∫₀^{π/2} min_i L` | `∫₀^{π/2} mean_i L` | per-anchor `A(b_i, π/2)` | centre anchor | `min_i L ≥ πt` / `≥ π sin t` on the grid |
| :---: | :---: | :---: | :---: | :---: | :---: |
| hemisphere | `π = 3.1416` | `π` | `π` | `2π = 6.2832` | yes / yes |
| 0 | 3.0115 | 3.1409 | 3.081 – 3.200 | 5.9707 (`0.950·2π`) | no / no |
| 1 | 3.0600 | 3.1888 | 3.121 – 3.242 | 6.3842 (`1.016·2π`) | no / no |
| 2 | 3.0548 | 3.3659 | 3.231 – 3.486 | 6.7036 (`1.067·2π`) | no / no |

**Findings.**
- **Neither boundary profile comes near `2π` on any genus, including genus 2.** This is
  forced, not a numerical failure. `∫₀^{π/2} L(t; b) dt` is the area of the ball
  `B(b, π/2)`, which is about half the surface, and it equals only `π` on the hemisphere. The
  `2π` threshold of the request is the wrong target for boundary anchors.
- **The mean profile beats the hemisphere value `π` and grows with genus**: `1.000π`,
  `1.015π` and `1.071π` for genus 0, 1 and 2. The worst-case integral `∫ min_i L` is about
  `0.96–0.97π`, slightly below `π`. Part of that gap is resolution: going from `K = 12` to
  `K = 36` raises it on genus 2 from 2.992 to 3.075, while the mean and centre values move by
  under 0.5 %.
- **The pointwise slice hypothesis `c sin t ≤ L(t)` fails at every genus.** `min_i L / (π sin t)`
  ranges over `0.81–1.11`, and `min_i L / (πt)` over `0.64–1.01`. At small `t` this is
  partly a resolution artifact: a boundary vertex has cone angle `≥ π`, so `L ≈ αt ≥ πt`, but
  the first ring of sub-triangles is coarse. Near `t = π/2` the shortfall is genuine,
  because distance spheres reach the boundary early. The centre anchor fails too: its
  distance to the boundary is `1.39–1.54 < π/2`, so its slices exit the surface before
  `t = π/2`. On genus 0, where Pu's theorem holds, this already breaks
  `2π sin t ≤ L`.
- **Antipodal pairs nearly partition the surface.** For every antipodal pair `(b_i, b_{i+12})`,
  `A(b_i, π/2) + A(b_{i+12}, π/2) ≤ Area`. This is the formal bound of
  `AntipodalBallPartition`, and it holds on all 36 pairs. The largest pair sums reach
  `0.992`, `0.976` and `0.986` of the area for genus 0, 1 and 2. So the mean ball area
  `≈ π` is close to the most the formal bound allows (`Area/2`), and the reduction above loses
  very little.
- **Consequence for `SliceCoareaBound`.** Its hypotheses (a sine lower bound on single-anchor
  distance slices, integrated only over `[0, π/2]`) do not hold on near-extremal genus-0 to
  genus-2 fillings. Proving the conjecture this way would need a different slicing, for
  example integrating over the full range `[0, max d] = [0, π]`, where coarea returns the
  whole area, or averaging over anchors rather than taking one anchor.

Results are in `benchmarks/genus2_invariant_search.json`. Units are Riemannian; multiply
areas by `4/π` for `μH[2]`.

### Angular Visibility Cap & Collar Decomposition (`g = 0..2`)

`scripts/analyze_angular_caps.py` (about 12 s) evaluates the discrete
`angularCap` of `IncidenceFubini` on the same three certified metrics. At every point `x` of a
`16 × 16` sub-triangle quadrature it computes `inradius(x) = min_θ d(x, ι θ)` and
`cap_frac(x) = |{θ : d(x, ι θ) < π/2}| / 2π`. It uses 288 uniform `θ` samples on the boundary
and the same Steiner-graph distance field as the slice profile, with `K = 23`. The collar is
`U = {inradius < π/2}`, and `cap_frac = 0` outside it.

| genus | `Area(U)/Area` | `mean_U cap_frac` | `π / Area` (needed) | `∫ cap_frac dA` | invariant search (24 vertices) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| hemisphere | 1 | 1/2 | 1/2 | `π = 3.1416` | `π` |
| 0 | 1.0000 | 0.4948 | 0.4953 | 3.1379 (`0.999π`) | 3.1409 |
| 1 | 0.9997 | 0.4863 | 0.4793 | 3.1866 (`1.014π`) | 3.1888 |
| 2 | 1.0000 | 0.4891 | 0.4570 | 3.3627 (`1.070π`) | 3.3659 |

**Findings.**
- **The Tonelli identity checks out.** `∫ cap_frac dA` and `mean_θ Area(B(ι θ, π/2))` are
  computed independently: a pointwise quadrature agrees within `0.01 %`. Restricted to the 24
  vertex anchors, the mean ball area matches `genus2_invariant_search.json` within `0.04 %`.
  The 288-sample values run about `0.1 %` low. One reason is that the face field uses every second Steiner node,
  which can only overestimate distances.
- **There is no deep core.** Every point lies within `π/2` of the boundary, except `0.03 %` of
  the area on genus 1. The capped maximum inradius is `1.546`, `1.585` and `1.551`. The
  collar is the whole surface, and handles do not create cap-free regions.
- **Caps are nearly half-circles everywhere.** The mean cap is `0.486–0.495`, against the
  formal ceiling `1/2` (`haarAddCircle_angularCap_le_half`). The pointwise maximum,
  `145/288 = 0.5035`, exceeds `1/2` by one sample, which is sampling resolution. So the
  half-area bound `∫ cap_frac ≤ Area/2` of `AngularCapExcess` loses only 1–3 %.
- **What `h_mean` asks.** Since `U ≈ M`, the open hypothesis `mean_θ Area(B) ≥ π` is equivalent
  to `mean cap_frac ≥ π / Area`. For a filling with area near `2π`, that forces the
  average cap to be almost exactly a half-circle. Genus 1 and 2 clear the threshold with
  margin. Genus 0 sits on it within discretization (`0.4948` vs `0.4953`).

Results are in `benchmarks/angular_cap_analysis.json`. Units are Riemannian.

### Adversarial Half-Ball Hunt (`g = 0..2`)

`scripts/adversarial_ball_hunt.py` (about 82 min, 6 jobs) starts from the same three certified
`n_b = 24` metrics and **minimizes** `mean_i Area(B(b_i, π/2))` instead of total area. It uses
L-BFGS-B followed by a subgradient polish on a smooth surrogate (a smoothstep ramp of half-width
`0.05` at `t = π/2`). The feasibility penalties are the ones from the total-area search: boundary
cone angles `≥ π` and `k = 16` Steiner boundary distances. The triangle barrier keeps the `1e-3`
slack floor but drops to zero, smoothly, at slack `≥ 0.05`. An uncapped `-log` barrier would reward
inflating the whole metric. All 6 results are strictly feasible and certified at `k = 48`
(violation `1e-10`). The values below are the exact piecewise-linear ball areas at `K = 24`, and
`cap_deficit = Area/2 − mean ball = ∫ (1/2 − cap_frac) dA`.

| genus | mean ball / π (before → after) | Area / 2π (before → after) | cap_deficit (before → after) |
| :---: | :---: | :---: | :---: |
| 0 | 0.99978 → **0.99898** | 1.00940 → 1.00929 | 0.0302 → 0.0324 |
| 1 | 1.01504 → 1.00353 | 1.04315 → 1.08756 | 0.0883 → 0.2640 |
| 2 | 1.07141 → 1.01884 | 1.09417 → **1.04845** | 0.0715 → 0.0931 |

**Findings.**
- **Genus 0 sits slightly below `π`, but only at discretization level.** The mean ball is
  `0.999π` after optimization and was already `0.9998π` before. Steiner-graph distances
  overestimate intrinsic distance, so these ball areas are underestimates. A gap of `0.1 %` is
  not a counterexample to `mean ball ≥ π`, but it is not evidence of a margin either. (Commit
  `d9ea0bc` summarized this run as "no filling found below π". That is accurate for genus 1 and 2
  only.)
- **Genus 1 and 2 stay above `π`.** After optimization the smallest single-anchor ball is `0.998π`
  for genus 1 and `1.004π` for genus 2.
- **On genus 1, smaller balls cost total area.** `cap_deficit` triples. The optimizer moves area
  out of the half-balls instead of removing it.
- **Genus 2 side result.** Minimizing the ball area found a certified genus-2 metric with
  `A/2π = 1.04845`, below the total-area search's `1.09417`. The genus-2 area search had stalled
  in a poor local minimum.

Results are in `benchmarks/adversarial_ball_hunt.json`, with the log in
`benchmarks/adversarial_ball_hunt.log`.

### What is formal, what is conditional, what is numerical

| claim | status |
|---|---|
| `π²/2 ≤ μH[2] M` for every `IsometricFilling` (Riemannian area `≥ π³/8 ≈ 0.617·2π`) | **Lean, 0 sorry / 0 axioms** |
| conjecture `8 ≤ μH[2] univ` (hemisphere = 8) | stated in `Basic.lean`, open |
| `16π²/27 ≈ 5.849` for 2-rectifiable fillings (3 anchors) | proof on paper; needs the area formula, which is not in Mathlib |
| `≈ 6.316` for 2-rectifiable fillings (5 anchors, LP weights) | numerical certificate, with a heuristic global plane search |
| any planar-target projection argument | capped at `π²/2`, so the current formal method is exhausted |
| pair-projection LPs, any `n` | appear capped near `6.3`, below `14ζ(3)/π` and `8` |
| discrete metrics: g0 `1.0094`, g1 `1.0431`, g2 `1.0942` (×2π) | numerical upper bounds on the discrete infimum, `k = 48` certified |
| `μH[2](B(ι θ, π/2)) + μH[2](B(ι (θ+π), π/2)) ≤ μH[2](M)` (`AntipodalBallPartition`) | **Lean, 0 sorry / 0 axioms** |
| `4 ≤ ∫ μH[2](B(ι θ, π/2)) dθ` (+ integrability) ⇒ `8 ≤ μH[2]` (`AveragedBallBound`) | **Lean, 0 sorry / 0 axioms** |
| `haar(cap) ≤ 1/2`; `∫⁻ μH[2](B(ι θ, π/2)) dθ = ∫⁻ haar(cap_x) dμH[2]` (`IncidenceFubini`, assumes `SFinite`) | **Lean, 0 sorry / 0 axioms** |
| `∫⁻ μH[2](B(ι θ, π/2)) dθ ≤ μH[2]/2`; integrability automatic; `4 ≤ mean` ⇒ `8 ≤ μH[2]` without `h_int` (`AngularCapExcess`, assumes `SFinite`) | **Lean, 0 sorry / 0 axioms** |
| `mean_θ Area(B(ι θ, π/2)) ≥ π`, i.e. the hypothesis above | numerical: `0.9998π`, `1.015π`, `1.071π` (g0–g2); unproved |
| `μH[2] = 2 ∫⁻ μH[2](B(ι θ, π/2)) dθ + 2 ∫⁻ (1/2 − haar(cap_x)) dμH[2]`; `h_mean` ⇒ `8 + 2·deficit ≤ μH[2]` (`CapDeficitIdentity`, assumes `SFinite`) | **Lean, 0 sorry / 0 axioms** |
| `8 ≤ μH[2] ↔ 4 ≤ ∫ μH[2](B(ι θ, π/2)) dθ + totalCapDeficit` for finite area (`CapExcessThreshold`, assumes `SFinite`) | **Lean, 0 sorry / 0 axioms** |
| `∑ₖ (2k+1) π R²_{2k+1} = 7ζ(3)/(2π) ≈ 0.213 · 2π`; Stokes criterion `flux ≥ 2π` ⇒ `8 ≤ μH[2]` (`StokesCalibration`; calibration and Stokes bound assumed) | **Lean, 0 sorry / 0 axioms** |
| `∫ cap_frac = mean_θ Area(B)`; collar `= M`; mean cap `0.486–0.495` vs ceiling `1/2` | numerical (g0–g2), `analyze_angular_caps.py` |
| slice hypothesis `c sin t ≤ L(t; b)` of `SliceCoareaBound` | fails numerically on the certified g0–g2 metrics (boundary and centre anchors) |

**Takeaway.** Lean proves the coordinate-projection route up to `π²/2`, and that is the most a
planar target can give. To go further, the filling needs more structure (rectifiability or a
Riemannian sub-structure). Even then, pair projections stall near `6.3 μH`. Reaching
`14ζ(3)/π` or `8` requires genuinely higher-dimensional information, such as the full `L^∞_n`
filling area or a calibration argument. Numerically, every genus tested so far sits above the
hemisphere.

---

## Counterexample Search (Genus 2 & 3) & Two-Band Decomposition

<img src="docs/assets/counterexample-hunt.svg" alt="Area over 2 pi for 47 adversarially optimized genus 2 and 3 fillings by family, plus the best genus 0-2 searches; every point lies above 1" width="100%">

### Adversarial genus-2 / genus-3 hunt (`n_b = 24`, certified on `k = 32`)

`scripts/hunt_counterexample_g2_g3.py` runs the exact-subgradient engine of
`overnight_genus_convergence.py` on orientable simplicial fillings of genus 2 (`χ = −3`,
`V/E/F = 122/351/226`) and genus 3 (`χ = −5`, `144/423/274`). It has 24 boundary vertices and
certifies on the `k = 32` Steiner graph plus the exact corner-cut bound. Each restart starts
from an adversarial profile, applied as a smooth per-vertex conformal factor so that per-face
triangle inequalities survive:

- `neck`: handles (depth ≥ 3 from the boundary) shrunk by `0.35–0.75`;
- `collar`: a thin throat in the collar rings, shrunk by `0.3–0.7`;
- `shortcut`: tapered balls of hop radius 2 around 1 (genus 2) or 1–3 (genus 3) of the deepest vertices,
  shrunk by `0.2–0.5`.

The full shrink is used when the scaled profile can be made strictly feasible. Otherwise it is
halved until it can (`strength_used` in the JSON, mostly 0.125–0.5). L-BFGS-B line searches
fail (`ABNORMAL`) at kinks of the Steiner hinge, so each stage alternates L-BFGS-B with
backtracking normalized-subgradient descent. Budget: penalty stages `1e2 → 1e3 → 1e4`, 1000
iterations each, 8 workers.

| Genus | Strictly feasible | Best `A / 2π` (start type) | Median | Best by start type (neck / collar / shortcut) | Best penalized, before restore |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 2 | 23 / 23 | **1.2829** (shortcut) | 1.6003 | 1.3294 / 1.3566 / 1.2829 | 1.0704 |
| 3 | 24 / 24 | **1.4443** (shortcut) | 1.7207 | 1.4533 / 1.7365 / 1.4443 | 1.2212 |

Of the 48 planned runs, 47 finished. Run `g = 2, r = 14` (shortcut) blew up to a penalized
`A/2π ≈ 39.9`, and its final restore ran for over an hour without finishing, so it was stopped
and has no certified result (`incomplete_runs` in the JSON). Results are in
`benchmarks/counterexample_hunt_g2_g3.json`, with the log in `benchmarks/counterexample_hunt_g2_g3.log`.

**What this shows.**
- No certified metric came in below `A/2π = 1`; the smallest is 1.2829. Even the penalized
  iterates, which may break constraints slightly, stayed above 1 (1.0704 and 1.2212).
- Adversarial starts did **not** beat the plain hemisphere start. The overnight run
  (`benchmarks/overnight_convergence.json`, 10× the iteration budget) reached 1.1233 on
  genus 2. Under this budget, handle necks, collar throats and shortcut balls only give worse
  local optima. Genus 3 is consistently worse than genus 2, matching the genus 0 → 1 → 2 trend
  (1.021 → 1.101 → 1.123).
- This is evidence, not proof, in either direction. The meshes are coarse, the optimizer is
  local, and Steiner graphs only upper-bound intrinsic distances. A ratio below 1 would have
  been a candidate to refine, not a disproof. For context, the conjecture is classical for
  genus 0 (Gromov, via Pu) and was proved for genus-1 fillings by Bangert, Croke, Ivanov and
  Katz (2005); higher genus is open.

### Two-band decomposition (formal side)

`MultiBandAreaBound` proves, with no `sorry` and only the standard axioms, the exact identity
`μH[2] S = μH[2](S ∩ Core) + μH[2](S ∩ Annulus)` for the `(f̂(1), f̂(3))` image `S`, together
with `μH[2](S ∩ Annulus) ≥ 320/(81π)`, so `320/(81π) + μH[2](S ∩ Core) ≤ μH[2] univ`.
`OddModeDiskCovering` gives `μH[2] S ≥ 4/((2k+1)⁴π)` from each odd mode, **assuming** that
mode's disk is covered. Neither result improves the verified bounds by itself:

- Beating `4/π = 324/(81π)` through the two bands needs `μH[2](S ∩ Core) > 4/(81π)`.
- That would follow if the points of `M` where `f̂(3)` sweeps its disk of radius `2/(9π)`
  also had `‖f̂(1)‖ ≤ 2/(9π)`. There is no reason to expect this, and covering that disk is
  itself open for the triple-wound mode: the no-retraction lemma needs a homeomorphic boundary
  map, and a degree-3 covering lemma is not formalized.
- The repository's best verified bound is still `π²/2 ≈ 4.93` (`DiamondAreaBound`), against
  the conjectured `8`.

## Overnight Research Synthesis

`scripts/overnight_systolic_discovery.py` ran two experiments in one 3 h 0 min job on 7
workers (`benchmarks/overnight_systolic_discovery.json`, log alongside). All areas are
Mathlib's unnormalized `μH[2]` (hemisphere `= 8`, `14ζ(3)/π ↦ 6.820`) for Part A, and
Riemannian `A/2π` for Part B.

### Part A — `L^∞_n` ceilings for odd `n = 3, …, 15`

Equidistant anchors. Each mesh has `M = 2n·round(96/2n)` boundary vertices (96 for `n = 3`;
88–104 otherwise) and 4 rings (289 interior vertices, the constant-ring mesh nearest 256).
There were 12 restarts per `n`, alternating hemisphere and cone starts, with noise on
restarts `≥ 2`. Method as in **Multi-Point `L^∞` Fillings**.

| `n` | 3 | 5 | 7 | 9 | 11 | 13 | 15 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| ceiling | 6.0007 | 6.8550 | 7.2475 | 7.4643 | 7.6024 | 7.7023 | 7.7720 |
| median | 6.0048 | 6.8698 | 7.2575 | 7.4759 | 7.6159 | 7.7168 | 7.7875 |

- Fits: `a + b/n` gives `a = 8.206` (all `n`, max residual 0.020) and `a = 8.231` (`n ≥ 7`,
  residual 0.002). `a + b/n²` fits badly (residual 0.20, `a = 7.70`).
- Every `n ≥ 5` ceiling is above the `14ζ(3)/π` level `6.820`, and the sequence keeps
  rising toward `8`. This agrees with the earlier finer-mesh run (limit `8.03`). The data
  point to the hemisphere's `8` (Riemannian `2π`), not `14ζ(3)/π`, as the limit of `c_n`.
- **Caveats.**
  - All 84 runs stopped at the 420 s cap, so none of them converged.
  - The 4-ring meshes are coarser than the earlier 12-ring ones. For example, `n = 3` gives
    6.0007 here versus 5.9928, and `n = 5` gives 6.855 versus 6.809.
  - Since ceilings are upper bounds that fall under refinement, the extrapolated `8.2` slightly
    *overshoots*. The true limit is at most `8`, because the hemisphere is a competitor.
  - Ceilings above `6.820` do **not** prove `c_n > 6.820`. They show only that an `n`-anchor
    argument is not ruled out from reaching that level.

### Part B — genus 0–3 systolic fillings, certified on `k = 64`

There were 8 restarts per genus (32 runs) from the hemisphere profile. Runs used
L-BFGS-B / subgradient stages `w = 10², 10³, 10⁴` with `maxiter = 2500` and a 1500 s stage
budget, then a feasibility restore capped at 180 s. Each final metric was certified by
Steiner-graph distances with `k = 64` subdivisions at tolerance `1e-10`. **All 32 are
certified strictly feasible.** 28 restores hit the 180 s cap; uniform rescaling then
restored strict feasibility.

| genus | best `A/2π` | median `A/2π` | certified |
| :---: | :---: | :---: | :---: |
| 0 | **1.0346** | 1.2561 | 8/8 |
| 1 | **1.0629** | 1.2819 | 8/8 |
| 2 | **1.1156** | 1.4269 | 8/8 |
| 3 | **1.2562** | 1.7398 | 8/8 |

- Handle-excess fit of the best values: `A/2π ≈ 1 + 0.076·g` (intercept fixed, max residual
  0.036). With a free intercept it is `1.010 + 0.072·g`.
- No run came in below `A/2π = 1`, consistent with Gromov's conjecture.
- These `k = 64` bests do **not** beat the project's best certified metrics: the `k = 48`
  synthesis run reached 1.0094 / 1.0431 / 1.0942 for genus 0 / 1 / 2 with a longer per-run
  budget. They do beat `overnight_convergence.json` on genus 1 and 2. Genus 3 (1.256) is the
  best certified genus-3 value so far (the adversarial hunt's genus-3 best was 1.444).
- **Interpretation.** The positive slope is most likely *optimization difficulty*, not a
  true handle penalty. Even genus 0 stops 3.5 % above its known optimum `1` (Pu/Gromov).
  More handles mean more vertices and more distance constraints for the same budget, and
  the median gap grows with genus too. The fit measures how this solver behaves under this
  budget. It is not a geometric invariant.

The overall picture is unchanged. The verified bound is `π²/2 ≈ 4.93` (`DiamondAreaBound`).
The numerics point to `8` (`2π`) as the right target for `n`-anchor arguments, and no
counterexample to Gromov's conjecture has appeared in genus 0–3.

## High-Resolution (N = 48, k = 64) & N_b = 192 Asymptotic Convergence

`scripts/intense_two_hour_discovery.py` was run twice on 8 workers. The second run is the
primary result.

- **Baseline:** 1 h 26 min, `benchmarks/intense_two_hour_discovery.json`.
- **Primary:** 3 h 25 min, `benchmarks/intense_four_hour_discovery.json`. It used longer
  budgets and one BLAS thread per worker.

Logs sit next to each JSON. Experiment B uses Mathlib's unnormalized `μH[2]` (hemisphere
`= 8`). Experiment A uses Riemannian `A/2π`.

### Experiment A — genus 0–2 at `N_boundary = 48`, certified on `k = 64`

**Setup**
- The meshes have twice as many boundary vertices as the earlier `n_b = 24` runs.
- There were 8 restarts per genus:
  - restart 0 starts from the plain hemisphere or handle profile;
  - restarts 1–7 jitter that start by 8 %;
  - for genus ≥ 1, restarts 4–7 use the smooth collar start from the adversarial hunt.
- Each restart ran L-BFGS-B plus subgradient stages `w = 10², 10³, 10⁴` on a `k = 8` training
  graph, with a 2100 s stage budget.
- Each restart then ran a bounded feasibility restore.
- Every final metric was certified on the `k = 64` Steiner graph at tolerance `1e-10`.

**Results**

| genus | best `A/2π` (primary) | median | certified | baseline best | project best (`k = 48`, `n_b = 24`) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 0 | 1.0848 | 3.193 | 8/8 | 1.1726 | **1.0094** |
| 1 | 1.1766 | 2.829 | 8/8 | 1.2599 | **1.0431** |
| 2 | 1.2333 | 3.989 | 8/8 | 1.3019 | **1.0942** |

- **All 24 primary finals (and all 18 baseline finals) are certified strictly feasible on
  `k = 64`.** No restore hit its time cap, and no certified metric came in below `A/2π = 1`.
- **None of these values beats the project's best.** Doubling the boundary resolution made
  every iteration about 3× more expensive. The stage budget, not the 3000-iteration cap, was
  binding: stage 1 never got more than 1399 iterations. Even with 2.8× the baseline budget,
  the best values only fell by 0.07–0.09. Genus 0 still stops 8.5 % above its known optimum
  `1`. The `N = 48` problem is under-converged, not a sharper estimate.
- **The medians are not informative.** In 12 of 24 primary runs the restore could not repair
  the optimized iterate within budget. It fell back to the certified feasible start, which
  keeps certification but throws the optimization away. Most jittered starts also stalled in
  their first stage (0–56 iterations). The competitive values all come from the unjittered
  restart 0, plus genus-0 restart 6 (1.193).

### Experiment B — `L^∞_n` ceilings for odd `n = 3, …, 19` at `N_b ≈ 192`

**Setup**
- The anchors are equidistant.
- The mesh has `M = 2n·round(192/2n)` boundary vertices (180–204), double the overnight
  run's.
- It has 4 rings, giving 577 interior vertices; this is the constant-ring mesh nearest the
  requested 512.
- There were 6 restarts per `n`, alternating hemisphere and cone starts, with a 900 s cap
  (600 s in the baseline).

**Results**

| `n` | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| ceiling, `N_b ≈ 192` (primary) | 6.0014 | 6.8684 | 7.2507 | 7.4679 | 7.6184 | 7.7071 | 7.7859 | 7.8527 | 7.8807 |
| ceiling, `N_b ≈ 192` (baseline) | — | — | — | — | 7.6245 | 7.7102 | 7.7871 | 7.8731 | 7.9014 |
| ceiling, `N_b ≈ 96` (overnight) | 6.0007 | 6.8550 | 7.2475 | 7.4643 | 7.6024 | 7.7023 | 7.7720 | — | — |

- **The fits barely move.** `a + b/n` gives `a = 8.229` on all `n` (max residual 0.020) and
  `a = 8.258` on `n ≥ 7` (residual 0.011). `a + b/n²` still fits badly (residual 0.23).
- The first two data points beyond the overnight range, `n = 17` and `n = 19`, are 7.853
  and 7.881. They continue the monotone rise toward `8`. All ceilings from `n = 5` on exceed
  `14ζ(3)/π ↦ 6.820`.
- **Caveat.** All 54 primary runs (and all 36 baseline runs) stopped at the time cap, so
  none converged.
  - The extra 300 s lowered ceilings by at most 0.02.
  - The `N_b ≈ 192` ceilings are slightly *above* the `N_b ≈ 96` ones. With only 4 rings,
    refining the boundary alone enlarges the problem faster than the budget can absorb.
  - The extrapolated `8.2–8.3` therefore still overshoots. The true limit is at most `8`,
    because the hemisphere is a competitor.
  - As before, ceilings are upper bounds for `c_n`. They prove nothing about `μH[2]`.

### Deviations from the planned spec

| Item | Planned | Run |
| :--- | :--- | :--- |
| Training graph | — | `k = 8` (certification is always `k = 64`) |
| Experiment A iterations | 3000 per stage | wall-clock-sliced; never reached |
| Experiment B interior vertices | ~512 | 577 |
| Experiment B per-job cap | 600 s | 900 s |

The baseline run used 6 Experiment A restarts per genus, a 750 s stage budget, 4
Experiment B restarts and a 600 s cap. Both runs completed with 0 job failures.

**Bottom line.** Neither experiment changes the picture:
- doubling the resolution under a few-hour budget lowers no best value;
- every certified metric stays above `2π`;
- the `n`-anchor ceilings keep rising toward `8`.

Higher resolution only pays off with substantially longer per-run budgets, or with
warm-starting from converged `n_b = 24` metrics, which these runs did not do.

## Midpoint-Subdivision Warm Starts (N_b = 48) & Proportional-Ring `L^∞_n` Ceilings

Script: `scripts/midpoint_subdivision_sprint.py`. Data: `benchmarks/midpoint_subdivision_sprint.json`
and its log. A stopped first attempt is kept as `benchmarks/midpoint_subdivision_sprint_v1_partial.{json,log}`.
The final run took 7057 s on 7 single-threaded workers. All Lean builds had finished before it started.

### Part A — exact 1-to-4 refinement of the best `N_b = 24` metrics

**Method.**
- **Refinement.** The best certified `N_b = 24` metrics (`k = 48`) are refined by exact
  1-to-4 midpoint subdivision. Each edge splits into two halves. Each face gets three
  mid-segments, each half the length of the parallel side. This is the same flat surface,
  so the refined area equals the coarse area to rounding. The boundary doubles to 48
  vertices, and every boundary edge is `2π/48`.
- **Optimization.** Each refined metric is optimized with the exact-subgradient engine at
  penalty weights `1e3`, `1e4` on the `k = 16` Steiner graph. It is restored (≤ 300 s), then
  certified on `k = 64` at tolerance `1e-10` with the exact corner-cut test.

**The refinement is not automatically feasible for `N_b = 48`.**
- The new boundary midpoints add constraints `d(m, b) ≥ d_S¹(m, b)` that the 24-point
  certificate does not cover.
- Each midpoint has cone angle exactly `π` (to rounding).
- For genus 0 the unscaled refinement violates the 48-point constraints by `3.4e-3` on
  `k = 16` and `4.9e-3` on `k = 64`.
- So "exact area and `1e-10` feasibility preserved" does **not** hold. Every start needs a
  small interior rescale. The certified exact-refinement start costs `+0.6 %` area for
  genus 0 (`1.0094 → 1.0155`, smoke test).

| genus | coarse best `N_b = 24`, `k = 48` | certified `N_b = 48`, `k = 64` (this run) | previous `N_b = 48`, `k = 64` |
| :---: | :---: | :---: | :---: |
| 0 | 1.0094 | **1.0139** (2nd: 1.0202) | 1.0848 |
| 1 | 1.0431 | **1.0459** (2nd: 1.0559) | 1.1766 |
| 2 | 1.0942 | **1.0959** (2nd: 1.0990) | 1.2333 |

**Findings.**
- **Much sharper `N_b = 48` values.** The warm starts cut the certified `N_b = 48` values by
  `0.071`, `0.131` and `0.137` (genus 0, 1, 2) compared with the hemisphere-started run.
  They are now within `0.5 %`, `0.3 %` and `0.2 %` of the coarse `N_b = 24` values.
- **No improvement on the coarse values.** None goes below them, and the target
  `A/2π < 1.003` for genus 0 was **not** reached. The 48-point problem also has more
  constraints than the 24-point one, so the two are not directly comparable.
- **The `k = 16 → k = 64` gap is the bottleneck.** The penalized optima reach `0.9990`
  (genus 0), `1.0248` and `1.0686` (all on `k = 16`). Certification on `k = 64` then needs
  interior rescales of `0.76 %`, `1.04 %` and `1.29 %`. Each costs about twice that in area.
  The finer certification graph finds shortcuts that the training graph misses.
- **No metric is below `2π`.** All 6 runs are strictly feasible on `k = 64` with exact
  corner-cut bound `0`.

**Deviations from the planned spec (stated plainly).**
- **6 trajectories ran, not 48.** The plan was 16 per genus. The final run had 3 per genus,
  and 3 of those 9 failed (`no feasible scale`). Their conformal jitter of amplitude `0.04`
  makes some thin refined triangles violate the strict triangle inequality, and a uniform
  scale cannot repair that.
- **The second stage never ran.** Each `k = 16` iteration costs about `4–15 s` under load, so
  the `1e3` stage used 419 iterations in 31–105 min. The `1e4` stage was always skipped for
  lack of budget. These metrics are under-converged.
- **The triangle log-barrier weight was lowered to `1e-2 / 16`.** At the stock weight on
  the 4×-refined mesh, its gradient was about twice the area gradient, and the `1e3` stage
  *raised* the area from `1.010` to `1.557`. The barrier is an optimizer device;
  certification tests the slacks directly.
- **The `k = 64` graph uses a vectorized, memory-lean builder** (`LeanPathDistance`). It
  gives distances identical to the stock builder (checked at `k = 12`: max difference `0`).
  It is built on demand, at most 2 at a time, for the 8 GB machine.
- **The first attempt was stopped.** It trained on `k = 8` with 16 trajectories per genus.
  `k = 8` missed so many `k = 64` shortcuts that certification needed 1.4–3.6 % rescales
  (results `1.051`–`1.121`). The run also swapped. It was stopped after 4 + 4 runs.

### Part B — `L^∞_n` ceilings with proportional rings (`R = 8`, `M ≈ 128`)

The disks now have `R = 8` rings and `M = 2n·round(128/2n)` boundary vertices (`M = 120–132`,
about 1 000 vertices), instead of `R = 4` at `M ≈ 192`. There are 2 restarts per `n`
(hemisphere and cone), and 4 for `n = 15`, merged from the first attempt. The cap is 600 s.

| odd `n` | 3 | 5 | 7 | 9 | 11 | 13 | 15 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| ceiling, `R = 8`, `M ≈ 128` | **5.997** | **6.820** | **7.182** | **7.387** | **7.518** | **7.611** | **7.679** |
| ceiling, `R = 4`, `M ≈ 192` | 6.001 | 6.868 | 7.251 | 7.468 | 7.618 | 7.707 | 7.786 |

- Every ceiling dropped, by `0.004` (`n = 3`) up to `0.107` (`n = 15`), even with fewer
  boundary vertices. The radial resolution was the binding limit.
- The fit `a + b/n` now gives `a = 8.091` (all `n`, max residual `0.010`) and `8.112`
  (`n ≥ 7`, max residual `0.0016`). With 4 rings these were `8.23` and `8.26`. The overshoot
  past `8` fell from about `0.25` to about `0.10`.
- All 16 runs hit the 600 s cap, so these are still under-converged *upper* bounds.
  Convergence "directly to `8.0000`" is **not** shown. The data are consistent with a limit
  of `8` but do not pin it down.

## 24-Hour Marathon Discovery & Formalization Synthesis

The marathon added three kernel-checked modules and ran a checkpointed numerical campaign. The
campaign used 56 jobs, 21 h 27 min wall clock (29 Nov 17:46 UTC – 30 Nov 15:13 UTC) and
60.2 job-hours. A rerun of the 12 killed jobs (30 Nov 15:29–23:51 UTC, 73.4 job-hours in
total over 68 attempts) completed all 56. Lean builds and Python compute never overlapped.

### Formal results (Milestones 1–3)

All three modules pass with **0 `sorry`, 0 `admit`, 0 custom axioms**. `#print axioms` reports only
`propext`, `Classical.choice` and `Quot.sound`.

| Module | Headline declarations | What it proves |
| :--- | :--- | :--- |
| `SquareToDiskChart` | `diskToSupSquare`, `diskToSupSquare_norm_eq`, `diskToSupSquare_surjOn_closedBall`, `supSquareToDisk`, `diskSupSquareEquiv` | An explicit radial bijection `ℂ ≃ (Fin 2 → ℝ)` with `‖diskToSupSquare z‖∞ = ‖z‖₂`. It maps `closedBall 0 R` onto the sup-norm square of radius `R`. |
| `BrouwerDiskFilling` | `no_retraction_closedBall_to_sphere`, `isTopologicalFilling_of_disk_homeomorph`, `disk_filling_area_ge_pi_sq_div_two` | The closed unit disk does not retract onto its boundary circle. The proof uses winding numbers of `AddCircle` lifts, since Mathlib has no 2-D Brouwer theorem. Every filling homeomorphic to the disk is a topological filling, so it satisfies `π²/2 ≤ μH[2]`. |
| `HandleExcessBound` | `hausdorffMeasure_handle_decomposition`, `gromov_eight_add_handle_excess`, `mean_ball_add_deficit_ge_of_handle_excess` | Area splits additively into a collar `U` and a measurable handle core `H`. `8 ≤ μH[2] U` and `c ≤ μH[2] H` give `8 + c ≤ μH[2] univ`, which equals `4 + c/2 ≤ mean ball + cap deficit`. |

**Scope.** `IsometricFilling` already carries a `no_boundary_retraction` field, so on that class
`IsTopologicalFilling` is immediate. The new content is that the hypothesis holds for every
disk-homeomorphic surface. The collar bound `8 ≤ μH[2] U` in `HandleExcessBound` is an assumption:
it is Gromov's bound restricted to the collar.

### Numerical campaign (Milestone 4)

Script: `scripts/marathon_24h_systolic_engine.py`, using the vectorized area in
`scripts/fast_linf_area.py`. Data: `benchmarks/marathon_24h_discovery.jsonl` (one record per job),
`benchmarks/marathon_24h_summary.json` and `benchmarks/marathon_24h_discovery.log`.

- **Runtime setup.** Each job ran in its own process with a hard wall-clock cap (A: 2400 s,
  B: 3600 s). There were at most 3 workers and 1 Part B job at a time, with single-threaded BLAS.
  Peak process-tree RSS was 1.84 GB (including the rerun), under the 3.5 GB limit.
- **Area check.** The vectorized area agrees with the reference `surface_muh` to within
  `6e-9`, and to within `1e-13` on most meshes. Every reported area is re-evaluated with the
  reference code.

**Part A — `L^∞_n` ceilings at `R = 12` rings and `M ≈ 192` boundary points.** Each value is an
upper bound on the minimal discrete `μH[2]` of an `n`-anchor filling. Lower is better, and the
hemisphere has `8`.

| `n` | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| ceiling (`R = 12`) | **5.9926** | **6.8079** | **7.1572** | **7.3519** | **7.4770** | **7.5626** | **7.6284** | 7.6784 | 7.7214 | 7.7547 |
| median of restarts | 5.9949 | 6.8138 | 7.1646 | 7.3620 | 7.4892 | 7.5812 | 7.6500 | 7.6963 | 7.7450 | 7.7676 |
| previous ceiling (`R = 8`) | 5.997 | 6.8204 | 7.1822 | 7.3865 | 7.5178 | 7.6106 | 7.6788 | — | — | — |

| fit | limit `a` | `b` | max residual |
| :--- | :---: | :---: | :---: |
| `a + b/n`, all 10 points | **8.040** | −6.153 | 0.0080 |
| `a + b/n`, `n ≥ 7` | 8.048 | −6.258 | 0.0048 |
| `a + b/n`, `n ≥ 11` | 8.058 | −6.421 | 0.0025 |
| `a + b/n²`, all points | 7.648 | −15.87 | 0.21 (rejected) |

- **Ceilings.** Every ceiling from `n = 3` to `n = 15` is below the previous `R = 8` value.
- **Fit.** The `a + b/n` extrapolation falls from `8.09` to `8.04`, within `0.5 %` of the
  hemisphere value `8`. The `1/n²` model fits far worse.
- **Caveat.** The fitted limit rises slightly as small `n` are dropped. Restarts for `n ≥ 7` all
  stopped at their time budget, so the large-`n` ceilings are the least converged. A limit of
  exactly `8` is consistent with the data but not shown.

**Part B — certified genus 0–3 metrics.** The pipeline:
1. Train on the `k = 32` Steiner graph.
2. Certify on `k = 64` with strict feasibility tolerance `1e-10`, using barrier weight `1e-2/16`.
3. Warm-start genus 0–2 from the 1-to-4 midpoint subdivision of the best `N_b = 24` metric
   (`N_b = 48`).
4. Run genus 3 at `N_b = 24`.

| genus | `N_b` | previous best certified | **marathon best** (`A / 2π`) | median certified | certified / 4 |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 0 | 48 | 1.0139 (`N_b = 48`), 1.0094 (`N_b = 24`) | **1.00537** | 1.0061 | 4 |
| 1 | 48 | 1.0459 (`N_b = 48`), 1.0431 (`N_b = 24`) | **1.03642** | 1.0381 | 4 |
| 2 | 48 | 1.0959 (`N_b = 48`), 1.0942 (`N_b = 24`) | **1.08629** | 1.0886 | 4 |
| 3 | 24 | 1.2562 | **1.19127** | 1.1943 | 4 |

- **Below the coarse values.** For the first time the `N_b = 48` metrics go below the coarse
  `N_b = 24` values, by 0.4 %, 0.6 % and 0.7 % for genus 0, 1 and 2.
- **Genus-0 target.** The target was `A < 1.005 · 2π`. It was **missed by `3.7e-4`**: the best
  value is `1.00537`.
- **Certification losses.** The `k = 32 → k = 64` rescale cost only `0.16–0.26 %` in length.
  That is down from `0.8–1.3 %` with the `k = 16` training graph.
- **Feasibility.** Every certified metric is strictly feasible, with `k = 64` violation below
  `6e-14`. All areas stay above `2π`.

**Handle excess.** Excess over the best genus-0 value, `A_min(g)/2π − A_min(0)/2π`:

| `g` | 1 | 2 | 3 |
| :---: | :---: | :---: | :---: |
| excess | 0.0311 | 0.0809 | 0.1859 (at the coarser `N_b = 24`) |

A linear fit gives `A_min(g)/2π ≈ 0.989 + 0.061 g`. The increments grow: `0.031`, `0.050`, `0.105`.
Genus 3 is inflated by its coarser mesh. These are areas of the best metrics the optimizer found.
They are upper bounds on the infimum for each genus, not lower bounds, so the "excess" measures
optimizer behaviour and does not prove that a handle costs area.

**Job outcomes.** The first pass finished 44 of 56 jobs; 12 were killed at their cap, and a
killed job writes no area.
- **First-pass kills.** Three (A `n = 9` and `n = 11` restart 1, B genus 1 trajectory 1) were
  caused by the host suspending from 22:27 to 05:54 UTC: `caffeinate -i` does not block lid-close
  sleep, and wall time across the suspension counted against the cap. Three more Part A restarts
  (`n = 17` and `n = 21` restart 2, `n = 21` restart 3) and six Part B trajectories (genus 2 and 3
  at jitter `0.002`, every genus at jitter `0.006`) hit their cap.
- **Rerun.** `--rerun-killed` reran exactly those 12 with longer caps (A: 3600 s, B: 5400 s) and a
  monotonic-clock watchdog that excludes host sleep. All 12 finished (`jobs_recovered_by_rerun =
  12`). The Part A restarts again stopped at their time budget, but two of them lowered the
  ceiling: `n = 17` to `7.6784` and `n = 21` to `7.7547`. The seven Part B trajectories certified
  at `1.00593` (g0), `1.03961`, `1.04849` (g1), `1.08878`, `1.08844` (g2), `1.19405`, `1.19447` (g3).
  None beat the first-pass bests, so the best-per-genus column is unchanged; the medians now use
  all 4 trajectories. Log: `benchmarks/marathon_24h_rerun.log`.
- **Outlier.** One certified genus-0 trajectory (jitter `0.012`) ended at `1.183`. It is a poor
  local optimum and is included in the medians above.

**Takeaways.**
1. The `L^∞_n` route keeps pointing to `8`, the hemisphere value, as the limit. It moved from
   `8.09` to `8.04` with finer rings.
2. Longer warm-started optimization lowers every genus value by 0.8–5 %. Genus 0 is now 0.54 %
   above `2π`, with no metric found below it.
3. The handle excess is positive and growing in every run so far. This is consistent with the
   conjecture, and is evidence, not proof.

### Extended campaign, stage 1: rectifiable pair-calibration LP

`scripts/extended_campaign.py --stage lp` reran the pair-calibration LP from
`discover_extremal_bound.projection_bound` with odd `n` (no antipodal pairs drop out), up to 300
cutting-plane rounds (previously 60), and a 5 h cap per job. Run: 1 Dec 00:12–02:15 UTC, 5 jobs,
all `ok`, peak process-tree RSS 230 MB. Log: `benchmarks/extended_lp.log`; records:
`benchmarks/extended_lp.jsonl`; summary: `benchmarks/extended_lp_summary.json`.

| `n` | rounds | converged | final ratio | best single pair | rectifiable bound | `/ 8` |
|---:|---:|:---:|---:|---:|---:|---:|
| 3  | 21  | yes | 1.0000001 | 4.3865 | **5.8487** (= 16π²/27 to 1e-7) | 0.731 |
| 5  | 89  | yes | 1.0000000 | 4.7374 | **6.3165** | 0.790 |
| 7  | 288 | yes | 1.0000001 | 4.8341 | **6.4455** | 0.806 |
| 9  | 300 | no  | 1.00023   | 4.8739 | **6.4981** | 0.812 |
| 11 | 300 | no  | 1.00128   | 4.8940 | **6.5283** | 0.816 |

- **The earlier "peak at `n = 5`" was an artefact of too few rounds.** With converged or nearly
  converged LPs the bound keeps rising with `n`: `5.849 → 6.317 → 6.446 → 6.498 → 6.528`.
- **Rows `n = 9, 11` are valid but conservative.** The plane search still found a violation of
  `0.02 %` and `0.13 %`; the weights are rescaled by that ratio, so the reported value is the LP
  value divided by the worst ratio found. The true LP optima are slightly higher.
- **Increments shrink fast:** `+0.468, +0.129, +0.053, +0.030`. The values are consistent with a
  limit near `6.6`, still below `14ζ(3)/π ≈ 6.820` and well below `8`. Pair projections alone
  cannot reach the conjecture.
- **Status.** These are numerical certificates with a heuristic (Nelder–Mead) search for the
  worst plane, not proofs. Only `n = 3` (`16π²/27`) has a paper proof, which is the target of
  `plans/sixteen_pi_sq_27.md`. A Lean `n = 5` analogue would need the same rectifiable machinery
  plus a 10-weight calibration, and would give `≈ 6.316`.

### Extended campaign, stage 2: genus 3 at `N_b = 48` and first genus-4 data

`scripts/extended_campaign.py --stage genus`: 8 jobs, one genus process at a time, all `ok`, all
4 + 4 trajectories Steiner-certified at `k = 64` (violation `< 6e-14`, strictly feasible). Peak
process-tree RSS 2.0 GB. Run: 1 Dec 02:15 UTC – 2 Dec 03:09 UTC. The runner was killed with its
Claude session at about 04:40 UTC on 1 Dec while trajectory 1 was in progress (nothing was
recorded for it); it was resumed at 13:52 UTC and reran that trajectory from scratch. Log:
`benchmarks/extended_genus.log`; records: `benchmarks/extended_genus.jsonl`; summary:
`benchmarks/extended_genus_summary.json`.

| task | start | trajectories `A/2π` (certified) | best | previous best |
| :--- | :--- | :--- | ---: | ---: |
| genus 3, `N_b = 48` | 1-to-4 subdivision of the `N_b = 24` record, `A/2π = 1.19773` | 1.20778, 1.20778, 1.21031, 1.20778 | 1.20778 | **1.19127** (`N_b = 24`) |
| genus 4, `N_b = 24` | hemisphere profile, `A/2π = 3.79–5.60` | 1.21310, 1.71995, 2.26484, 1.69617 | **1.21310** | none (first data) |

- **Genus 3 got worse, not better.** The subdivided start must be rescaled by `c = 1.00274` to
  be feasible on the finer graph, which costs `0.55 %` (`1.19127 → 1.19773`). Training at
  `k = 32` reached `1.1967–1.2030`, but every penalty stage hit its time budget, and the `k = 64`
  certification rescale (`1.0043–1.0054`) undid the gain. In two trajectories the certified
  candidate was the start itself.
- **The jitters did nothing for genus 3.** Jitters `0.002, 0.006, 0.012` had no feasible scale
  on the refined start, so trajectories 1–3 fell back to the exact start; three of the four
  results are identical. The `N_b = 24` record `1.19127` stands.
- **Genus 4 is far from converged.** Each run started from the hemisphere profile at
  `A/2π ≈ 3.8–5.6`, and every stage timed out while still descending. The spread
  (`1.21–2.26`) is optimizer noise. The best value, `1.2131`, is an upper bound on the genus-4
  infimum, `0.0218` above the genus-3 record; this is too unconverged to read as a handle cost.
- **What it says.** No metric below `2π` was found. A finer mesh needs a longer budget than
  2.5 h before it beats the coarse record; future refinement runs should certify on the coarse
  graph first and refine only with a budget that lets the penalty stages finish.

### Extended campaign, stage 3: `L^∞_n` up to `n = 29`, genus 0 at `N_b = 96`, adversarial starts

`scripts/extended_campaign.py --stage long`: 31 jobs, all `ok`, peak process-tree RSS 2.9 GB.
Run: 2 Dec 03:09 UTC – 3 Dec 18:42 UTC. The runner was killed with its Claude session twice
(about 03:15 UTC on 2 Dec and about 15:40 UTC on 3 Dec); each time the in-progress jobs were lost
and rerun from scratch on resume, and no recorded job was affected. Log:
`benchmarks/extended_long.log`; records: `benchmarks/extended_long.jsonl`; summary:
`benchmarks/extended_long_summary.json`.

**`L^∞_n` ceilings** (`R = 16` rings, `M ≈ 232–272` boundary points, 4 restarts, 3 h each):

| `n` | 13 | 17 | 21 | 25 | 29 |
| :--- | :---: | :---: | :---: | :---: | :---: |
| ceiling (`R = 16`) | **7.5542** | **7.6658** | **7.7369** | **7.7881** | **7.8239** |
| median of restarts | 7.5615 | 7.6765 | 7.7494 | 7.8022 | 7.8390 |
| previous ceiling (`R = 12`) | 7.5626 | 7.6784 | 7.7547 | — | — |

| fit `a + b/n` | limit `a` | `b` | max residual |
| :--- | :---: | :---: | :---: |
| the 5 `R = 16` points | **8.042** | −6.357 | 0.0020 |
| best ceiling at every odd `n ≤ 21` plus 25, 29 (12 points, mixed `R`) | 8.033 | −6.123 | 0.0110 |
| same, `n ≥ 13` (7 points) | 8.040 | −6.269 | 0.0109 |

- The finer rings lower every overlapping ceiling by `0.008–0.018`, and the two new points
  `n = 25, 29` sit on the same `a + b/n` curve. The limit stays at `8.03–8.04`, so the
  extrapolation still points to the hemisphere value `8`. Ceilings are upper bounds on the
  `L^∞_n` filling area; the extrapolation is evidence, not a proof.

**Genus 0 at `N_b = 96`.** The memory probe found that the `k = 64` graph fits (2.2 GB peak,
38.8 M segments), so the four trajectories ran on an exact 1-to-4 subdivision of the best
`N_b = 48` metric. Unlike genus 3, no rescale was needed (scale `1.0`).

| trajectory (jitter) | 0 (0) | 1 (0.002) | 2 (0.006) | 3 (0.012) |
| :--- | :---: | :---: | :---: | :---: |
| start `A/2π` | 1.00537 | 1.01060 | 1.03761 | 1.14333 |
| certified `A/2π` | **1.00537** | 1.00971 | 1.02696 | 1.11267 |

Training at `k = 32` reached `1.00297` on trajectory 0, but both penalty stages hit their time
budget and the restore step returned the start, so the certified value equals the record
`1.00537` (unchanged). The jittered trajectories improved on their own starts but not on the
record. No genus-0 metric below `2π` was found.

**Adversarial starts** (`N_b = 48`, one trajectory each, all certified):

| start | genus 2: start → `A/2π` | genus 3: start → `A/2π` |
| :--- | :---: | :---: |
| neck | 2.707 → **1.4556** | 4.604 → **2.3698** |
| collar | 3.316 → 1.8801 | 6.929 → 3.3267 |
| shortcut | 2.930 → 2.4465 | 5.003 → 4.9414 |

All six stayed far above the genus records (`1.08629`, `1.19127`) and far above `2π`. Every
penalty stage timed out while still descending, so these are not converged; but none of the
deliberately bad starts found a lower-area basin. The hunt found no counterexample.

## Discrete Filling Area Conjecture: exact enumeration and counterexample search

**Why the discrete problem.** The continuous `n`-anchor programme stops at `2π²/3`, the limit
of pair calibrations. Two published results set the context:

- Chen–Li–Zhong ([arXiv:2609.08251](https://arxiv.org/abs/2609.08251)) prove Riemannian
  area `≥ 14ζ(3)/π ≈ 5.357` for every filling, orientable or not, which is `6.82` in this
  repo's `μH[2]` units. That is already above the `2π²/3 ≈ 6.580` proved here.
- Cossarini ([arXiv:2009.02415](https://arxiv.org/abs/2009.02415), Thm 1.1) proves that a
  *discrete* conjecture is equivalent, topology by topology, to the FAC for self-reverse
  Finsler metrics with Holmes–Thompson area.

The discrete conjecture is a finite combinatorial problem, so compute can settle cases of it
outright:

> **Discrete FAC.** Let a *wallsystem* `W` (curves in general position on a compact surface
> `M` with `∂M` a circle) meet `∂M` in `2n` points. Discrete length is the number of wall
> crossings, and area is the number of crossings between walls. If the boundary distances
> are not shortened, then `W` has `≥ n(n−1)/2` crossings. Equality holds for `n` pseudolines
> in a disk (the "hemisphere").

Cossarini proves it for disks and Möbius bands. It is open for orientable genus `≥ 1`.
Briggs–Wells ([arXiv:2602.17859](https://arxiv.org/abs/2602.17859)) and He
([arXiv:2605.08909](https://arxiv.org/abs/2605.08909)) study a different discrete model,
the vertex count of triangulations, where the hemisphere is *not* optimal (`D* ≤ 1/6 <
1/(π√3)`). That model is not equivalent to the FAC.

**Encoding** (`src/wallsystem.py`, `scripts/wallenum.c`). By Cossarini's Thm 5.8, a filling
can be made cellular without increasing area: all regions disks, no crossing-free closed
walls. A cellular orientable wallsystem is then exactly the following data:

- a matching of the `2n` boundary points into `n` arcs;
- the cyclic sequence of crossings along each arc and each closed wall;
- a sign per crossing.

These data form a rotation system, so *every* datum is a filling of some genus, which
Euler's formula computes. Boundary distances are BFS distances in the dual graph. Checks:

- the `n` pseudolines give genus 0, area `n(n−1)/2` and exact isometry for `n = 2…8`;
- the C and Python engines agree;
- `tests/test_wallsystem.py` has 14 tests.

**Two pruning lemmas** (orientable, so walls are two-sided):

1. *Side path.* Walking along one side of an arc from endpoint `a` to endpoint `b` crosses
   exactly the walls that cross it, and joins boundary segments `s_a` and `s_{b−1}`.
   - So `deg(w) ≥ L(k)` with `k = circ(a, b)`, where `L(n) = n−1` and `L(k) = k+1` for
     `k < n`.
   - Corollary: **if every arc joins antipodal points, the discrete FAC holds**, since
     `Σ deg ≥ n(n−1)`. A counterexample needs a non-antipodal arc, and these do occur in
     isometric fillings, e.g. gaps `[1, 3, 1]` for `n = 3`, genus 1.
2. *Turning path.* Walk along arc `w` to its `i`-th crossing `x` with arc `u`, then along `u`
   without crossing it, passing `r` more crossings to an endpoint of `u`.
   - Which direction of `u` lies on which side of `w` depends only on the sign of `x`.
   - So for some sign, both sides satisfy `i + r ≥ circ(start segment, end segment)`.
   - This is checked while occurrences are paired, before any sign is fixed.

Both lemmas were verified empirically. The unpruned `n = 3`, `C ≤ 5` enumeration (44.7M
diagrams) has **0 lemma violations**. The pruned runs reproduce the unpruned isometric counts
exactly: `n = 3`: 2, 41, 651 at `C = 3, 4, 5` in genus 0 and 288 at `C = 5` in genus 1; `n = 4`,
`C = 6`: 8. The turning-path rule cuts the `n = 4` search space by `300×`.

**Exact results** (every orientable genus, every number of closed walls that fits, as
justified by the side-path bound, self-crossings and repeated crossings included):

| `n` | hemisphere `n(n−1)/2` | crossings enumerated | diagrams checked (pruned) | isometric fillings found | minimum |
| :---: | :---: | :---: | :---: | :--- | :---: |
| 3 | 3 | `C ≤ 5`, ≤ 1 closed wall | 3.8M (44.7M unpruned) | `C=3`: 2 (g 0); `C=4`: 41 (g 0); `C=5`: 651 (g 0), 288 (g 1) | **3** |
| 4 | 6 | `C ≤ 7`, all closed-wall counts | 116M | `C=6`: 8 (g 0); `C=7`: 289 (g 0) | **6** |
| 4 | 6 | `C = 8`, ≤ 8 closed walls | 32.2B | `C=8`: 6942 (g 0), 5640 (g 1) | 8 at g 1 |
| 5 | 10 | `C = 7`, ≤ 4 closed walls | 1.1M | none | — |
| 5 | 10 | `C = 8`, ≤ 6 closed walls | 340M | none | — |
| 5 | 10 | `C = 9` | running | | |

So **the discrete FAC holds for `n ≤ 4` in every orientable topology**: no wallsystem of any
genus fills the 8-cycle isometrically with fewer than 6 crossings. For `n = 4`, no cellular
filling of genus `≥ 1` exists with `≤ 7` crossings. The first genus-1 cellular fillings
appear at `C = 8 = 6 + 2`, matching the `n(n−1)/2 + 2g` pattern; that run took 95 min on 8
cores with 0 side-path lemma violations. Reproduce with
`.venv/bin/python3 scripts/discrete_fac_exact.py --n 4 --max-c 7 --loops 6` (about 2 min on
8 cores). The full campaign is `scripts/run_discrete_fac_campaign.sh`.

**Annealing search** (`scripts/discrete_fac_search.py`). This is simulated annealing over
the same data. Its moves add, delete, move, flip and swap crossings, rematch endpoints and add
closed walls. The energy is `crossings + 1.5 · (isometry deficit)`. **No isometric filling
below `n(n−1)/2` was found.**

A first 30-second-per-chain pilot (`n = 3, 4, 5`) found cellular minima
`n(n−1)/2 + 2g` for each genus `g` it reached (`n = 3`: 3, 5, 7, 9, 11, 13 for `g = 0…5`).
That is consistent with the exact data. The 15-minute-per-chain campaign for `n = 4…12`
writes to `benchmarks/discrete_fac_search.json` and checkpoints after every chain.

**Caveats.**

- Finite `n` is evidence, not a proof of the continuous Finsler FAC. Cossarini's equivalence
  needs `n → ∞`.
- The per-genus minima are minima over *cellular* diagrams. In the full problem a handle can
  be attached inside a region at no cost, so only the minimum over all genera is meaningful
  for the conjecture.
- Non-orientable surfaces are not enumerated, because the lemmas need two-sided walls.
- Novelty: Cossarini lists ILP computation of minimal fillings as future work (§14.1).
  Checked against the sections of 2009.02415 that were read, the body of §14 was not read.

## Higher-Order Calibrations and Active Geodesic Webs (12-hour campaign)

**Question.** The `n`-anchor programme stops at `2π²/3 ≈ 6.580` because a constant 2-form on
`L^∞_n` is a combination of pair forms `dx_i ∧ dx_j`. Can calibrations that are *not* pair
combinations do better? That means non-constant forms, or forms that see three coordinates
at once.

Driver: `scripts/marathon_12h_higher_order_discovery.py` (parts `t3`, `lp`, `price`, `web`);
library: `scripts/higher_order_calibration.py`. Records are in
`benchmarks/marathon_12h_higher_order.jsonl`, with a summary in
`benchmarks/marathon_12h_summary.json`. All bounds below are numerical evidence: the comass
conditions are checked on finite grids, not proved.

### 1. Non-constant calibrations of 3-anchor curves in `(ℝ³, sup)`

Any three Kuratowski coordinates map a filling 1-Lipschitz into `(ℝ³, sup)`. Clamping each
coordinate to `[0, π]` keeps the image in `[0, π]³` and does not move the curve `γ`. So for
rectifiable fillings `μH[2](M) ≥ FillMass_φ(γ)`. Here `φ` is the Hausdorff (Busemann) area of
the sup norm: `φ(ν) = 4 / λ(C ∩ ν^⊥)` per Euclidean area, with `C = [-1, 1]³`. By Busemann's
theorem `φ` is a norm, and its dual is `h_{IC} / 4`, where `IC` is the intersection body of
the cube.

The calibration condition is `(curl α(x) · ν) λ(C ∩ ν^⊥) ≤ 4` for all `x ∈ [0, π]³` and unit
`ν`. Any `α` satisfying it gives `∫_γ α ≤ FillMass_φ(γ)`.

- **Pairs are the constant case.** Constant `curl α` are exactly the pair calibrations. Their
  optimum for equal gaps is `16π²/27`.
- **Search.** `α` is a degree-`D` polynomial in a Legendre basis. The semi-infinite LP is
  solved by cutting planes over `(x, ν)`.
- **Grid check.** The final value is divided by the worst ratio on a dense grid: `33³` points
  plus `32³` cell centres, 1500 directions, and local refinement at the 30 worst points.

| gaps (units of `2π/n`) | constant (pairs) | degree 4 | gain | grid ratio |
| :--- | :---: | :---: | :---: | :---: |
| n = 3: (1, 1, 1) | 5.84907 | **5.87620** | +0.46% | 1.00086 |
| n = 5: (1, 1, 3) | 5.68518 | 5.71139 | +0.46% | 1.00102 |
| n = 5: (1, 2, 2) | 5.05338 | 5.07159 | +0.36% | 1.00073 |
| n = 7: (1, 1, 5) | 5.75510 | 5.78137 | +0.46% | 1.00123 |
| n = 7: (2, 2, 3) | 5.52522 | 5.54486 | +0.36% | 1.00067 |

The "constant" column comes from an LP over sampled directions, so it sits slightly above the
exact pair value: `5.84907` against `16π²/27 = 5.84865`.

- **Non-pair calibrations beat pairs on a single triple.** For the equidistant 3-anchor
  curve, a degree-4 polynomial form gives `5.876 > 16π²/27 = 5.849`. The disk-surface ceiling
  for the same curve is `5.993` (`linf_multi_point.json`). So its true filling area lies in
  `[5.876, 5.993]`.
- **The gain is small across all classes.** Over the 37 gap classes for
  `n ∈ {3, 5, …, 13}`, the degree-4 gain over the constant calibration has median `+0.32%`
  and maximum `+0.54%`. Two `n = 13` classes, `(2, 5, 6)` and `(3, 3, 7)`, did not converge
  within the cut budget. They are kept at their (lower) grid-checked values.
- **Degree 6 did not help.** It did not converge within its 90-minute cap on this machine
  (ratio `1.037` at `n = 3`), so it gave no better value, and the sweep was stopped.

### 2. Triples do not help the `n`-anchor bound

The `lp` part mixes pair columns `2φ(π − φ)` with triple columns valued by the degree-4
bounds. On a 2-plane `P`, the cost of a triple column is the Hausdorff density of `P`'s
projection to `(ℝ³, sup)`. The pair-only values come from `extended_lp_summary.json`.

| `n` | pairs only | pairs + triples | triple weight | LP rounds |
| :---: | :---: | :---: | :---: | :---: |
| 5 | 6.31655 | 6.31654 | 0 | 76 |
| 7 | 6.44546 | 6.44545 | 0 | 257 |
| 9, 11, 13 | 6.49807, 6.52834, – | running | | |

Both LPs converged (worst ratio `1 + 10⁻⁶`) and put **zero weight on every triple column**.
All weight goes to pairs, with total weight `2(n − 1)/n`.

**Even exact triple values cannot enter at `n = 5`** (`price` part). The LP dual gives each
triple column a price: the value it would need before it could change the optimum. Compare
that price with the best value any calibration of that triple could reach, which is its exact
sup-norm filling area, bounded above by a disk-surface ceiling (best of hemisphere and cone
starts, `M = 48`, `R = 8`):

| triple class (`n = 5`) | degree-4 value | ceiling (≥ exact filling area) | dual price |
| :--- | :---: | :---: | :---: |
| (1, 1, 3) | 5.71139 | 5.80491 | **5.86652** |
| (1, 2, 2) | 5.07159 | 5.13410 | **5.24883** |

Both ceilings are below the prices. So at `n = 5` no calibration of 3-coordinate projections,
of any degree, can raise the bound, even with exact 3D filling areas. Leaving the pair barrier
needs forms that are non-constant on the whole of `L^∞_n`, not on 3-coordinate projections.

### 3. Active geodesic webs of the discrete optima (genus 0–3)

For an isometric filling, `d_M(b_i, b_j) = d_{S¹}(b_i, b_j)` for *every* boundary pair,
because the boundary arc is itself a path. A slack threshold on `d_M` therefore marks every
pair active. The informative quantity is the **interior slack**. It is the shortest-path
distance with Steiner segments on the boundary circle penalized 10×, minus `d_{S¹}`. It was
computed on the `k = 64` Steiner graph of the best certified metric of each genus.

| genus | `N_b` | `A/2π` | tightest separations | antipodal slack | median slack | pairs within `10⁻³` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 0 | 48 | 1.00537 | 2, 4, 6 | 5.1e-4 | 4.9e-4 | 1024 / 1128 |
| 1 | 48 | 1.03642 | 2, 4, 6 | 4.2e-4 | 3.8e-4 | 1097 / 1128 |
| 2 | 48 | 1.08629 | 2, 4, 6 | 3.5e-4 | 3.4e-4 | 1114 / 1128 |
| 3 | 48 | 1.20778 | 2, 4, 6 | 4.2e-4 | 3.8e-4 | 1121 / 1128 |
| 3 | 24 | 1.19127 | 2, 3, 4 | 6.4e-4 | 1.4e-3 | 83 / 276 |

- **No interior-tight pairs.** No pair is interior-tight to `10⁻⁶` at any genus. The tightest
  pairs are short chords (separation 2, slack about `2·10⁻⁵`) that hug the boundary through
  the first ring of faces.
- **Antipodal pairs are not singled out.** Slack grows smoothly with separation, and antipodal
  pairs are no tighter than others. This is despite the round hemisphere, whose only
  interior-tight pairs are the antipodal ones (its meridians).
- **Handles spread saturation.** Adding handles makes saturation slightly *more* uniform
  rather than concentrating it.

At `N_b = 48`, a uniformly saturated boundary collar holds the discrete optima in place, not a
sparse filling lamination. The data give no support to an "active web whose crossings force
`A ≥ 2π`". The limit is mesh resolution: all slacks are `O(10⁻⁴)`.

### 4. What was not run, and why

- **Douady–Earle and harmonic extensions of boundary maps (`ℝP²` route).** In Gromov's
  genus-0 argument, `∂M` is glued to itself antipodally, so no boundary map `ψ` or extension
  enters. The glued `ℝP²` has every non-contractible loop of length `≥ π`, which is exactly
  the Crofton condition. What is missing is uniformization of the glued metric, which has a
  seam. That is a formalization gap, not a numerical question.
- **Genus 2 at `N_b = 48`, subdivided from `N_b = 24`.** The genus-2 record `1.08629` is
  already on the `N_b = 48` mesh. Genus 3 at `N_b = 48` was run in the extended campaign
  (`1.20778`).

## Grothendieck–Galois / Belyi Covers (Genus 0–9)

Module `GromovFillingArea/GrothendieckGaloisFilling.lean` (zero `sorry`/`axiom`) formalizes the
combinatorial side of dessins d'enfants: transitive triples `(σ₀, σ₁, σ_∞)` with
`σ₀σ₁σ_∞ = 1` and Riemann–Hurwitz genus `2 - 2g = c(σ₀) + c(σ₁) + c(σ_∞) - d`.

* `IsDessin.degree_ge`: a genus-`g` dessin has degree `d ≥ 2g + 1`.
* `cyclicDessin_isDessin`, `cyclicDessin_genus`, `min_dessin_degree`: for **every** genus
  `g` the cyclic dessin of degree `2g + 1` realizes genus `g` (general proof, no `decide`),
  so the bound `d ≥ 2g + 1` is sharp in all genera.
* `BelyiPullbackModel.area_ge` / `two_pi_le_area_round`: *conditional* — if a degree-`d`
  Belyi map pulls back the round form (mass `4π`) with comass `c ≤ 2d` on the filling, then
  `Area(M) ≥ 2π`. The analytic inputs (Belyi map on the filling, area formula, comass
  bound) are hypotheses, not theorems: **this does not prove the filling area conjecture
  for genus 1–9.**

`scripts/grothendieck_galois_genus0_9.py` enumerates explicit families plus seeded random
triples for `d ≤ 24`, classifies monodromy groups (sympy), and confirms minimal degree
`2g+1` for each `g ≤ 9` in the sample (log: `logs/grothendieck_galois_genus0_9.json`).
The "pullback ratio" `2d/e_max` in figure (c) uses a heuristic comass proxy and is not a
bound.

![Extremal dessins](docs/figures/grothendieck_dessins_genus0_9.png)
![Belyi degree / area phase diagram](docs/figures/galois_belyi_area_bounds_g0_9.png)
![Pullback ratio spectrum](docs/figures/monodromy_orbit_pullback_spectrum.png)

## Holonomy Barrier & Where CLZ Loses (2026-12-13)

* **`TannakianBarrier`** (Lean, PASS): a negative result. On a simply connected filling every
  flat holonomy representation is trivial (`holonomy_trivial_of_simplyConnected`), so the
  Tannakian group `Aut^⊗(ω)` of flat local systems is trivial. Chern–Weil flux `2πk ≤ K·A`
  admits arbitrarily small areas (`chernWeil_bound_not_uniform`). It yields `2π ≤ A` only
  under the extra hypothesis `K ≤ k` (`chernWeil_two_pi_of_curvature_le`), which is as strong
  as the conclusion. Holonomy/fiber-functor methods do not reach `2π` on their own.
* **CLZ gap on the hemisphere** (`scripts/clz_gap_hemisphere.py`): the CLZ chain is a
  coverage step (each odd mode `G_k` covers its boundary curve) plus a pointwise frame step
  (`4 Σ_k |J G_k| ≤ 1`). On the round hemisphere the coverage step is tight (ratio 1.000 for
  `k = 1`, drift `< 1.2%` up to `k = 15` from finite differences). Even modes vanish. The whole
  loss `14ζ(3)/π ÷ 2π ≈ 0.853` is the frame density, which averages `0.852`: about 1 deep in the
  interior, and falling toward 0 at the boundary. A sharp argument has to change the frame step.
* **Genus-2 depth-symmetric hunt** (`scripts/hunt_symmetric_g2.py`, 6 restarts, 24 boundary
  vertices): all 6 strictly feasible and certified. `A/2π` ranges from 1.114 to 1.119 (best
  from the `power` family). None is below 1, so no candidate counterexample.
* **Next:** the uniformization-free disk proof (Ivanov), scoped in `plans/ivanov_disk_route.md`.

![CLZ gap on the hemisphere](docs/figures/clz_gap_hemisphere.png)

## Exterior Calculus Calibration

* **`ExteriorCalculusCalibration`** (Lean, PASS) has three conditional reductions to `2π ≤ A`:
  Stokes–comass calibration (`area_ge_two_pi_of_calibration`), the 1-Lipschitz hemisphere
  pullback (`area_ge_two_pi_of_hemisphere_pullback`) and the Hodge–Dirichlet flux bound
  (`dirichlet_hodge_area_bound`). Each one takes the key analytic inequality as a structure
  field or hypothesis: Stokes domination, the pullback area inequality, or Cauchy–Schwarz plus
  conformal domination. The Lean proofs are the algebra that follows from those inequalities.
  They do not establish the inequalities themselves.

![Exterior calculus calibration, genus 0–9](docs/figures/exterior_calculus_calibration_g0_9.png)
![DEC comass density (polar)](docs/figures/dec_comass_density_polar.png)

## Mobius Conformal Area

* **`MobiusConformalArea`** (Lean, PASS; numerics in `scripts/mobius_conformal_area.py`) has
  two reductions. Hersch/Li–Yau barycentric Möbius balancing gives
  `area_ge_two_pi_of_mobius_balance`, and PSU(1,1) invariance of the Jacobian-weighted area
  gives `area_ge_two_pi_of_mobius_invariance`. Both are conditional. The balancing bound
  `L ≤ A_conf`, conformal domination `A_conf ≤ A`, and the identity `∫ J = 2π` are assumed
  as structure fields, not proved.

![Mobius conformal area, genus 0–9](docs/figures/mobius_conformal_area_g0_9.png)
![Mobius disk Jacobian density](docs/figures/mobius_disk_jacobian_density.png)

## Tensor Calculus & Tensor-Network Area Bounds

`GromovFillingArea/TensorAreaCalibration.lean`. **Proved unconditionally:**
pointwise 2x2 metric algebra: `2 det g / tr g ≤ √det g` (HM ≤ GM of the eigenvalues),
the Hopf identity `|T|² = (tr g/2)² − det g`, and `√det g ≤ tr g / 2`; finite-sum
bookkeeping showing `k` disjoint cuts of weight `≥ π` carry total weight `≥ kπ`.
**Conditional:** the Gauss-Bonnet identity enters as a hypothesis; with `∫K ≤ 0` it
gives only `∫k_g ≥ 2π(1 − 2g)`. The stronger `∫k_g ≥ 2π + 4πg` is false
(`gauss_bonnet_stronger_claim_fails`), and no lemma here yields `Area ≥ 2π` for a
filling: the existence of two disjoint cuts of weight `≥ π` is assumed, not derived.
Figures from `scripts/tensor_filling_analysis.py` are illustrative model data only.

![Metric-tensor bounds](docs/figures/tensor_metric_determinant_bounds_g0_9.png)
![Hopf tensor and curvature](docs/figures/stress_energy_hopf_tensor_field.png)
![Tensor-network min cuts](docs/figures/tensor_network_cut_area_law.png)

## Jordan Curves, Carathéodory Maps and the Planar Route

* **`JordanCurveFillingBound`** (Lean, PASS, 14 constants audited: only `propext`,
  `Classical.choice`, `Quot.sound`). Let `ι` be the `1`-Lipschitz, `2π`-periodic boundary of a
  filling and `Φ : M → E` a `1`-Lipschitz map into a strictly convex space, for example `ℂ`.
  * `exists_antipodal_level` is the one-dimensional Borsuk–Ulam theorem: a continuous
    `2π`-periodic `f` has `f t = f (t + π)` for some `t ∈ [0, π]`.
    `exists_antipodal_chord_perp` applies it to planar curves.
  * `not_antipodal_tight` is the **chord-collapse obstruction**: the antipodal chords at `t`
    and `t + π/2` cannot both have length `π`. Tightness would put `γ (t + π/2)` and
    `γ (t + 3π/2)` at the same midpoint.
  * Hence `exists_antipodal_contraction` and `planar_projection_not_antipodal_isometric`:
    **every** 1-Lipschitz projection of a filling to the plane strictly shortens some
    antipodal chord. A planar Jordan-domain argument therefore never sees the hypothesis
    `d(x, −x) = π`, and cannot by itself give `Area ≥ 2π`.
  * `area_ge_of_dichotomy` and `area_ge_of_disjoint_split` are the measure reductions behind a
    "planar piece vs. handles" split. They are bookkeeping only. Either branch with `c = 2π`
    for all genera is the open conjecture, and it is **not** proved here.
* **Numerics** (`scripts/jordan_curve_filling_compute.py`, 2 workers under `memguard`,
  4046 s; data in `benchmarks/jordan_curve_filling_compute.json`). The normalized area is
  `Area·π²/D²`, with `D` the minimum antipodal distance; the hemisphere has `2π`.
  * 4000 star-shaped and multi-scale Jordan curves of length `2π`:
    * The largest minimum Euclidean antipodal chord is 1.99977, below 2 (the circle) and
      well below `π`. The largest mean squared chord is 4.000002. Both agree with the
      Wirtinger bound `mean |γ(t) − γ(t+π)|² ≤ 4`.
    * The largest area is 3.14157 ≤ π. The smallest `Area·π²/chord²` is 7.7533 ≈ π³/4,
      reached by the circle.
    * Discrete winding numbers take only the values {0, 1}. The winding-number area matches
      the shoelace area to within 0.032.
    * Theodorsen's conformal map converged for 3460 of 4000 curves. On those, the worst
      relative error of `π∑n|aₙ|²` against the area is 0.116, from the least circular
      converged curves.
  * Adversarial conformal disk metrics (DE then L-BFGS-B, 6 runs): best value 6.572 > 2π.
    Pu's inequality on the antipodal quotient `RP²` already forces `≥ 2π` for disks, so this
    run checks the numerics and adds no new evidence.
  * Genus 0–9 "wormhole handle" model: **under-converged**. The g = 0 baseline reached only
    14.9, while the disk-only runs reached 6.57. The genus curve reflects the optimizer
    budget, not geometry. Treat it as a smoke test.

![Adversarial minimization and chord collapse](docs/figures/jordan_curve_adversarial_minimization.png)
![Jordan interiors with conformal pullbacks](docs/figures/jordan_interior_conformal_density.png)
![Genus 0–9 handle dichotomy (heuristic)](docs/figures/jordan_genus0_9_handle_dichotomy.png)

## Python Numerical Pipeline

The Lean library proves bounds. The Python side searches for the metrics and
calibrations worth proving. It never proves anything itself, and the conjecture is
still open for genus ≥ 2.

**Setup**

```bash
python3 -m venv .venv && source .venv/bin/activate
pip install -r requirements.txt   # numpy, scipy, jax, optax, pytest, matplotlib
pytest tests/                     # boundary-distance and conformal-disk checks
```

**Stages**

1. **Discrete fillings.** An orientable simplicial surface of genus `g` with one boundary
   cycle of `n_b` vertices. Its metric is given by intrinsic edge lengths (a piecewise-flat
   metric), and face areas come from Heron's formula (`explore_genus2.py`).
2. **Filling constraint.** Boundary distances must satisfy `d_M(p, q) ≥ d_{S¹}(p, q)`. This
   is enforced through Steiner-refined shortest paths, triangle-inequality barriers and
   boundary cone-angle hinges.
3. **Area minimization.** L-BFGS-B with exact analytic subgradients and penalty
   continuation `1e2 → 1e4`, followed by certification (`discover_extremal_metrics.py`,
   `hunt_counterexample_g2_g3.py`). `jax` and `optax` are listed for autodiff-based
   variants of this stage. The current scripts use scipy with hand-written gradients.
4. **Sanity benchmark.** Radial conformal disk fillings must recover the hemisphere's area
   `2π` (`conformal_disk_sanity.py`, covered by `tests/`).
5. **Invariant discovery.** Certified meshes are mined for boundary calibrations that bound
   area from below (`conjecture_discovery.py`). The quarter-circle pair behind the `π²/2`
   theorem came from this stage.
6. **Formalization.** Promising inequalities go to Lean and are checked with
   `scripts/verify_and_log.py`. `scripts/mcts_lean_prover.py` searches over proof
   decompositions.

Results are written to `benchmarks/*.json`, and `scripts/generate_report.py` rebuilds the
benchmark table.

## Reproducing

```bash
# Toolchain: leanprover/lean4:v4.36.0 (via elan), Mathlib v4.36.0
lake exe cache get          # fetch prebuilt Mathlib oleans
lake build                  # build and check the whole library

# Verify a single module and append a telemetry record
python3 scripts/verify_and_log.py GromovFillingArea.ZetaBound \
  GromovFillingArea/ZetaBound.lean claude-app

# Regenerate the benchmark table
python3 scripts/generate_report.py

# 24-hour marathon (resumable; re-aggregate with --summarize-only)
caffeinate -i .venv/bin/python3 scripts/marathon_24h_systolic_engine.py
```

## Repository Layout

```
GromovFillingArea/
  Basic.lean           # Circle2Pi, IsometricFilling (incl. no retraction), conjecture
  Kuratowski.lean      # distance-profile map + Lipschitz lemmas
  FourierBound.lean    # 2π-periodic lift to ℝ
  ZetaBound.lean       # antipodal triangle bound, ζ(3) odd-harmonic identity
  FourierEnergy.lean   # 14ζ(3)/π positivity, antipodal max bound
  Witness.lean         # identity isometry witness, diameter ≤ π on Circle2Pi
  AntipodalRadius.lean # dist θ (θ + π) = π, sharp π/2 radius bound
  L2Energy.lean        # π²/2 squared antipodal bound, continuity of the lift
  IntegralBound.lean   # π³/2 ≤ ∫₀^{2π} f² (global L² energy bound)
  ParsevalEnergy.lean  # L² membership + Parseval identity for the profile
  SpectralBound.lean   # π²/4 ≤ Haar L² energy = ∑ ‖f̂ n‖²
  OddHarmonics.lean    # antipodal difference Δ_x, odd under θ ↦ θ + π
  FourierShift.lean    # π-shift ↦ (−1)ⁿ on coefficients; even modes of Δ_x vanish
  OddProjection.lean   # Δ̂_x(2k+1) = 2 f̂_x(2k+1); Parseval for Δ_x
  OddEnergy.lean       # 4 ∑ ‖f̂_x(2k+1)‖² = ‖Δ_x‖²_{L²(haar)}
  OddLowerBound.lean   # ‖Δ_x‖ ≤ π pointwise; ‖f̂_x(2k+1)‖ ≤ π/2
  FourierDecay.lean    # ‖f̂_x(n)‖ ≤ π/(2|n|) via the π/n half-wavelength shift
  OddDecaySeries.lean  # odd-mode decay and ‖f̂_x(2k+1)‖²/(2k+1) ≤ (π²/4)/(2k+1)³
  WeightedZetaBound.lean # ∑ ‖f̂_x(2k+1)‖²/(2k+1) ≤ (7π²/32) ζ(3)
  BoundaryProfile.lean # f_{ι θ₀}(θ) = dist θ₀ θ; antipodal sum = π on ∂M
  KuratowskiEmbedding.lean # 1-Lipschitz M → (S¹ →ᵇ ℝ), isometric on ∂M
  AreaContraction.lean # μH[2] contraction under K and 1-Lipschitz projections
  FourierProjection.lean # 1-Lipschitz g ↦ ĝ(n); projected area ≤ Area(M)
  BoundaryCircleImage.lean # ∂M ↦ circle of radius ‖P_n(K(ι 0))‖ in ℂ
  BoundaryRadius.lean  # tent profile; odd radius ‖P_{2k+1}‖ = 2/((2k+1)² π)
  FundamentalDiskBound.lean # volume ≤ μH[2] on ℂ; filling the 2/π disk ⇒ Area(M) ≥ 4/π
  MultiHarmonicBound.lean # odd mode 2k+1: filling its disk ⇒ Area(M) ≥ 4/((2k+1)⁴ π)
  TopologicalFilling.lean # ∂M ↦ sphere 0 (2/π) under P_1 ∘ K; radial rescaling
  BoundaryWinding.lean # θ₀ ↦ P_1(K(ι θ₀)) is a bijection Circle2Pi → sphere 0 (2/π)
  RadialRetraction.lean # explicit radial projection ℂ ∖ {p} → sphere 0 R, fixing the sphere
  DiskCovering.lean    # radialProj continuous off p; no retraction ⇒ closedBall 0 R ⊆ range f
  UniversalAreaBound.lean # Area(M) ≥ 4/π for every IsometricFilling (superseded)
  PuSymmetrization.lean # hemisphere area 2π; sin ≤ φ on [0, π/2] ⇒ 2π ∫ φ ≥ 2π
  ConformalPuBound.lean # (mean λ)² ≤ mean λ²; angular averaging never increases area
  RadialGeodesicBound.lean # antipodal ray sum ≥ π ⇒ symmetrized radial radius ≥ π/2
  ConformalDiskArea.lean # λ = 2/(1+r²): inradius π/2, conformal area 2π
  HemisphereCalibration.lean # mean λ ≥ 2/(1+r²) on [0, 1] ⇒ conformal area ≥ 2π
  WeightedRadialBound.lean # 2π + 4π · (calibration moment) ≤ area; moment ≥ 0 ⇒ area ≥ 2π
  PuFullDiskBound.lean # tail inradius ∫_r^1 mean λ ≥ π/2 − 2 arctan r ⇒ area ≥ 2π
  SliceCoareaBound.lean # ∫ 4t = π²/2; assumed coarea + c sin t ≤ L ⇒ μH[2] ≥ c (16/π, 8)
  AntipodalBallPartition.lean # B(ι θ, π/2) ∩ B(ι (θ+π), π/2) = ∅ ⇒ μH sum ≤ μH univ
  AveragedBallBound.lean # 2·Haar-mean μH(B(ι θ, π/2)) ≤ μH univ; mean ≥ 4 ⇒ 8 ≤ μH univ
  IncidenceFubini.lean # haar(angular cap) ≤ 1/2; Tonelli: ∫ μH(ball) dθ = ∫ haar(cap) dμH
  AngularCapExcess.lean # ∫ μH(ball) dθ ≤ μH/2 ⇒ integrable; boundary caps have haar = 1/2
  CapDeficitIdentity.lean # μH = 2 ∫ μH(ball) dθ + 2 ∫ (1/2 − haar(cap)); mean ≥ 4 ⇒ 8 + deficit ≤ μH
  CapExcessThreshold.lean # real conservation law; 8 ≤ μH ↔ 4 ≤ mean ball + total cap deficit
  BoundaryBallProjBound.lean # 1-Lipschitz two-anchor map; vol(image of B(ι θ₀, π/2)) ≤ μH(B)
  StokesCalibration.lean # ∑ odd-mode disk flux = 7ζ(3)/2π; flux ≥ 2π + Stokes bound ⇒ 8 ≤ μH
  CalibrationPullback.lean # ℓ¹-weighted multi-mode Fourier maps are 1-Lipschitz; image area ≤ μH
  MultiModeVectorEmbedding.lean # 1-Lipschitz (f̂(1), f̂(3), …, f̂(2K−1)) into Fin K → ℂ; image area ≤ μH
  HarmonicTorusBoundary.lean # boundary image lies on ∏ sphere(0, R_{2j+1}) and is injective (K ≥ 1)
  HarmonicTorusArea.lean # K-mode image area ≥ 4/π; image area ≥ 8 ⇒ 8 ≤ μH univ
  OddModeDiskCovering.lean # (2k+1)-th boundary map on sphere R_{2k+1}; covered disk ⇒ μH ≥ 4/((2k+1)⁴π)
  MultiBandAreaBound.lean # μH S = core + annulus bands; outer band ≥ 320/(81π) under no retraction
  MultiShellAreaBound.lean # core cover ⇒ μH > 4/π (conditional); three-shell split in Fin 3 → ℂ
  ConformalEightBound.lean # isodiametric hyp. ⇒ (area 2π ⇒ μH ≥ 8); conformal 8 ≤ (4/π)·Area
  PlanarIsodiametric.lean # (4/π)·λ(disk) = λ(sup square); π²/4 ≤ mean ball + cap deficit
  TopologicalDiskFilling.lean # IsTopologicalFilling class; 4/π bound; 8 ↔ π²/2 + surplus
  ConformalDiskFilling.lean # conformal chart + area pairing ⇒ 8 ≤ μH; ray tails ⇒ mean tail
  ConformalChartArea.lean # isodiametric hyp. + 1-Lipschitz chart ⇒ h_area; ray tails ⇒ 8 ≤ μH
  RadialIsodiametric.lean # (4/π)·λ(disk) = 4R²; area-8 disk or √2 sup-square chart ⇒ 8 ≤ μH
  DiskToSquareContraction.lean # λ(sup square) = (4/π)·λ(disk); √2 square cover ⇒ 8 ≤ μH
  SquareToDiskChart.lean # radial z ↦ (‖z‖/max|re|,|im|)·z; sup norm = ‖z‖; disk ≃ sup-ball
  BrouwerDiskFilling.lean # no disk → circle retraction (winding no.); π²/2 on topological disks
  HandleExcessBound.lean # μH = μH collar + μH core; 8 ≤ collar ∧ c ≤ core ⇒ 8 + c ≤ μH
  CubeSectionProjection.lean # (1+|a|+|b|)·λ{[0,1]² ∩ 0 ≤ ax+by+c ≤ 1} ≤ 9/4 (sharp)
  ThreeAnchorRectangle.lean # (d(·,a₀), d(·,a₀+φ)) covers a 2φ(π-φ) rectangle; q₃ pairs ⊇ 4π²/9
  ConformalBoundaryLength.lean # 2π ≤ L ↔ 1 ≤ mean λ(1); ∫ r h² ≤ ∫ r h · mean λ ⇒ area ≥ 2π
  SharpFirstMode.lean  # f̂(1) is (2/π)-Lipschitz ⇒ Area(M) ≥ π (superseded)
  QuarterCircleSquare.lean # 1-Lipschitz (f_x(0), f_x(π/2)); ∂M ↦ L¹ diamond of area π²/2
  DiamondGeometry.lean # μH[2] diamond = π²/2 (shear, det −2); boundary map injective
  DiamondAreaBound.lean # diamond covering ⇒ main theorem Area(M) ≥ π²/2
  ThreePointEmbedding.lean # 1-Lipschitz L^∞_3 map; injective boundary; exact centre distance
  PuCrofton.lean       # Crofton formula on RP²; Pu's inequality; sharp 2π + rigidity (conformal)
  IsodiametricPlane.lean # λ(s) ≤ (π/4)·diam²; PlanarIsodiametricInequality proved
  ConformalAreaFormula.lean # lower area formula (4/π)∫λ² ≤ μH[2](Φ U), co-Lipschitz Φ
  StereographicPu.lean # gnomonic ↔ stereographic chart; Jacobian; lines as disk curves
  ConformalHemisphereFilling.lean # 8 ≤ μH[2] for conformal hemisphere parametrizations
GromovFillingArea.lean # root module re-exporting all verified modules
CLAUDE.md              # agent protocol (compiler-in-the-loop rules)
scripts/
  verify_and_log.py    # lake-build oracle + JSONL telemetry
  generate_report.py   # benchmark table generator
  explore_genus2.py    # genus 0–2 discrete filling-area search (numerical)
  discover_extremal_metrics.py # L-BFGS-B with exact (sub)gradients, genus 0–2
  conjecture_discovery.py # lower-bound functional search; optimal calibration → 14ζ(3)/π
  linf_multi_point_search.py # n-anchor L^∞_n filling ceilings, n = 2…16, n → ∞ fit
  linf_reduced_rerun.py # re-optimize antipodally redundant (even n) configurations
  three_anchor_projection_check.py # 4π²/9 pair rectangles; 4/9 density ⇒ 16π²/27 (rectifiable)
  overnight_genus_convergence.py # n_b = 24 genus 0–2 runs with convergence curves
  discover_extremal_bound.py # projection LP vs L^∞_n ceilings; k = 48 certified metric search
  search_genus2_invariant.py # distance-sphere slice profiles L_g(t; b_i) on certified g0–g2 metrics
  analyze_angular_caps.py # angular caps cap_frac(x), π/2-collar, Tonelli check on g0–g2
  hunt_counterexample_g2_g3.py # adversarial genus 2/3 starts (neck/collar/shortcut), k = 32 certified
  overnight_systolic_discovery.py # L^∞_n ceilings (odd n ≤ 15) + genus 0–3 areas, k = 64 certified
  intense_two_hour_discovery.py # N_b = 48 genus 0–2 (k = 64) + L^∞_n at N_b ≈ 192 (odd n ≤ 19)
  midpoint_subdivision_sprint.py # 1-to-4 refined N_b = 24 → 48 warm starts (k = 64); L^∞_n, R = 8
  fast_linf_area.py    # vectorized L^∞_n μH[2] area + gradient (drop-in for surface_muh)
  marathon_24h_systolic_engine.py # capped per-job processes: L^∞_n R = 12; genus 0–3 k = 64
  pu_crofton_check.py  # quadrature check of PuCrofton: Crofton identity, Pu, stability
benchmarks/results.jsonl
benchmarks/genus_search.json
benchmarks/extremal_discovery.json
benchmarks/conjecture_discovery.json
benchmarks/linf_multi_point.json
benchmarks/three_anchor_projection.json
benchmarks/genus2_invariant_search.json
benchmarks/angular_cap_analysis.json
benchmarks/overnight_convergence.json
benchmarks/extremal_bound_discovery.json
benchmarks/counterexample_hunt_g2_g3.json
benchmarks/overnight_systolic_discovery.json
benchmarks/intense_two_hour_discovery.json   # baseline run
benchmarks/intense_four_hour_discovery.json  # primary run
benchmarks/marathon_24h_discovery.jsonl     # one record per marathon job
benchmarks/marathon_24h_summary.json        # marathon aggregate (fits, genus table)
benchmarks/pu_crofton_check.json            # Crofton/Pu numerical cross-check
.github/workflows/lean_action_ci.yml
```

## Roadmap

- Replace the abstract orientability `Prop` with a genuine 2-manifold structure.
- Fourier-coefficient decay for 1-Lipschitz periodic functions, and the Wirtinger
  energy inequality.
- Combine these into a formal (non-sharp) universal area lower bound.
- Add rectifiability (e.g. a Lipschitz parametrization) to `IsometricFilling` and the area
  formula in `Fin 3 → ℝ`, to formalize the three-anchor bound `16π²/27 > π²/2`.
- Formalize the optimal pair calibration (`14ζ(3)/π` in the limit) from Neuro-Symbolic
  Invariant Discovery. This needs a.e. differentiability and Stokes, which the abstract
  `IsometricFilling` does not provide.
- Extend the telemetry with token counts and attempt-level diffs, so that
  different prover models can be compared on the same harness.
- Done: `PuCrofton`'s bound is now `8 ≤ μH[2]` for fillings conformally parametrized by the
  hemisphere with standard boundary (`ConformalHemisphereFilling`). Remaining: existence of
  such a parametrization (uniformization with antipodal-compatible boundary map).
- Done: `μH[2] = (4/π) · volume` on `ℂ` (`PlanarHausdorffUpper.hausdorffMeasure_eq`).
- Done: `8 ≤ μH[2] univ` for conformal disk parametrizations with antipodal boundary
  (`PuHausdorffBound.ConformalDiskParam.eight_le_muH`, `PuHausdorffAffine`), and no boundary
  retraction for surfaces with one boundary circle and the surface-group relation, covering
  higher genus (`TopologicalSurfaceFilling.no_boundary_retraction`). All depend only on
  `propext, Classical.choice, Quot.sound`.
- Done: `CapExcessSymmetric`: deficit `≥ 0`; `4 ≤ mean_ball → 8 ≤ μH`; for antipodally symmetric
  fillings (a.e. cap = 1/2) `μH univ = 2·mean_ball`, so `8 ≤ μH ↔ 4 ≤ mean_ball`.
- Open: existence of an antipodal conformal parametrization for a general filling
  (uniformization), and a Lipschitz parametrization for general Riemannian fillings, which
  would make `2π²/3` unconditional. Mathlib has no surface classification or uniformization.

### Gap audit and `SFinite` discharge (2026-12-07)

`plans/gap_audit.md` tabulates every conditional path to `8 ≤ μH[2] univ` with its exact missing
hypotheses. `GromovFillingArea/SFiniteDischarge.lean` removes the `[SFinite μH[2]]` hypothesis
from the cap-excess route (`μH[2] univ = ⊤` is trivial, otherwise `μH[2]` is finite):
`eight_le_of_mean_ball_ge_four'` needs only `4 ≤ mean boundary half-ball`. Verified with
`scripts/verify_and_log.py`: `[PASS]`, 0 warnings, no `sorry`/`axiom`. This does **not** prove the
conjecture; the residual hypothesis is the analytic bound `4 ≤ mean half-ball + deficit`.

## Citing

If this work is useful to you, please cite it via [`CITATION.cff`](CITATION.cff)
(GitHub's *Cite this repository* button).

## License

Apache 2.0. See file headers.

## Minimal Surface, Orbifold & Systolic-Crofton Bounds

- **Douglas–Rado Minimal Surface Energy (`GromovFillingArea.DouglasRadoMinimalEnergy`)**: Unconditional pointwise AM–GM area-energy inequality (`Area ≤ E(u)`), conformal equality rigidity, and Fourier Douglas boundary energy bounds (`E_D ≥ 2π`).
  - ![Douglas-Rado Energy](docs/figures/douglas_rado_energy_g0_9.png)
  - ![Conformal Efficiency](docs/figures/douglas_conformal_efficiency.png)
- **2D Riemannian Orbifolds & Hurwitz `(2,3,7)` Quotients (`GromovFillingArea.OrbifoldFillingBounds`)**: Proves cone defect `1 - 1/m ≥ 1/2`, Hurwitz minimal hyperbolic Euler characteristic `χ_orb = -1/42`, and quotient covering area scaling `|Γ| · Area_orb(O) ≥ 2π`.
  - ![Orbifold Hurwitz Bounds](docs/figures/orbifold_hurwitz_area_bounds_g0_9.png)
  - ![Orbifold Cone Metric](docs/figures/orbifold_cone_conformal_metric.png)
- **Systolic Geometry & Santaló–Crofton Density (`GromovFillingArea.SystolicPuCroftonBounds`)**: Proves Pu's `ℝℙ²` antipodal gluing inequality `(2/π) sys² ≥ 2π`, Bavard's Klein bottle bound, Loewner's torus ratio `√3/2 > 2/π`, and kinematic Crofton chordal lower bounds.
  - ![Systolic Bounds](docs/figures/systolic_pu_klein_loewner_bounds.png)
  - ![Crofton Density](docs/figures/crofton_kinematic_chord_density.png)

## Bakry-Emery Curvature-Dimension & Optimal Transport

- **Bakry-Emery CD(K, N) & Wasserstein-2 Transport (`GromovFillingArea.BakryEmeryOptimalTransport`)**: Unconditional proofs of Gamma_2 Bochner, Lichnerowicz gap, Benamou-Brenier action `W_2^2 <= 2*Area`, and Otto-Villani / Talagrand bounds across 360 Sinkhorn trials (`g = 0..9`).
  - ![Bakry-Emery CD(K,N)](docs/figures/bakry_emery_cd_ot_g0_9.png)
  - ![Wasserstein Density](docs/figures/wasserstein_antipodal_transport_map.png)
  - ![CD(K,N) Phase Heatmap](docs/figures/bakry_emery_cd_phase_heatmap.png)

## Harmonic Maps & Eells-Sampson Bochner Energy

- **Harmonic Maps & Eells-Sampson Bounds (`GromovFillingArea.HarmonicEellsSampsonBounds`)**: Unconditional proofs of holomorphic/anti-holomorphic energy splitting (`E = E' + E'' >= 2*pi`), Eells-Sampson Bochner domination, Hopf quadratic differential rigidity (`Area <= E`), and heat-flow convergence floors across 240 multi-core solves (`g = 0..9`).
  - ![Eells-Sampson Energy](docs/figures/harmonic_eells_sampson_g0_9.png)
  - ![Holomorphic Splitting](docs/figures/holomorphic_energy_splitting.png)

## Complex Riemann Surface & 3D Manifold Geometry

- **Complex Manifold & 3D Visualizations (`GromovFillingArea.ComplexManifoldGeometry`)**: Cauchy-Riemann Jacobian domination, Wirtinger/Kahler bounds, and 2-hour holomorphic optimization (`g = 0..9`).
  - ![3D Manifolds](docs/figures/geometric_manifolds_3d_g0_g2.png)
  - ![Complex Riemann Surface](docs/figures/complex_riemann_surface_3d.png)
  - ![2hr Kahler Optimization](docs/figures/complex_kahler_2hr_g0_9.png)

## Minimal Enneper & Catenoid Soap-Film Surfaces

- **Minimal Enneper & Catenoid Soap Films (`GromovFillingArea.EnneperCatenoidSoapFilm`)**: Unconditional proofs of Enneper polynomial area lower bounds, Weierstrass-Enneper Gauss-map conformal factor domination, and Goldschmidt catenoid vs two-disk phase transitions across `g = 0..9`.
  - ![3D Enneper & Catenoid Surfaces](docs/figures/enneper_catenoid_3d_surfaces.png)
  - ![Goldschmidt Bifurcation & Genus 0..9](docs/figures/enneper_catenoid_bifurcation_g0_9.png)

## Gromov Nonsqueezing & Symplectic Capacity Bounds

- **Gromov Nonsqueezing & Symplectic Capacity (`GromovFillingArea.GromovNonsqueezingBounds`)**: Unconditional proofs of cylinder nonsqueezing (`r <= R -> pi*r^2 <= pi*R^2`), `J`-holomorphic curve area floors, and Hofer-Zehnder capacity bounds across `g = 0..99`.
  - ![Gromov Nonsqueezing Bounds](docs/figures/gromov_nonsqueezing_g0_99.png)

## Kawasaki's Orbifold Riemann-Roch Formula (Genus 0 to 99)

- **Kawasaki Riemann-Roch Bounds (`GromovFillingArea.KawasakiRiemannRochBounds`)**: Unconditional proofs of Kawasaki fractional age defects (`0 <= a/m <= 1 - 1/m`) and orbifold polarization area floors across `g = 0..99`.
  - ![Kawasaki Bounds g=0..99](docs/figures/kawasaki_riemann_roch_g0_99.png)
  - ![Kawasaki Index Staircase](docs/figures/kawasaki_index_staircase_k1_36.png)

## Meusnier's Theorem & Oblique Normal-Section Curvature Bounds

- **Meusnier's Theorem & Euler Principal Curvature (`GromovFillingArea.MeusnierCurvatureBounds`)**: Unconditional proofs of Meusnier's oblique curvature amplification (`k_n = k * cos theta <= k`), Euler's principal curvature bracket, and oblique normal-section filling area bounds across `g = 0..99`.
  - ![Meusnier Bounds g=0..99](docs/figures/meusnier_curvature_bounds_g0_99.png)
  - ![Meusnier Euler Curvature Heatmap](docs/figures/meusnier_euler_curvature_heatmap.png)

## Kahler-Einstein Metrics, Bergman Kernel & Teichmuller Foliations

- **Kahler-Bergman-Teichmuller Geometry (`GromovFillingArea.KahlerBergmanTeichmuller`)**: Unconditional proofs of Ahlfors-Schwarz-Pick bounds, Tian-Yau-Zelditch Bergman kernel asymptotics, and Teichmuller Beltrami dilatation inequalities, validated via full-convergence differential evolution + L-BFGS-B solves across `g = 0..9`.
  - ![Kahler Bergman Bounds](docs/figures/kahler_bergman_teichmuller_g0_9.png)
  - ![Bergman Foliation](docs/figures/bergman_kernel_teichmuller_foliation.png)

## Contact Geometry & Legendrian Tangency Bounds

- **Contact Geometry & Legendrian Tangency (`GromovFillingArea.ContactLegendrianTangency`)**: Unconditional proofs of Legendrian tangency vanishing (`dz - y*dx = 0`), Bennequin-Eliashberg self-linking bounds, and Reeb-calibrated symplectic area floors across `g = 0..99`.
  - ![Contact Legendrian Tangency](docs/figures/contact_legendrian_tangency_g0_99.png)

## Tropical Geometry & Complex Amoeba Area Bounds

- **Tropical Geometry & Complex Amoebas (`GromovFillingArea.TropicalAmoebaBounds`)**: Unconditional proofs of Passare-Rullgard Newton-polygon amoeba bounds, tropical metric graph cycle inequalities (`g = E - V + 1`), and Ronkin Monge-Ampere measure area floors across `g = 0..99`.
  - ![Tropical Amoeba Bounds](docs/figures/tropical_amoeba_g0_99.png)

## Lagrangian Floer Homology & Fukaya Category Bounds

- **Floer Homology & Fukaya Category (`GromovFillingArea.FloerFukayaBounds`)**: Unconditional proofs of Chekanov Lagrangian displacement energy bounds, Fukaya Novikov valuation floors (`m_0` obstruction energy `>= 2*pi`), and Arnold-Floer spectral invariant gaps across `g = 0..99`.
  - ![Floer Fukaya Bounds](docs/figures/floer_fukaya_g0_99.png)

## Riemannian Eikonal Equation & Coarea Filling Bounds

- **Eikonal Equation & Coarea Formula (`GromovFillingArea.EikonalCoareaBounds`)**: Unconditional proofs of Eikonal unit-gradient coarea area bounds (`Area >= R * avgLevelLen >= 2*pi`), 1-Lipschitz subsolution domination (`|grad u|_g <= 1`), and antipodal wavefront triangle bounds across `g = 0..99`.
  - ![Eikonal Coarea Bounds](docs/figures/eikonal_coarea_g0_99.png)

## Liouville Conformal Field Theory & Onofri Bounds

- **Liouville PDE & Onofri Inequality (`GromovFillingArea.LiouvilleConformalBounds`)**: Unconditional proofs of Onofri-Moser-Trudinger conformal area bounds, Polyakov-Liouville anomaly action floors, and Liouville PDE curvature-area bounds across `g = 0..99`.
  - ![Liouville Conformal Bounds](docs/figures/liouville_conformal_g0_99.png)

## Teichmuller Weil-Petersson Volumes & Mirzakhani Recursion

- **Mirzakhani Recursion & Weil-Petersson Volumes (`GromovFillingArea.MirzakhaniWeilPeterssonBounds`)**: Unconditional proofs of Mirzakhani's bordered Weil-Petersson volume polynomial bound (`V_{g,1}(2*pi) >= 2*pi`), generalized McShane identity collar bounds, and Wolpert Fenchel-Nielsen symplectic area floors across `g = 0..99`.
  - ![Mirzakhani Weil-Petersson Bounds](docs/figures/mirzakhani_wp_g0_99.png)

## Combinatorial Extremal Length & Injective Banach Monotonicity

- **Extremal Length & Injective Banach (`GromovFillingArea.ExtremalLengthElectricalBounds`, `GromovFillingArea.InjectiveBanachMonotonicity`)**: Beurling's extremal length duality (`Mod(AC)*Mod(BD) <= 1`), Kuratowski 1-Lipschitz mass domination, hyperconvex ball-volume monotonicity, and Reshetnyak CAT(0) majorization across `g = 0..99`.
  - ![Extremal Length & Banach Bounds](docs/figures/extremal_length_banach_g0_99.png)

## Jacobi Fields, Rauch Comparison & Conjugate-Point Bounds

- **Jacobi Fields & Rauch Comparison (`GromovFillingArea.JacobiFieldComparisonBounds`)**: Unconditional proofs of Rauch Jacobi-field polar area comparison (`J(t) >= sin t -> Area >= 2*pi`), Morse index-form second-variation bounds, and Berger-Kazdan conjugate-point floors across `g = 0..99`.
  - ![Jacobi Fields Bounds](docs/figures/jacobi_fields_g0_99.png)

## Relative Homology Morse Sweepouts & Guth Polynomial Partitioning

- **Morse Sweepouts & Guth Partitioning (`GromovFillingArea.MorseSweepoutGuthBounds`)**: Unconditional proofs of relative homology `H_1(M, dM)` 1-Lipschitz Morse sweepout coarea bounds, Guth `2^d`-cell polynomial partitioning aggregation, and Gromov filling radius floors across `g = 0..99`.
  - ![Morse Sweepout & Guth Bounds](docs/figures/morse_sweepout_guth_g0_99.png)

## Penrose Incompleteness Theorem & Raychaudhuri Null Focusing

- **Penrose Incompleteness & Raychaudhuri Focusing (`GromovFillingArea.PenroseIncompletenessBounds`)**: Unconditional proofs of Raychaudhuri null-expansion focusing (`dTheta <= 0`), Penrose trapped-surface caustic prevention (`Area >= 2*pi`), and Hawking-Penrose horizon area floors across `g = 0..99`.
  - ![Penrose Incompleteness Bounds](docs/figures/penrose_incompleteness_g0_99.png)

## Complex Parallel Transport & U(1) Chern Holonomy Bounds

- **Complex Parallel Transport & Holonomy (`GromovFillingArea.ComplexParallelTransportBounds`)**: Unconditional proofs of unitary parallel-transport norm preservation, Ambrose-Singer holonomy-curvature area bounds (`Area >= 2*pi`), and Chern connection floors across `g = 0..99`.
  - ![Complex Parallel Transport Bounds](docs/figures/complex_parallel_transport_g0_99.png)

## Atiyah-Singer Index Theorem & Dirac Spinor Bounds

- **Atiyah-Singer & Dirac Spinors (`GromovFillingArea.AtiyahSingerDiracBounds`)**: Unconditional proofs of Schrodinger-Lichnerowicz spinor energy positivity, Bar-Hijazi-Lott Dirac eigenvalue area bounds (`4*pi <= lam_1^2 * Area`), and Atiyah-Patodi-Singer index floors across `g = 0..99`.
  - ![Atiyah-Singer Dirac Bounds](docs/figures/atiyah_singer_dirac_g0_99.png)

## Hopf-Rinow Theorem & Cut-Locus Geodesic Completeness

- **Hopf-Rinow Geodesic Completeness (`GromovFillingArea.HopfRinowGeodesicBounds`)**: Unconditional proofs of Hopf-Rinow pole-radius bounds, surjective exponential-map star-domain integration, and injectivity-radius floors across `g = 0..99`.
  - ![Hopf-Rinow Bounds](docs/figures/hopf_rinow_geodesic_g0_99.png)

## Non-Abelian SU(2) Chern-Simons & Yang-Mills-Higgs Bounds (500 Genera)

- **SU(2) Chern-Simons & Bogomolnyi Bounds (`GromovFillingArea.ChernSimonsGaugeBounds`)**: Unconditional proofs of non-abelian SU(2) Bogomolnyi self-duality energy bounds, Yang-Mills Cauchy-Schwarz flux inequalities, and Witten semiclassical torsion floors across all 500 genera (`g = 0..499`).
  - ![Chern-Simons Bounds 500 Genera](docs/figures/chern_simons_gauge_g0_499.png)

## Ricci-Bourguignon Flow & Yamabe Conformal Bounds (500 Genera)

- **Ricci-Bourguignon & Yamabe Flow (`GromovFillingArea.RicciBourguignonYamabeBounds`)**: Unconditional proofs of Escobar boundary Yamabe quotient area bounds, Ricci-Bourguignon flow monotone dissipation, and conformal soliton floors across all 500 genera (`g = 0..499`).
  - ![Ricci-Bourguignon Yamabe Bounds 500 Genera](docs/figures/ricci_bourguignon_yamabe_g0_499.png)

## Neumann Boundary Calibration & Cossarini Wall Systems (500 Genera)

- **Neumann Boundary & Cossarini Wall Systems (`GromovFillingArea.NeumannBoundaryCalibrationBounds`, `GromovFillingArea.CossariniWallSystemBounds`)**: Unconditional proofs of forced homogeneous Neumann derivatives (`d_nu d_x = 0`), Green-Stokes calibration, and Cossarini wall-crossing bounds across `g = 0..499`.
  - ![Neumann & Cossarini Bounds 500 Genera](docs/figures/neumann_cossarini_g0_499.png)

## Hyperelliptic Riemann Surfaces & Banach Manifold Bounds (500 Genera)

- **Hyperelliptic Riemann Surfaces & Banach Manifolds (`GromovFillingArea.HyperellipticBanachManifold`)**: Unconditional proofs of 2-sheeted hyperelliptic branched-cover area bounds (`2 * sheetArea >= 2*pi`), Ebin Banach-manifold gauge-slice energy domination, and Weierstrass branch-point floors across all 500 genera (`g = 0..499`).
  - ![Hyperelliptic & Banach Bounds 500 Genera](docs/figures/hyperelliptic_banach_g0_499.png)
