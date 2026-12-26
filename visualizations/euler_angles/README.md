# Euler angles against the filling area conjecture

**Outcome: no counterexample and no proof.** The conjecture stays open for genus ≥ 2. The search
did settle one thing: if the boundary loop keeps its distances in SU(2) with a left-invariant
metric, then every surface it bounds in SU(2) has area ≥ 2π, in every genus. So no counterexample
is of this kind. This is [proved in Lean](#the-theorem-in-lean), and so are a
[bound for loops with shortcuts](#the-bound-for-squashed-metrics) and the fact that every filling
[crosses gimbal lock](#gimbal-lock). All measurements are floating-point numerics.

![Open book](01_open_book.png)

[Interactive 3D viewer](viewer.html) (download and open, works offline) ·
[3D models](models) (PLY with colours, STL previews on GitHub)

![Handles pinching](handles_pinching.webp)

## Corrections to the plan

The plan was to fill the loop α ∈ [0, 2π), β = β₀, γ = 0 inside SO(3). Five points had to change.

| Plan | What holds | Check |
| :--- | :--- | :--- |
| Fill the loop inside SO(3) | **Impossible.** The loop generates H₁(SO(3); ℤ/2) = ℤ/2, and a loop that bounds any compact surface, orientable or not, is zero there | The lift to SU(2) ends at −q after one turn |
| β₀ = π/2 makes the loop a geodesic | In the round metric every β₀ does, with the circle's own distances | Error below 1e-7 at five values of β₀. For squashed metrics β₀ does matter: at π/2 the loop follows a principal axis |
| ℝP² fills the circle | ℝP² has no boundary. It is the hemisphere with antipodal rim points glued | – |
| 14ζ(3)/π is a numerical ceiling | It is a proven lower bound (≈ 5.357). This repository has 6.0289 in Lean | [`Petrie21Bound`](../../GromovFillingArea/Petrie21Bound.lean) |
| Gimbal lock blows up the descent | Not in our test: with a vertex at sin β = 0.001 it caused brief spikes of about 0.002 in area, then recovered | [figure](11_gimbal_descent.png) |

So the search runs in the double cover SU(2) = S³. There the loop closes after α = 4π. The metric
in the plan is 4 times the unit round metric; on the unit S³ the loop is a great circle of length 2π.

![SO(3) obstruction](02_so3_obstruction.png)

## What can be proved

Let g = λ₁²ω₁² + λ₂²ω₂² + λ₃²ω₃² with ωᵢ unit for the round metric and the loop along axis 1.
Scale so that λ₁ = 1.

1. **Round metric: every filling has area ≥ 2π.** Two disjoint great circles of S³ link once. So
   almost every great circle meets a surface bounded by the loop an odd number of times, hence at
   least once. Crofton's formula says area = 2π × (mean number of intersections). This holds for
   any genus, orientable or not. The repository has a Lean version for spheres of every dimension:
   [`SphericalFilling`](../../GromovFillingArea/SphericalFilling.lean).
2. **The loop is isometric in (SU(2), g) exactly when λ₂, λ₃ ≥ 1.** If so, g ≥ round metric, which
   gives the distances. If λⱼ < 1, the one-parameter group of axis j joins antipodes of the loop
   with length πλⱼ < π. Lean: `isometry_eulerLoop_pi_div_two_iff`.
3. **In that case every filling has area ≥ 2π,** by 1 and g ≥ round metric. Lean:
   `eight_le_muH_range_euler`.
4. **In general every filling has area ≥ 2π · min(λᵢλⱼ), over i ≠ j.** With λ₁ = 1 this is below 2π
   exactly when λ₂ < 1 or λ₃ < 1. Lean: `ofReal_min_le_muH_range_euler`, see
   [below](#the-bound-for-squashed-metrics).
5. **Every filling crosses gimbal lock,** in every genus, orientable or not. The loop has linking
   number 1 with both circles β = 0 and β = π, so every surface it bounds meets both circles. No
   Euler chart covers such a surface. Lean: `crosses_gimbal_lock_of_mem_squares`, see
   [below](#gimbal-lock).

A counterexample of this type therefore needs λ₂ < 1 or λ₃ < 1, and a surface that avoids the
shortcuts the ambient space offers. That is the region the constrained search explores.

![Crofton](06_crofton.png)

### The theorem in Lean

> Give SU(2) any left-invariant Riemannian metric, with distance d. Let c be a great circle of S³,
> parametrised by the circle of length 2π, with d(c(θ), c(φ)) ≥ the distance of θ and φ on that
> circle. Let S be a compact surface with one boundary circle, of any genus, orientable or not, and
> let f : S → SU(2) be continuous with boundary values c. Then the area of f(S) is at least 2π.

This is `eight_le_muH_range` in [`SU2Filling`](../../GromovFillingArea/SU2Filling.lean). It writes
area ≥ 2π as `8 ≤ μH[2]`, because Mathlib's Hausdorff measure is 4/π times the area.

- **Proof.** The antipode −x lies on every great circle through x. So if d(c(0), c(π)) ≥ π, the
  metric is at least the round one in every direction, not only along c. Then the identity map to
  the round S³ does not increase distances or areas, and 1 applies.
- **What Lean assumes about S.** The boundary circle is not a retract of S. For compact C¹ surfaces of
  any genus, orientable or not, with a continuous Riemannian metric and boundary isometric to the
  circle, this is proved in [`CompactSurface`](../../GromovFillingArea/CompactSurface.lean). So
  `CompactSurfaceSU2.eight_le_muH_of_great_circle` has no topological assumption.
- **Why non-orientable surfaces need their own proof.** For orientable surfaces Stokes' theorem is
  enough. Without an orientation only a count modulo 2 survives. Lean uses a function u whose sign
  flips with the orientation of the chart. Then the boundary gives 2 and the inside gives a
  multiple of 4, so there is no retraction.
- **A non-orientable example.** [`MobiusBandFilling`](../../GromovFillingArea/MobiusBandFilling.lean)
  builds the flat Möbius band of width π. It proves that the band is not orientable and that its
  boundary is an isometric copy of the circle of length 2π, so the theorem applies to it.
  [`MobiusBandArea`](../../GromovFillingArea/MobiusBandArea.lean) proves that its area is π² ≈ 9.87,
  compared with 2π ≈ 6.28 for the hemisphere.
  [`MobiusBandSU2`](../../GromovFillingArea/MobiusBandSU2.lean) folds the band into the round SU(2)
  without increasing distances, with boundary on a great circle, so the SU(2) bound applies to it.
  [`HemisphereArea`](../../GromovFillingArea/HemisphereArea.lean) shows that the image is exactly
  the closed hemisphere, with μH[2] = 8 (area 2π), so the constant in Gromov's bound is attained.
- **What area means.** [`RiemannAreaIntegral`](../../GromovFillingArea/RiemannAreaIntegral.lean)
  proves for every C¹ Riemannian surface that π/4 times Mathlib's Hausdorff measure is the integral
  of the area density √(det Gram) over charts.
  [`ChartIndependentArea`](../../GromovFillingArea/ChartIndependentArea.lean) proves that any C¹
  charts give the same area.
- **More general than the search.** It covers all left-invariant metrics, not only the squashed
  ones, every great circle, so every β₀, and boundary loops that are longer than isometric ones.
- **The setting is checked too.** [`LeftInvariantSU2`](../../GromovFillingArea/LeftInvariantSU2.lean)
  builds the metric and its distance with Mathlib's Riemannian manifolds, shows that every
  left-invariant metric is included, and identifies the group with the matrices in SU(2).
  `norm_sq_mfderiv_euler` gives the squashed metric in Euler angles.
- **Not covered.** The condition is about distances in SU(2). A surface can satisfy Gromov's
  condition with its own path metric while the loop has shortcuts in SU(2) outside the surface.
  The next bound applies to such loops, but it can be smaller than 2π.

### The bound for squashed metrics

> Give SU(2) the metric λ₁²ω₁² + λ₂²ω₂² + λ₃²ω₃² with any λ₁, λ₂, λ₃ > 0. Let S be a compact surface
> with one boundary circle, of any genus, orientable or not, and let f : S → SU(2) be continuous
> with a great circle as boundary values. Then the area of f(S) is at least
> 2π · min(λ₁λ₂, λ₁λ₃, λ₂λ₃).

This is `ofReal_min_le_muH_range_squash` in [`SU2AreaBound`](../../GromovFillingArea/SU2AreaBound.lean).
The loop may have shortcuts in SU(2). The earlier version in Lean was 2π · min(λᵢ)², which compares
lengths instead of areas.

- **Proof.** Project S³ ⊂ ℝ⁴ orthogonally to the plane of the loop. The image of f(S) covers the
  unit disc, because otherwise S would retract to its boundary. In the round metric the projection
  multiplies areas over the point y by at most √(1 − |y|²). In the squashed metric the factor is at
  most √(1 − |y|²) / min(λᵢλⱼ). The integral of 1/√(1 − |y|²) over the disc is 2π.
- **f(S) need not be smooth.** f is only continuous, so f(S) may have no tangent planes and the area
  formula does not apply. [`AreaInequality`](../../GromovFillingArea/AreaInequality.lean) covers f(S)
  by countably many pieces instead, on each of which a linear change of the plane makes the
  projection almost 1-Lipschitz.
- **It can still give 2π for a loop with shortcuts,** namely when λᵢλⱼ ≥ 1 for all i ≠ j. An example
  is λ = (4/5, 5/4, 5/4) and β₀ = arctan(5/4) (`exists_unit_speed_loop_with_shortcuts`). The
  resulting case of Gromov's conjecture, in every genus, is
  `CompactSurfaceSU2.eight_le_muH`.
- **All left-invariant metrics.** `SU2AreaBound.ofReal_le_muH_range` replaces min(λᵢλⱼ) by the
  smallest factor by which the metric stretches the area of a parallelogram.
- **What Lean assumes about S.** The boundary circle is not a retract of S. This is proved for
  compact C¹ surfaces with a Riemannian metric, orientable or not, whose boundary is isometric to
  the circle of length 2π (`CompactSurfaceSU2.ofReal_min_le_muH`). For surfaces without such a
  structure the standard relation in the fundamental group is a hypothesis
  (`ofReal_min_le_muH_range_euler`).
- **Not sharp in general.** It is sharp for the round metric. At λ = (1, 0.5, 0.5) it gives 25% of 2π,
  and the hemisphere has 43%.

### Gimbal lock

> Let S be a compact surface with one boundary circle, of any genus, orientable or not, and let
> f : S → SU(2) be continuous with a great circle as boundary values. Then f(S) meets both circles
> β = 0 and β = π. In fact every value of β in [0, π] occurs on f(S).

This is `crosses_gimbal_lock` and `exists_eq_euler_of_mem_Icc` in
[`GimbalLock`](../../GromovFillingArea/GimbalLock.lean). The metric plays no role. On the two circles
a whole line of pairs (α, γ) gives the same point, so Euler angles are never coordinates on a whole
filling. The search stores unit quaternions instead.

- **Proof.** Put z₁ = cos(β/2) · exp(i(α+γ)/2) and z₂ = sin(β/2) · exp(i(α−γ)/2). The two circles are
  z₂ = 0 and z₁ = 0. Along a great circle each coordinate runs through an ellipse around 0 or a
  segment through 0. If one of them had no zero on S, then S would retract to its boundary.
- **Where the angles fail.** The Euler map is injective near (α, β, γ) exactly when sin β ≠ 0
  (`exists_injOn_iff`). Its derivative is injective under the same condition
  (`injective_fderiv_euler_iff`).
- **No Euler chart covers a filling,** and rotating the axes does not help
  (`not_range_subset_image_euler`). In fact a filling of a great circle meets every great circle
  (`exists_eq_greatCircle`).
- **Linking numbers.** Lean defines the linking number with a circle as the number of turns that z₂ or
  z₁ makes around 0 along the loop. It is 1 for the loop β = β₀ and both circles, unless the loop is
  one of them (`linking_eulerLoop`). For other loops an odd linking number with a circle is enough
  for a crossing, and on orientable surfaces any nonzero one is
  (`exists_apply_eq_zero_of_odd_linking`, `exists_apply_eq_zero_of_linking_ne_zero`).
- **What Lean assumes about S.** The same as for the area bound: the boundary circle is not a retract
  of S. This is proved for compact C¹ surfaces with a Riemannian metric, orientable or not, whose
  boundary is isometric to the circle of length 2π (`CompactSurfaceSU2.crosses_gimbal_lock`). For
  surfaces without such a structure, and in the statements about other loops, the standard relation in the fundamental group is a hypothesis.

## What was measured

For a surface M with rim the loop, let m = min d_M(p, q) / d_circle(p, q). Scaled by 1/m, M keeps
all rim distances, and a thin collar repairs its longer rim. So the conjecture says

> ρ = area / (2π m²) ≥ 1.

The hemisphere gives 0.9999 on the finest mesh and 0.9992 on the search mesh. Treat differences
below about 0.001 as noise.

### Handles and tori in the round metric

![Genus gallery](04_genus_gallery.png)

| Filling | Genus | Start ρ | Final ρ |
| :--- | :-: | :-: | :-: |
| Disc | 0 | 0.9995 | 0.9992 |
| One handle | 1 | 1.151 | 1.0026 |
| Two handles | 2 | 1.303 | 1.0054 |
| Three handles | 3 | 1.402 | 1.0021 |
| Hemisphere # Euler torus β = 1 | 1 | 3.657 | 1.068 |
| Hemisphere # two Euler tori | 2 | 6.314 | 1.172 |
| Klein handle | non-orientable | 1.155 | 1.0023 |
| Crosscap | non-orientable | 1.0001 | 0.9998 |

Handles pinch to threads and the area falls to 2π from above. The tori collapse onto the gimbal
circle β = 0; the leftover 7–17% is a thin membrane the mesh could not remove, not a minimal
surface. An uncut Euler torus has area 2π² sin β₀, so gimbal lock makes a torus free, but it never
makes the total smaller than the hemisphere.

![Euler tori](03_euler_tori.png)
![Descent](07_descent.png)

### Squashed metrics

Squashing looks like it wins: at λ = (1, 0.5, 0.5) the hemisphere has 43% of the area. But rim
distances fall to 50%, and distance enters squared.

![Shortcuts](05_shortcuts.png)
![Phase diagram](09_phase_diagram.png)

Over 169 metrics and three hemispheres each, the smallest ρ is at the round metric.

### Constrained search

![Scoreboard](08_scoreboard.png)

36 runs over 8 topologies and 7 metric settings, two of which optimise λ₂ and λ₃ together with the
shape. Smallest ρ outside the round metric:

| Metric | Disc | Genus 1 | Genus 2 | Genus 3 |
| :--- | :-: | :-: | :-: | :-: |
| (1, 1.4, 1.2) | 1.433 | 1.439 | 1.440 | 1.437 |
| (1, 0.7, 1) | 1.169 | 1.160 | 1.196 | 1.191 |
| (1, 0.75, 0.75) | 1.171 | 1.122 | 1.169 | 1.121 |
| (1, 0.6, 1.5) | 1.603 | 1.634 | 1.712 | 1.647 |
| λ optimised, two starts | 1.205 | 1.227 | 1.340 | 1.194 |

These are local optima and upper estimates. The runs with free λ should be able to reach the round
hemisphere (ρ = 1) and did not, so they do not show that ρ is bounded away from 1. Small
differences between genera in this table are optimiser noise.

An independent SLSQP solver with hard distance constraints on an 11-parameter family of discs and
metrics did return to the hemisphere: six random starts ended at ρ between 1.002 and 1.007.
Five of the six stopped at the 40-iteration limit.

![SLSQP](12_slsqp.png)

## A false counterexample

The first version of the solver reported a genus-1 filling with ρ ≈ 0.55. Genus 1 is a theorem
(Bangert–Croke–Ivanov–Katz), so the number had to be wrong. The optimiser had built sliver
triangles, across which a shortest-path graph with few points per edge over-estimates distances,
and refining the mesh keeps the slivers. More points per edge took the same surface to 1.74. The
final solver penalises slivers and long edges, and every run is measured at two path densities.

![False positive](10_false_positive.png)

## Limits

- Surfaces lie in SU(2) with a left-invariant metric. A general filling need not embed this way.
- One mesh size (72 rim points) for the search; results are measured after refining twice.
- Shortest paths are over-estimated, so ρ errs on the low side. For squashed metrics ρ still
  rose by 1–5% between 2 and 5 points per edge.
- One start per case. IPOPT was not used.

## Reproduce

About 12 minutes with two workers. Needs `jax`, `pyvista`, `trimesh` and an off-screen OpenGL.

```bash
G="python3 scripts/memguard.py --max-gb 3 -- python3 scripts/euler_angles"
$G/exact.py                                                    # metric, topology, Crofton
$G/optimize.py --shard 0/2 & $G/optimize.py --shard 1/2; wait  # the 36 runs
$G/optimize.py --merge 2
$G/phase.py --shard 0/2 & $G/phase.py --shard 1/2; wait; $G/phase.py --merge 2
$G/slsqp.py --seed 0 & $G/slsqp.py --seed 1; wait
$G/false_positive.py
$G/figures_geometry.py; $G/charts.py; $G/models.py
python3 -m pytest tests/test_euler_angles.py
```

Scripts are in [`scripts/euler_angles`](../../scripts/euler_angles), raw data and meshes in
[`results/euler_angles`](../../results/euler_angles).
