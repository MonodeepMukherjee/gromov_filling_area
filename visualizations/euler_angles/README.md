# Euler angles against the filling area conjecture

**Outcome: no counterexample and no proof.** The conjecture stays open for genus ≥ 2. The search
did settle one thing: for left-invariant metrics on SU(2) in which the boundary loop is isometric,
an elementary argument gives area ≥ 2π in every genus, so no search there can succeed. That
argument is written out below; it is not formalised in Lean. Everything else is floating-point
numerics.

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
   with length πλⱼ < π.
3. **In that case every filling has area ≥ 2π,** by 1 and g ≥ round metric.
4. **In general area ≥ 2π · min(λᵢλⱼ).** This is below 2π when the metric is squashed.
5. **Every orientable filling crosses gimbal lock.** The loop has linking number 1 with both
   circles β = 0 and β = π, so no Euler chart covers a filling.

A counterexample of this type therefore needs λ₂ < 1 or λ₃ < 1, and a surface that avoids the
shortcuts the ambient space offers. That is the region the constrained search explores.

![Crofton](06_crofton.png)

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
