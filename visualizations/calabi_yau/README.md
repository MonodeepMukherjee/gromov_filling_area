# Calabi–Yau optimisation and the filling area conjecture

**Question.** Complex curves in a Calabi–Yau manifold have the least area in their class, for free.
Can that prove Gromov's bound, or give a cheaper filling of genus ≥ 2?

**Answer.**

- **The conjecture is still open.** Nothing here proves or refutes it.
- **The hemisphere is a calibrated complex curve.** It sits in the Ricci-flat Eguchi–Hanson space, and
  there the Kähler form shows that every oriented surface with the same boundary has area ≥ 2π, for
  every genus (section 1). This only covers fillings that map into that space without stretching.
- **That map does not always exist.** Section 5 describes fillings of every genus that have none, with
  the key step proved in Lean. So this calibration alone cannot prove the conjecture.
- **No cheap genus-3 filling turned up in a K3 surface.** The best one found has 3.54 times the
  hemisphere's area with the Ricci-flat metric and 3.80 times with the Fubini–Study metric
  (section 3).
- **The Ricci-flat metric helps, but not enough.** It gives the genus-3 curve much more even
  curvature, and the best cost found is 7% lower than with Fubini–Study.

![The cheapest genus-3 fillings found](07_best_filling.png)

Throughout, **R = 2π · area / L²**: the area of a filling with boundary length L, relative to the
hemisphere of the same boundary length. The conjecture says R ≥ 1.

## 1. The hemisphere is calibrated in Eguchi–Hanson space

Eguchi–Hanson space is a Ricci-flat Kähler metric on T\*S². Scale it so that its central sphere is
round of radius 1. That sphere is a complex curve, and its equator bounds two hemispheres.

**Statement.** Every oriented surface in this space bounded once by the equator has area ≥ 2π.

**Proof.**

1. The Kähler form ω never exceeds area (Wirtinger's inequality), so area ≥ |∫ω|.
2. Two surfaces with the same boundary differ by a closed one, and ∫ω over closed surfaces is a
   multiple of 4π, the area of the central sphere. So ∫ω = 2π + 4πk for some integer k.
3. |2π + 4πk| ≥ 2π for every integer k. ∎

**What this adds.** No new case of the conjecture. The projection of this space to the central sphere
does not stretch distances, so the statement also follows from the hypersphere theorem already in this
repository ([`SphericalFilling`](../../GromovFillingArea/SphericalFilling.lean)). What is different is
the mechanism: a closed 2-form certifies the hemisphere. I make no claim of novelty.

**Lean.** [`KahlerCalibration.lean`](../../GromovFillingArea/KahlerCalibration.lean) proves the algebra,
with only the three standard axioms:

| Theorem | Content |
| :--- | :--- |
| `wirtinger` | ω(u, v)² ≤ the squared area of (u, v), in every complex inner product space |
| `wirtinger_complex_line` | equality when v = i·u |
| `abs_sum_kahler_le_sum_area` | the same for a triangulated surface: total ω ≤ total area |
| `two_pi_le_abs_period`, `eguchi_hanson_bound` | steps 2 and 3, given that ∫ω = 2π + 4πk |
| `one_le_genus_of_nonpos_curvature` | the Gauss–Bonnet step of section 4, given its sign conditions |
| `no_sphere_point`, `no_map_to_sphere` | the obstruction of section 5, in every dimension |

Stokes' theorem, the topology of Eguchi–Hanson space and the metric itself are not formalised.

![Caps of the central sphere](11_eguchi_hanson.png)

**A family around it.** Two-centre Taub–NUT spaces deform Eguchi–Hanson space by a parameter ε ≥ 0. The
disks below are complex curves in them. They start at one centre of the space (−1) and end at a point x on
the axis towards the other centre (+1). A disk counts as a filling only if no path through it is shorter
than the boundary.

- For x < 0 the boundary curves towards the disk, so nearby boundary points have a shortcut.
- For x ≥ 0 the computed geodesics found no shortcut, and R = (1 + x)(ε + 1/(1 − x²)) is smallest at x = 0.

| ε | smallest R among the fillings of this family |
| :-: | :-: |
| 0 (Eguchi–Hanson) | 1, the hemisphere |
| 0.25 | 1.25 |
| 1 | 2 |

These are disks, where Pu's theorem already gives R ≥ 1, so this is a consistency check.

![Disks in the family](09_eguchi_hanson_disks.png)

**How good are calibrations elsewhere?** Each of these spaces has a sphere's worth of Kähler forms. For
the fibre circle over a point x, Q(x) is the best lower bound on R that any of them gives. In
Eguchi–Hanson space Q never exceeds 1 on the grid, and it equals 1 only at the equator.

![Calibration landscape](10_calibration_landscape.png)

## 2. Optimising a Ricci-flat metric on a K3 surface

The surface is the Fermat quartic, z₀⁴ + z₁⁴ + z₂⁴ + z₃⁴ = 0 in CP³. No formula is known for its Ricci-flat
metric, so it is computed in two stages: Donaldson's iteration to a balanced metric, then gradient
descent on the Monge–Ampère residual. The volume of a Ricci-flat metric is a constant multiple of a known
volume form. The error σ is the mean relative deviation from that, on 40,000 points that the optimiser
never saw.

| degree k | matrix size N | σ, Donaldson | σ, after descent |
| :-: | :-: | :-: | :-: |
| 1 (Fubini–Study) | 4 | 0.2323 | – |
| 2 | 10 | 0.1327 | 0.0191 |
| 3 | 20 | 0.0602 | 0.0109 |
| 4 | 34 | 0.0363 | 0.0017 |
| 5 | 52 | 0.0288 | **0.0012** |
| 6 | 74 | 0.0278 | not run |

From k = 5 to k = 6 the Donaldson column barely moves. Ten steps on 60,000 points are probably too few
there.

![Convergence](02_donaldson_convergence.png)
![Monge–Ampère ratio](03_monge_ampere_eta.png)

## 3. Genus-3 fillings inside the K3

The plane section z₃ = 0 is a complex curve C of genus 3 and area 8π, whichever Kähler metric in the
class is used. Cutting a disk D out of C leaves a genus-3 surface with one boundary circle. It is a valid
filling when no path through it beats the boundary.

![The genus-3 curve](01_k3_slice.png)
![Spinning slice](k3_slice_spin.gif)

**Calibration check.** Moving C through complex curves leaves its area at 8π to within 0.02%. Moving it
off the complex curves raises the area, by up to 2.8%.

![Area under deformation](04_calibration_area.png)

**Curvature.** The average is −1 in both metrics. With the Ricci-flat metric the curvature of C stays between
−1.23 and −0.61. With Fubini–Study it runs from −7.05 to 2.04 (values smoothed over neighbouring triangles).

![Curvature in both metrics](05_curvature_compare.png)

**Search.** Three shapes of D, each kept only when the result is a valid filling:

| Shape of D | best R, Fubini–Study | best R, Ricci-flat |
| :--- | :-: | :-: |
| One geodesic ball, 36 centres | 4.07 | 3.86 |
| Annealed disk, 3 starts | 3.80 | 3.54 |
| Thin slit along a tree, 4 starts | 63.88 | 11.56 |

- "Annealed disk" means D = {Σ λᵢ d(pᵢ, ·) < c}, an ellipse with several foci. The search moves the foci
  and weights and takes the largest valid size.
- Unions of balls were tried first, once per metric, and never improved on one ball. Where two balls
  meet, the filling has a corner below 180°, and that corner is a shortcut.
- Slits do worst. The boundary of a thin slit is only about twice the slit's length. This search is also
  crude: its result depends heavily on the start, and an earlier, longer run reached 18.3 for Fubini–Study.

![One ball removed](06_ball_fillings.png)
![Annealing](08_disk_annealing.png)

**Mesh check.** The best disks measured again on other meshes (n = 36 was used for the search):

| mesh n | R, Fubini–Study | S | R, Ricci-flat | S |
| :-: | :-: | :-: | :-: | :-: |
| 24 | 3.760 | 1.0145 | 3.612 | 1.0000 |
| 36 | 3.796 | 1.0088 | 3.543 | 1.0077 |
| 48 | 3.805 | 1.0150 | 3.556 | 1.0061 |
| 60 | 3.778 | 1.0143 | 3.566 | 1.0081 |

S is the largest ratio of a boundary arc to a path through the filling; an exact filling has S = 1. R moves
by about 2% at most. On the other meshes the Fubini–Study filling has S just above the 1.01 limit, so its R is
slightly too low there.

**Tolerance check.** The search accepts S up to 1.01. For the same foci, a smaller disk meets a stricter limit:

| shortcut tolerance | R, Fubini–Study | R, Ricci-flat |
| :-: | :-: | :-: |
| 0.2% | 3.86 | 3.58 |
| 0.5% | 3.83 | 3.56 |
| 1.0% | 3.79 | 3.54 |

**Limits of this search.** It looks at one curve in one K3 surface, with disks from a small family, and
annealing gives no guarantee of a global minimum. Distances are graph distances with a 1% tolerance on
shortcuts, and pairs of boundary points under 8 mesh edges apart are not tested. The values of R are
therefore numerical estimates, not certified bounds.

## 4. Why flat Calabi–Yau spaces cannot help with disks

A complex curve in flat ℂⁿ or a flat torus has curvature ≤ 0. A smooth boundary without shortcuts never
curves towards the filling, so its geodesic curvature is ≤ 0 as well. Gauss–Bonnet says the two totals add
up to 2π(1 − 2g), which is positive for g = 0. So **no complex disk in a flat space is a filling**.
In the 14 examples below, some boundary arc is at least 1.57 times longer than a path through the disk.

![Flat complex disks](13_flat_holomorphic_disks.png)
![Wirtinger's inequality on random planes](12_wirtinger.png)

## 5. What stops this route

A calibration bounds area only inside the space that carries it. To use section 1, a filling needs a map
to Eguchi–Hanson space that does not stretch distances and wraps the boundary once round the equator.
Following it by the projection to the central sphere gives such a map to the round sphere. **Some
fillings have no such map.**

![A filling with no map to the sphere](14_no_map_obstruction.png)

**Construction.** Take the boundary circle, a point x, and six edges from x to the equally spaced boundary
points b₀, …, b₅, of lengths 90°, 90° − ε, 90°, 90°, 90° + ε, 90° with 0 < ε ≤ 60°.

1. *The circle has no shortcut.* A path through x uses two edges. Two neighbouring or next-to-neighbouring
   edges have total length at least 180° − ε ≥ 120°, and two opposite ones exactly 180°. Both are at least
   the arc between their ends.
2. *Fill it in.* Glue a tall cylinder with a cap to each of the six loops of this wheel. A path in a tall
   cylinder never beats the loop at its foot, so no distance on the wheel gets shorter. The result is a disk.
   Handles added to the caps give every genus.

**No map.** Wrapping a circle of length 2π once round another without stretching is an isometry, so
b₀, …, b₅ go to equally spaced points of a great circle. There b₀ and b₃ are opposite. The image y of x is
within 90° of both, so it is exactly 90° from each. The same holds for b₂ and b₅. So y is orthogonal to b₀
and b₂, and therefore to b₁ = b₀ + b₂. But y must be within 90° − ε of b₁, a contradiction. ∎

- The argument works for round spheres of every dimension, so it also limits the hypersphere theorem.
- The last paragraph is proved in Lean (`no_map_to_sphere`). The construction is not formalised. A test
  checks step 1 and the last paragraph numerically.
- These fillings are piecewise smooth, and their tall domes have a lot of area. They are not
  counterexamples to the conjecture. A proof might still use such maps for cheap fillings only.

The search for counterexamples among complex curves has its own limit: a closed complex curve has a fixed
area, here 8π, or four hemispheres, and the best disk found removes only 10% of it.

## 3D models

In [`models/`](models). GitHub previews the `.stl` file. The `.glb` files carry the colours and open in
Blender or any glTF viewer.

| File | Content |
| :--- | :--- |
| `k3_slice_patches.glb` | the genus-3 curve, 32 coloured patches |
| `k3_slice_curvature.glb`, `.stl` | the same, coloured by Ricci-flat curvature |
| `k3_best_filling.glb` | the cheapest filling found, coloured by distance from the removed disk |
| `eguchi_hanson_hemisphere.glb` | the central sphere with the calibrated hemisphere |

Pictures of C are projections from four real dimensions to three, with the ends near infinity cut off.
The crossings and the outer rim come from that; the curve itself is smooth and closed.

## Reproduce

```bash
pip install -r requirements.txt pyvista trimesh
run="python3 scripts/memguard.py --max-gb 3 -- python3"
$run scripts/calabi_yau/run_k3.py
$run scripts/calabi_yau/gibbons_hawking.py
$run scripts/calabi_yau/calibration.py
$run scripts/calabi_yau/run_fillings.py
$run scripts/calabi_yau/charts.py
$run scripts/calabi_yau/render.py
python3 -m pytest tests/test_calabi_yau.py
```

Data: [`results/calabi_yau/`](../../results/calabi_yau).

## References

- M. Gromov, *Filling Riemannian manifolds*, J. Differential Geom. 18 (1983).
- S. K. Donaldson, *Some numerical results in complex differential geometry*, Pure Appl. Math. Q. 5 (2009).
- M. Headrick, A. Nassar, *Energy functionals for Calabi–Yau metrics*, Adv. Theor. Math. Phys. 17 (2013).
- T. Eguchi, A. J. Hanson, *Asymptotically flat self-dual solutions to Euclidean gravity*, Phys. Lett. B 74
  (1978).
- R. Harvey, H. B. Lawson, *Calibrated geometries*, Acta Math. 148 (1982).
- A. J. Hanson, *A construction for computer visualization of certain complex curves*, Notices AMS 41 (1994).
