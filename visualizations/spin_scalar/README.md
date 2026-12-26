# Spin, scalar curvature and the fundamental group against the filling area

**Outcome.** The conjecture survives, and the universal bound does not improve. What comes out is a sharp bound
2π in every genus for fillings with curvature at most 1 and no short loops, a proof that the Dirac operator alone
cannot give such a bound once there is a handle, and a new family of test surfaces, all with area at least 1.711 × 2π.

| Result | Value | Kind of evidence |
| :-- | :-- | :-- |
| CAT(1) at one rim point ⇒ area ≥ 2π, every genus, no smoothness | sharp | Lean, complete |
| Locally CAT(1) ⇒ CAT(1), or there is a closed geodesic shorter than 2π | sharp | Lean, complete |
| K ≤ 1 and every non-contractible loop ≥ 2π ⇒ area ≥ 2π, every genus | sharp | proof below; Lean, except the disk theorem, Gauss–Bonnet and K ≤ 1 ⇒ locally CAT(1) |
| Gauss–Bonnet for triangulated surfaces with boundary; Girard's theorem | exact | Lean, complete |
| Same with K ≤ κ ≤ 1 and loops ≥ 4 arcsin(√κ)/√κ | threshold curve | proof below; curve in Lean |
| Genus g ≥ 1, geodesic rim, K ≥ −(2g − 1) ⇒ area ≥ 2π | exact | Gauss–Bonnet; last step in Lean |
| No bound λ₁² · area ≥ c > 0 holds on tori | exact | Lean, from the known flat spectrum |
| Cheapest constant-curvature filling found | 1.711 × 2π, genus 3 | numerical optimisation, floating point |

Lean files: [`CatOneFilling`](../../GromovFillingArea/CatOneFilling.lean),
[`SphericalGluing`](../../GromovFillingArea/SphericalGluing.lean), [`ShortLoop`](../../GromovFillingArea/ShortLoop.lean),
[`TriangulatedGaussBonnet`](../../GromovFillingArea/TriangulatedGaussBonnet.lean),
[`Girard`](../../GromovFillingArea/Girard.lean), [`SphericalDisk`](../../GromovFillingArea/SphericalDisk.lean),
[`VertexAngles`](../../GromovFillingArea/VertexAngles.lean),
[`SpinScalarCurvature`](../../GromovFillingArea/SpinScalarCurvature.lean). Nothing here is refereed.
A short literature search did not turn up the curvature–loop bound, but its ingredients are standard and it may be known.

## 1. The idea

Gromov and Lawson, *Spin and scalar curvature in the presence of a fundamental group* (1980), combine three things:
scalar curvature, the Dirac operator, and long covers that a large π₁ provides. They conclude, for example, that a
torus has no metric of positive scalar curvature. On a surface, scalar curvature is 2K, twice the Gauss curvature.
So we ask what each ingredient says about the area of a filling M of a circle of length 2π.

## 2. Curvature and long loops: a sharp bound in every genus

> **Bound.** Let M be a compact Riemannian filling with K ≤ κ, and let every non-contractible loop have length at
> least s. Put R = min(π, π/√κ, s/2), leaving out π/√κ if κ ≤ 0. Then **Area(M) ≥ π (1 − cos(√κ R)) / κ**, read as
> πR²/2 for κ = 0 and with cosh for κ < 0. For κ = 1 and s = 2π this is 2π, attained by the hemisphere.

Proof.

1. Rim arcs of length up to π are shortest paths, so the rim is nowhere convex and M is locally CAT(κ).
2. Suppose κ > 0 and there is a closed geodesic shorter than min(s, 2π/√κ). The shortest one is a simple curve, and
   it is contractible, so it bounds a disk D. Gauss–Bonnet gives ∫_D K ≥ 2π, so Area(M) ≥ 2π/κ, which is at least
   the claim. For κ ≤ 0 there is no contractible closed geodesic.
3. Otherwise shortest paths of length below R are unique. Take a rim point p. A geodesic from p into M cannot return
   to the rim before length R: the rim arc to that point would be a second shortest path.
4. So the geodesics from p sweep a half disc of radius R without overlap. By Sturm comparison they spread at least as
   fast as in constant curvature κ. Integrating over directions 0 to π gives the bound. ∎

Lean checks the comparison in step 4 for κ = 1 with any curvature function K ≤ 1 (`IsJacobi.sin_le`), the double
integral (`two_pi_le_of_half_disc`) and the threshold (`two_pi_le_capArea`, `capArea_threshold`).

### The sharp case without polar coordinates, in Lean

For κ = 1 and s = 2π, steps 3 and 4 have a second proof that uses distances only, and all of it is in Lean.

> **Theorem** (`eight_le_muH_of_catOne`). Let M be an isometric filling of any genus. If the CAT(1) condition holds for
> triangles with a corner at one rim point p, then μH²(M) ≥ 8, the value of the hemisphere. (Mathlib's μH² is
> unnormalised: 8 stands for area 2π.)

The CAT(1) condition (`CatOneAt`) says that points nearer than π are joined to p by a shortest path, and that triangles of
perimeter below 2π are no fatter than on the unit sphere.

1. Comparison angles shrink towards p, so shortest paths from p make well-defined angles (`exists_hasAngle`), and these
   angles satisfy the triangle inequality (`HasAngle.triangle`).
2. Send x to the point of the unit sphere at distance min(d(p, x), π) from the north pole, in the direction of the angle
   between the rim and the shortest path to x. By step 1 this map does not increase distances (`lipschitz_logMap`).
3. The rim leaves p in two opposite directions, so it goes to a great circle. A filling with such a map has at least the
   area of the hemisphere ([`SphericalFilling`](../../GromovFillingArea/SphericalFilling.lean)).

### The short-loop argument, in Lean

> **Theorem** (`catOneAt_or_circle`). Let X be a compact space with shortest paths between all points, in which small
> triangles satisfy the CAT(1) condition. Then all triangles of perimeter below 2π satisfy it, or X contains an isometric
> copy of a circle shorter than 2π.

This local-to-global theorem is classical (Gromov, Bowditch). The Lean proof is self-contained:

1. Two triangles whose angles are at most the comparison angles can be glued along a side, as long as the perimeter stays
   below 2π (`glue`). So thin triangles, cut into small pieces, are fine (`thin`).
2. If shortest paths below length ρ are unique, they vary continuously (`Uniq.close`). Every triangle of perimeter below
   2ρ is then a fan of thin ones (`Uniq.good`). For ρ = π this is the CAT(1) condition.
3. Otherwise, take a closest pair of points with two different shortest paths. By step 2 a shortcut between the two paths
   would make them equal. So together they form an isometric circle, shorter than 2π (`exists_circle`).

For fillings (`eight_le_muH_of_locallyCatOne`): if no circle appears, the area bound is the theorem above. If one appears,
it is contractible because non-contractible loops are long, and Gauss–Bonnet on the disk it bounds gives area ≥ 2π.

**Assumed, not proved in Lean,** because Mathlib does not have the results:

- a contractible closed geodesic shorter than 2π bounds a region where a function K ≤ 1 has integral at least 2π. This is
  the disk theorem for surfaces plus Gauss–Bonnet, and it is an explicit hypothesis (`BoundsGaussBonnet`);
- a Riemannian filling with K ≤ 1 is locally CAT(1) and has shortest paths. These are the hypotheses `LocallyCatOne` and
  `Geodesic`.

### Gauss–Bonnet for triangulated surfaces, in Lean

> **Theorem** (`gaussBonnet`). For a triangulated surface with boundary and any angles in the triangles,
> Σ over triangles of (angle sum − π) + Σ over vertices of the curvature = 2πχ.
> A vertex with total angle Θ has curvature 2π − Θ inside and π − Θ on the boundary.

- The proof counts edges twice. For flat triangles the first sum is zero (`gaussBonnet_flat`).
- **Girard's theorem** (`girard`): the area of a spherical triangle is its angle excess. Rotations preserve area, so the
  area of a lune is additive in its angle, hence proportional to it; a triangle is counted through three lunes.
- **Disks of spherical triangles** (`SphericalDisk.eight_le`): with total angle at least 2π at interior vertices and at
  least π at boundary vertices, the area is at least 2π. The hemisphere cut into four right-angled triangles is an
  example with all vertex curvatures zero (`octDisk`), so the conditions can be met.
- **Fillings** (`eight_le_muH_of_triangulated`): the short-loop theorem holds without the Gauss–Bonnet assumption if every
  contractible closed geodesic shorter than 2π bounds such a disk.

### The angle conditions from the curvature condition, in Lean

[`VertexAngles`](../../GromovFillingArea/VertexAngles.lean) proves that curvature at most 1 (the CAT(1) condition for
small triangles) forces the vertex angles to be large.

- **Boundary vertex on a closed geodesic** (`Fan.pi_le`): total angle at least π. The boundary leaves the vertex in two
  opposite directions, and angles satisfy the triangle inequality.
- **Interior vertex** (`ClosedFan.two_pi_le`): total angle L at least 2π. If L < 2π, take four directions a quarter turn
  apart. Folding the cone onto the sphere shows that opposite directions make an angle of at least L/2. Comparing with
  the midpoint of one opposite pair then gives sin(L/4) ≤ 1 − cos(L/4), which is false.
- The pole of the hemisphere is an example with total angle exactly 2π (`closedFan_pole`), so the bound is sharp.
- **Fillings** (`eight_le_muH_of_disks`): the short-loop theorem holds if every contractible closed geodesic shorter than
  2π bounds a disk of spherical triangles. Nothing is assumed about the size of the angles.

Still assumed there: that the closed geodesic bounds such a disk, with the triangles around each vertex forming a fan of
spherical sectors (closed at interior vertices, ending on the geodesic at boundary vertices). The faces have curvature
exactly 1. Smooth Gauss–Bonnet is not proved.

The bounds for κ ≠ 1 or s < 2π still use polar coordinates on paper.

![Map](04_curvature_systole_map.png)

The diamonds are the surfaces of section 5 in genus 1 to 3; genus 4 to 6 have K below −4.

**For a counterexample** this means: it has curvature above 1 somewhere, or a non-contractible loop shorter than
4 arcsin(√κ)/√κ, where κ = max K. That is 2π for κ = 1, 4 for κ = 0 and 3.53 for κ = −1. If its rim is a geodesic, it
also has curvature below −(2g − 1) somewhere; the [bounded-collapse study](../bounded_collapse/README.md) found this
independently and treats curved rims as well.

## 3. The fundamental group: covers do not remove the loop condition

Gromov and Lawson would pass to a cover, where short loops open up. The half disc does become embedded there. But it
then projects down with overlaps, and the area bound is divided by the number of sheets.

![Half discs](02_half_discs.png)

## 4. Spin: the Dirac operator stops at the first handle

On a sphere λ₁² · area ≥ 4π for the first Dirac eigenvalue (Bär), so an upper bound on λ₁ would bound the area from
below. With handles this fails:

- A surface of genus g has 4ᵍ spin structures, and 2ᵍ⁻¹(2ᵍ − 1) are odd (`card_odd_spin`). By the index theorem an odd
  one has λ₁ = 0 for every metric. There is an odd one as soon as g ≥ 1 (`exists_odd_spin`).
- Avoiding odd structures does not help. On flat tori with an even structure, λ₁² · area takes arbitrarily small positive
  values (`spin_product_collapses`).

Twisting by a line bundle, the Gromov–Lawson step, gives nothing beyond Gauss–Bonnet in dimension two.

![Spin structures](05_spin_structures.png)

## 5. Constant negative curvature: a family of test surfaces

Scalar curvature is simplest when constant. Glue 4g − 2 right-angled hexagons into a genus g surface with one geodesic
rim, and rescale the rim to 2π. Then K = −k² and the area is 2π(2g − 1)/k². The search finds the largest k for which
the rim has no shortcut.

![Covers](01_universal_covers.png)

![Area by genus](03_area_by_genus.png)

| Genus | Gluings tried | Best area / 2π | K | Shortest loop | Best with equal seams |
| :-: | :-: | :-: | :-: | :-: | :-: |
| 1 | 1 (all) | 2.0418 | -0.490 | 3.372 | 2.042 |
| 2 | 9 (all) | 1.8849 | -1.592 | 1.220 | 2.442 |
| 3 | 88 | 1.7113 | -2.922 | 1.429 | 2.745 |
| 4 | 40 | 1.7269 | -4.053 | 1.024 | 3.135 |
| 5 | 16 | 1.7216 | -5.228 | 0.689 | 3.716 |
| 6 | 4 | 1.7995 | -6.113 | 0.525 | 4.138 |

- Every value is an **upper bound** for the cheapest surface of its kind, not a proven minimum. Six of the nine genus 2
  gluings end at the same surface. Genus 3 to 6 use random samples of the gluings. This matters less than it seems: the
  seam lengths of any one gluing already describe all surfaces of that genus, so gluings are only different starts.
- How settled the values are: in genus 3 many gluings agree on 1.7113. In genus 4 two gluings agree on 1.7269, and random
  changes of the best surface led back to that value five times. In genus 5 and 6 no run was reached twice, so those
  values can probably still be lowered.
- In genus 1 the symmetric torus solves a cubic: 4c³ − 4c² − 3c + 2 = 0 with c = cosh(πk/3), which gives 2.0418.
- Handles make constant-curvature fillings cheaper up to genus 3, and the gain stops there as far as we can see: genus 4
  and 5 stay above genus 3 after a larger search. None comes near the hemisphere.
- The half-disc bound of section 2 is weak on these surfaces because they have short loops.
- Shortcuts are tested through all common perpendiculars of the rim with itself, by a closed formula, and again on a
  120 × 120 grid of rim points.

## 6. Models

![Models](06_models.png)

![Rotation](07_rotation.webp)

[genus 1](models/genus1.glb) · [genus 2](models/genus2.glb) (GLB, open in any 3D viewer). These are approximate:
the rms stretch is 5.2% in genus 1 and 9.7% in genus 2, so read distances from the covers above, not from the models.

## Reproduce

```bash
for a in "1 5 10" "2 400 8" "3 90 6" "4 40 24" "5 16 20" "6 4 8" "4 0 40 10" "5 0 40 10" "6 0 24 4"; do
  # genus, gluings, restarts; with a fourth number n: improve the n best stored surfaces
  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/spin_scalar/search.py $a
done                                   # keeps the best surface per gluing from all runs
for f in cover charts spin; do .venv/bin/python3 scripts/spin_scalar/$f.py; done
for g in 1 2; do .venv/bin/python3 scripts/spin_scalar/models.py $g; done
.venv/bin/python3 scripts/spin_scalar/render.py               # needs OpenGL; use xvfb-run without a display
.venv/bin/python3 -m pytest tests/test_spin_scalar.py
```

The stored genus 3 to 5 results pool several runs, some made with an earlier version of the search. The commands above
cover the same ground but need not give identical digits.

Sources: C. Bär, *Lower eigenvalue estimates for Dirac operators*, Math. Ann. 293 (1992) ·
[Ambi, systolic inequality for fillings](https://arxiv.org/pdf/2301.08503) ·
[notes on enlargeable manifolds](https://www.math.uwaterloo.ca/~m3albane/notes/enlargeable.pdf)
