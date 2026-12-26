# Polyhedra against the filling area conjecture

**Outcome.** The conjecture stays open. Reading every filling as a surface inside a cube raises the
lower bound for oriented fillings of every genus from 5.917 to **6.0289** (95.95% of 2π). Polyhedral
domes come within 0.76% of the hemisphere from above, and two famous polyhedra with handles fail.

| Result | Value | Kind of evidence |
| :-- | :-- | :-- |
| Every filling maps to an n-cube, its rim to the Petrie polygon | exact, any n | proof; algebra in Lean ([`PetrieCube`](../../GromovFillingArea/PetrieCube.lean)) |
| Area of oriented fillings, every genus | **≥ 6.0289** (n = 21), ≥ 6 (n = 19) | **proved in Lean** ([`Petrie21Bound.filling_area_ge`](../../GromovFillingArea/Petrie21Bound.lean), [`PetrieBound.filling_area_ge_six`](../../GromovFillingArea/PetrieBound.lean)), standard axioms only |
| The same, computed bounds | ≥ 6.0289 (n = 21), ≥ 6.0067 (n = 19), ≥ 5.9777 (n = 17) | proof below + certificates, checked by a second program |
| Best dome with 12 corners found | the cuboctahedron, 6.7% above the hemisphere (icosahedron: 8.8%) | numerical search |
| Best dome found with 62 corners | 0.76% above | numerical search |
| Skew polyhedra {4,6\|3} and {6,4\|3}, cut in half | 65% and 50% of the hemisphere's area, but **with shortcuts**, so not fillings | exact distances, floating point |

The bound 6.0289 replaces 5.917 as the best one proved in Lean. Nothing here is refereed.

## 1. The circle is the Petrie polygon of a cube

![The cube](01_petrie_cube.png)

Take 2n equally spaced points pᵢ on the circle, with pᵢ₊ₙ opposite pᵢ. For a point x of a filling put
uᵢ = (n/π)(d(x, pᵢ) − d(x, pᵢ₊ₙ))/2 and wᵢ = uᵢ − uᵢ₊₁, where uₙ = −u₀.

- Neighbouring anchors are π/n apart, so |wᵢ| ≤ 1: the filling lands in the cube [−1, 1]ⁿ.
- Nothing is lost, because 2uⱼ is the sum of n consecutive edge coordinates.
- Walking round the rim from one anchor to the next flips exactly one coordinate, in the order
  0, 1, …, n − 1, 0, …. That path is the cube's Petrie polygon, the outline of its most symmetric shadow.

So every filling, with any number of handles, is a surface in a cube that spans the same zigzag.

![Coxeter projections](02_coxeter.png)

The cube also has surfaces of its own over this rim. Half of a zonohedron is a shadow of n(n − 1)/2 of its
squares, and with well spread directions these shadows get rounder as n grows.

![Shadows of cubes](10_cube_shadows.png)

## 2. A larger lower bound for every genus

![Bounds](03_bounds.png)

**Method.** It is that of [directions](../directions/README.md), with a better grid. The walls uᵢ = const cut the
cube into cells. A 2-form ω = Σ W(cell of uᵢ, cell of uⱼ) duᵢ∧duⱼ has the same integral over every oriented
filling, by Stokes. If its density never exceeds C, then Area ≥ ∫ω / C. For each combination of cells that
meets the cube, a positive semidefinite matrix proves the density bound.

**Two changes.**

1. *One cell round each lattice value.* The combinations are then exactly the even-dimensional faces of
   the cube, (3ⁿ + 1)/2 of them. This gives 5.934 at n = 12, where the old grid gave 5.917.
2. *Merge the centre.* Only b cells next to the rim are kept, and one large cell covers the rest. The
   number of cases up to symmetry then depended on b but not on n in every case computed, so n can grow.

| n | Cells kept at each end | Combinations | Up to symmetry | Certified bound | Share of 2π |
| :-: | :-: | --: | --: | :-: | :-: |
| 12 (earlier) | – | 265,720 | 5,659 | 5.91708 | 94.17% |
| 17 | 6 | 330,243 | 5,038 | 5.97779 | 95.14% |
| 19 | 7 | 2,728,363 | 36,408 | 6.00671 | 95.60% |
| 21 | 8 | 22,801,605 | 272,885 | **6.02899** | 95.95% |

**Check.** [`cube_verify.py`](../../scripts/polyhedral/cube_verify.py) shares no code with the solver. It lists all
combinations again, tests positivity by a Cholesky factorisation with a margin far above its rounding error,
repeats a sample in exact rational arithmetic, and computes ∫ω as an exact rim integral. Separately, the
density on the round hemisphere stays below 1 and integrates to the expected value.

![Loss](04_loss_on_hemisphere.png)

**In Lean.** `PetrieBound.filling_area_ge_six` proves area ≥ 6 for a compact orientable C¹ surface with a
continuous Riemannian metric whose boundary is an isometric image of the circle of length 2π. Area is π/4 times
Mathlib's `μH[2]`. It uses the n = 19 weights, rounded to integers. The Lean kernel lists the combinations up to
symmetry and checks a positive semidefinite 19 × 19 matrix for each of the 36,408 classes. A whole matrix is packed
into one natural number, so that an elimination step is a few big multiplications
([`PetriePsd`](../../GromovFillingArea/PetriePsd.lean)); that takes about 15 ms per class. The certified
constant was relaxed to 1.00126 so that coarser certificates suffice, which is why the theorem says 6 and not 6.0067.
[`verify/Headline.lean`](../../verify/Headline.lean), item 8b, writes out every hypothesis, and
[`scripts/polyhedral/lean/run.sh`](../../scripts/polyhedral/lean/run.sh) regenerates the certificates.

`Petrie21Bound.filling_area_ge` proves area ≥ 6.0289 in the same way with n = 21: 272,885 classes and 21 × 21
matrices, about 16 ms each, in 371 modules (some 90 minutes of processor time). Here only 0.015% of slack is left
in the certified constant, so the entries carry 128 bits and the weights were optimised further first; the new
weights certify 6.0292 ([`cube_n21_b8_lean.json`](../../results/polyhedral/cube_n21_b8_lean.json)). This is item 8c
of `verify/Headline.lean`, and [`run21.sh`](../../scripts/polyhedral/lean/run21.sh) regenerates the certificates.

The form counts almost all of the hemisphere. What it misses sits between neighbouring anchors at the rim,
and shrinks as n grows. The deficit was 0.392, 0.343, 0.304, 0.276 and 0.254 for the best n computed with
b = 4, …, 8. That is compatible with a limit of 2π, but it does not prove one.

## 3. Polyhedral domes

Let P be a centrally symmetric convex polyhedron and D the least distance between opposite points, measured
along its surface. A shortest path between two such points and its mirror image form a loop of length 2D, which
cuts P into two equal domes. A dome has no shortcuts: a path of length ℓ < a between rim points at rim
distance a would join a point to its opposite in less than D. Its area relative to the hemisphere is
ρ = π·Area(P)/(4D²), and ρ ≥ 1 by Pu's inequality, so a dome cannot be a counterexample.
The question is how close it gets.

![Solids](05_solids.png)
![Best domes](06_best_domes.png)

| Corners of P | 6 | 8 | 12 | 20 | 30 | 40 | 50 | 62 |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| Best ρ found | 1.2092 | 1.1391 | 1.0673 | 1.0347 | 1.0171 | 1.0130 | 1.0097 | 1.0076 |
| Shape | octahedron | 12 triangles | cuboctahedron | irregular | icosidodecahedron | irregular | irregular | irregular |

![Excess](07_excess.png)

- **The Platonic favourites lose.** The cuboctahedron beats the icosahedron, and irregular shapes with
  20 corners beat the dodecahedron (3.5% against 5.1%).
- **The excess falls roughly like V^(−1.4)** for V between 12 and 62 corners. This is a fit, not a law.
- **No polyhedral dome reaches 2π.** Write the metric as f² times that of the round sphere. Averaging over great
  circles gives ρ ≥ 1 + Var(f)/mean(f)², and f is not constant because a polyhedron is flat between its corners.

The search missed the icosidodecahedron at first, until it was also started from the classical solids. Other
symmetric optima may be missing too.

## 4. Polyhedra with handles

![Skew polyhedra](08_skew_polyhedra.png)

Coxeter's regular skew polyhedra live in four dimensions and have genus 6. The map x ↦ −x moves every point
and reverses orientation, so a suitable loop cuts each into two halves of genus 3.

| | {4,6\|3} | {6,4\|3} |
| :-- | :-: | :-: |
| Faces | 30 squares | 20 hexagons |
| Shortest path between opposite corners | 2√2 ≈ 2.83 (60 paths) | 4 (60 paths) |
| Shortest path whose loop separates the surface | 6 | 9 |
| Area of one half / hemisphere with the same rim | 0.654 | 0.504 |
| Area once scaled so that no opposite points are too close | 2.95 | 2.55 |

The halves look like bargains, but their handles are shortcuts. None of the 60 shortest loops separates the
surface, and exactly one of the 64 classes of loops does. After scaling the shortcuts away, the area is
at least 2.5 times the hemisphere's.

![Rotating {4,6|3}](11_skew_rotation.webp)

## 5. Models

Paper nets of six domes. The rim is a shortest path, so it unfolds to straight lines.

![Nets](09_nets.png)

In [`models/`](models): coloured domes, the skew polyhedra, two cube shadows and the hemisphere inside the 3-cube as
GLB, and closed polyhedra as STL in millimetres (half rim 50 mm). GitHub previews STL files directly.

## Limits

- The bound covers **oriented** surfaces. Its proof relies on computer certificates and floating-point
  Cholesky factorisations with a rounding margin, not on Lean.
- The three numbers in the certificate table are certified. Other points in the bound chart are solver values.
- Domes are discs, where the conjecture is a theorem. They show how the hemisphere is approached, and
  nothing about handles.
- "Best found" means best of a numerical search, a handful to a dozen or so random starts per size plus the classical solids.
- Two skew polyhedra are examples. They do not show that every surface with handles fails.

## Reproduce

```bash
.venv/bin/python3 scripts/polyhedral/cube_verify.py results/polyhedral/cube_n17_b6.npz results/polyhedral/cube_n19_b7.npz
```

The n = 21 certificate (16 MB) is rebuilt from its weights in half a minute; the check takes about 9 minutes.

```bash
.venv/bin/python3 scripts/polyhedral/certify.py results/polyhedral/cube_n21_b8.json --out /tmp/cube_n21_b8.npz
```

```bash
python3 scripts/memguard.py --max-gb 4 -- .venv/bin/python3 scripts/polyhedral/cube_verify.py /tmp/cube_n21_b8.npz
```

New weights (n = 21 took 23 minutes), domes, handles and figures (3D figures need OSMesa or a display):

```bash
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/polyhedral/cube_certificate.py 17 --blocks 1 1 1 1 1 1
```

```bash
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/polyhedral/best_domes.py 3 12 --starts 12
```

```bash
.venv/bin/python3 scripts/polyhedral/handles.py && .venv/bin/python3 scripts/polyhedral/figures.py
```

## References

- M. Gromov, *Filling Riemannian manifolds*, J. Differential Geom. 18 (1983).
- P. M. Pu, *Some inequalities in certain nonorientable Riemannian manifolds*, Pacific J. Math. 2 (1952).
- H. S. M. Coxeter, *Regular skew polyhedra in three and four dimensions*, Proc. London Math. Soc. 43 (1937).
- R. Züst's bound 11π²/20 is discussed in [zust_lp](../zust_lp/README.md).
- S. M. Rump, *Verification of positive definiteness*, BIT 46 (2006).
