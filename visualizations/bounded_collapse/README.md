# Collapse with bounded curvature, applied to fillings

**Outcome.** The conjecture stays open for genus ≥ 2. Cheeger and Gromov's picture of collapse gives two
restrictions on a counterexample: it needs strongly negative curvature, and if it is close to optimal it has no
short geodesic loops. It does not give a better area bound for every filling.

| Result | Kind of evidence |
| :-- | :-- |
| Genus g, geodesic boundary, curvature ≥ −(2g − 1) everywhere: **Area ≥ 2π** | Gauss–Bonnet; final step in Lean |
| A near-minimal counterexample with curvature ≤ Λ has no geodesic loop shorter than min(√3 π/√Λ, √(πδ)) | proof below; arithmetic in Lean |
| A collapsing handle of curvature −κ² costs exactly 4π(1 − cos ρ − a²)/cos ρ | **Lean** |
| Each of the 42 optimised area-saving handles opens a shortcut | numerical search, one handle |

Lean file: [`BoundedCurvatureCollapse`](../../GromovFillingArea/BoundedCurvatureCollapse.lean). Nothing here is
refereed, and we make no claim of novelty.

**About the source.** The idea comes from J. Cheeger and M. Gromov, *Collapsing Riemannian manifolds while keeping
their curvature bounded I*, [J. Differential Geom. 23 (1986)](https://doi.org/10.4310/jdg/1214440117). Project Euclid
was blocked in the environment used, so **the paper itself was not read**. What we use from it is background known from
secondary sources: a manifold that collapses with bounded curvature carries an *F-structure*, a generalised torus
action, and a compact manifold with one of positive rank has Euler characteristic 0. No proof below depends on
the wording of the paper.

![Collapse](01_collapse.png)

## 1. What collapse means here

On an orientable surface the orbits of an F-structure of positive rank are circles, so the collapsed part consists of
annuli (or a whole torus) and contributes 0 to the Euler characteristic. A filling of genus g has Euler
characteristic 1 − 2g. Two consequences:

* A filling never collapses as a whole. This is also clear from the known bound Area ≥ π²/2.
* Handles may collapse one by one. The question is whether that saves area.

## 2. The curvature price of genus

Let the filling be smooth up to its rim, with curvature K ≥ −λ. Let β ≥ 0 be the total absolute geodesic curvature
of the rim. A rim that curved the other way at some point would have a shortcut there, so Gauss–Bonnet reads
∫K = −2π(2g − 1) + β. Since ∫K ≥ −λ·Area:

> **Area ≥ (2π(2g − 1) − β) / λ.**

For a geodesic rim, like that of the hemisphere, a counterexample must have curvature below −(2g − 1) somewhere: below
−3 in genus 2, below −5 in genus 3. The bound is empty when β ≥ 2π(2g − 1), and it says nothing about surfaces
with very negative curvature in small regions.

![Curvature price](04_curvature_price.png)

## 3. Near-minimal counterexamples do not collapse

Let I(g) be the least area (infimum) in genus g. Small handles cost little, so I(g) ≤ I(g − 1). Suppose handles do
help at genus g: I(g) < I(g − 1). Take a filling M of genus g with curvature ≤ Λ and

> Area(M) ≤ I(g) + π/Λ, and δ = I(g − 1) − Area(M) > 0.

**Claim.** Every simple geodesic loop in the interior of M, with a corner allowed at its base point, has length
ℓ ≥ min(√3 π/√Λ, √(πδ)).

1. *The loop does not bound a disc.* Cut along it, close the cuts with round hemispheres, and keep the part with
   the rim. This makes no shortcut (see [throats](../throats/README.md)), lowers the genus, and adds at most ℓ²/π. So
   I(g − 1) ≤ Area + ℓ²/π, that is ℓ² ≥ πδ.
2. *It bounds a disc of area D ≤ 3π/Λ.* The loop has one corner, which turns by at most π, so Gauss–Bonnet gives
   ΛD ≥ π. The Bol–Fiala inequality ℓ² ≥ D(4π − ΛD) then gives ℓ² ≥ 3π²/Λ.
3. *It bounds a disc with D ≥ 3π/Λ.* Replace this bubble by a hemisphere. The area falls by D − ℓ²/(2π) and the
   genus stays, so near-minimality gives ℓ² ≥ 4π²/Λ. ∎

![Loop floor](05_loop_floor.png)

So the collapsed part of Cheeger and Gromov's decomposition is empty in the interior at scales below this length. In genus
2, I(1) = 2π by [Bangert–Croke–Ivanov–Katz](https://arxiv.org/abs/math/0405583), so δ is exactly the area gained.

**Limits.** Λ is not bounded in advance: nothing here shows that near-minimal fillings with bounded curvature exist.
The claim leaves out loops that touch the rim. The surgeries create seams that need the usual smoothing.

## 4. A handle that collapses, in closed form

Remove two caps of angular radius ρ from the unit hemisphere and join the holes by the neck of revolution with radius
f(t) = a·cosh(κt), |t| ≤ T. Its curvature is −κ². A C¹ joint needs f(T) = sin ρ and f′(T) = cos ρ, so

> κ² = cos²ρ / (sin²ρ − a²), and the area changes by **4π (1 − cos ρ − a²) / cos ρ** per handle.

* As a → 0 the circles collapse, the curvature tends to −cot²ρ, and the area **rises** by 4π(sec ρ − 1).
* A handle saves area only if its waist is wider than √(1 − cos ρ), just over 1/√2 of the mouth.
* The cost never goes below −ℓ²/π, the surgery bound of section 3.
* A path that enters the neck and returns to the same mouth is no shorter than the arc across the removed cap. So only
  crossing the neck can be a shortcut, and a neck of length at least π is always harmless.

![Handle cost](02_handle_cost.png)

![Collapse film](06_collapse.webp)

## 5. Do the area-saving handles have shortcuts?

For 5 mouth radii and 10 waists, differential evolution moved both mouths and the twist to make the worst shortcut as
small as possible (two seeds each). In all 42 runs that save area (21 parameter pairs)
a shortcut of at least 1.98 mouth radii remains. Runs with no shortcut found cost at least 5.8 ρ² in area.

![Shortcuts](03_shortcuts.png)

**Limits.** This tests one handle, and in genus 1 the conjecture is already a theorem, so it is a check on the
construction and not new evidence. A sampled shortcut is a real path (up to rounding), but a negative value only means that no
sampled path was a shortcut. Several handles that block each other's shortcuts were not tested.

## Reproduce

```bash
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python scripts/bounded_collapse/scan.py 2   # 35 s
.venv/bin/python scripts/bounded_collapse/render.py
.venv/bin/python -m pytest tests/test_bounded_collapse.py
```

Data: [`results/bounded_collapse/scan.json`](../../results/bounded_collapse/scan.json). 3D model:
[`genus2_collapsing.glb`](genus2_collapsing.glb).
In the 3D pictures circle lengths are exact, but the arches are shorter than the true handles.
