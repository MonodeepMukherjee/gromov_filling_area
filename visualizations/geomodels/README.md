# Eleven geometric models against the filling area conjecture

**Outcome: no counterexample and no proof.** The conjecture remains open for genus ≥ 2. All
numbers here are floating-point numerics, not Lean theorems.

![summary](summary.png)

## What is measured

Glue antipodal boundary points of a genus-g filling M of the 2π circle. The result is a closed
non-orientable surface N with χ(N) = 1 − 2g (odd), Area(N) = Area(M), and every
orientation-reversing loop of length ≥ π. So the conjecture follows from

> (\*) ρ(N) = Area(N) / ((2/π)·sys_rev(N)²) ≥ 1 for every closed N with χ(N) odd,

with equality for the round RP² (the hemisphere). A surface with ρ < 1 would refute (\*). It would
refute the conjecture itself only after checking that N also cuts open to an isometric filling.

Graph distances over-estimate distances, so sys_rev is over-estimated and the printed ρ errs on
the low side for the triangulated surface. That is why the round sphere shows up as 0.996–0.9995
on coarse meshes; its exact value is 1.

## Results

| # | Model | Smallest ρ, genus 1 | Smallest ρ, genus 2 | Finding |
| :-: | :--- | :-: | :-: | :--- |
| 1 | [Odd zero sets in S³](a01_odd_s3.png), including a Lawson-type genus-4 cover | 1.54 | 1.93 | sys_rev ≥ π is automatic. Crofton gives ρ ≥ 1 whenever sys_rev = π. |
| 2 | [Centrally symmetric bodies with tunnels](a02_tunnels.png) | 1.19 | 1.30 | Thin tunnels are best, close to the grid scale. |
| 3 | [Hyperbolic gluings, glide reflections](a03_hyperbolic.png) | 2.32 | 2.31 | Constant negative curvature is far from optimal. |
| 4 | [All flat pairings of 2k-gons, k ≤ 5](a04_flat_gluings.png) | 1.76 | 12.09 | One-vertex gluings are bad: a side is already a reversing loop. |
| 5 | [Flip-annealed triangulations](a05_triangulations.png) | 1.70 | 1.63 | Finds the hemi-icosahedron (1.088) at genus 0. T = 80 is under-annealed. |
| 6 | [Zero-area slit handles](a06_slits.png) | 1.003 | 1.010 | Tends to 1, but only as the handle degenerates (see below). |
| 7 | [Real (3,3) curves in S²×S²](a07_real_curves.png) | – | 2.23 | Generic genus-4 complex structures. Refinement had not converged. |
| 8 | [Non-orientable regular maps](a08_regular_maps.png) | – | 2.29 | High symmetry does not help. |
| 9 | [Curvature sweep of one polygon](a09_curvature_sweep.png) | 1.83 | 2.34 | Re-gluing the hemisphere's equator gives exactly 1, 4, 25 for genus 0, 1, 2. |
| 10 | [Berger spheres and ellipsoids](a10_berger.png) | 1.73 | 2.16 | In both families the round metric is the best one tested. |
| 11 | [Spherical Lipschitz certificates](a11_certificates.png) | – | – | A proof route, with an exact obstruction (see below). |

## The two results worth following up

**Slit handles (6).** Glue two slits of the hemisphere crosswise: the genus rises by one and the
area does not change. The least shortening of the reversing systole found is about the distance
between the slits (1.01, 0.52, 0.26, 0.15 slit lengths at gaps 1, 0.5, 0.25, 0.125). A free
handle would have made a counterexample plausible; none was found. Proving
`π − sys_rev ≥ const · gap` for one slit pair looks like a tractable lemma.

**Sphere maps (11).** If the orientation cover X has an odd λ-Lipschitz map to a round sphere and
χ(N) is odd, then w₁(N)² ≠ 0, so N meets almost every codimension-2 projective subspace and
Crofton gives Area(N) ≥ 2π/λ². On all 12 surfaces tested the best λ found was π/sys_rev to within
0.04%, which would give (\*) for them (checked on 48–64 sample points only, so not a proof).
It cannot work for every surface. Take a hub c with d(c, xᵢ) = π/4 and d(xᵢ, −xⱼ) = π/2 for three
points xᵢ: the displacement is π, but an odd 1-Lipschitz map would make the xᵢ orthonormal and
force |c|² ≥ 3/2. The best constant drops to 0.84 with 3 arms and tends to 0.676. Open question:
can a surface with ρ near 1 contain such a hub?

## Limits

- Each search is small (about a minute; model 5 takes three) and samples its family. "Smallest ρ"
  means smallest found, not the infimum.
- Models 3, 4 and 9 use regular polygons only, and for genus 2 model 9 samples 150 pairings.
- Model 2's tunnels are only a few grid cells wide.

## Reproduce

```bash
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/geomodels/a06_slit_handles.py
```

Scripts are in [`scripts/geomodels`](../../scripts/geomodels), raw data in
[`results/geomodels`](../../results/geomodels).
