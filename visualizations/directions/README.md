# Five directions, tested

**Outcome.** The conjecture stays open. Direction 1 produced a better lower bound; the other four
produced exact limits or small exact values.

| Direction | Result | Kind of evidence |
| :-- | :-- | :-- |
| 1. Calibrations with the true pointwise constant | **Area ≥ 5.91708** (94.17% of 2π) for oriented fillings of every genus | proof below + computer certificate; **≥ 5.917 proved in Lean** |
| 2. Genus and gradient directions | genus g ≥ 1 allows at most 4g blocks; genus = block-interchange distance | proof below, checked for N ≤ 7 |
| 2. Constant weights with genus known | at most 6.073, 5.930, 5.484 for genus 0, 1, 2 with 32 anchors | explicit measures, floating point |
| 3. Santaló with an optimised scattering map | the relaxation bottoms out at 2π(4√2 − 5) ≈ 4.127, or at 0 with fewer constraints | explicit maps + linear program |
| 4. Extremal length of orientation-reversing loops | least area 1.18 to 2.31 times RP² in 12 conformal classes with handles; no counterexample | numerics on coarse meshes |
| 5. Triangle fillings of short cycles | 1, 4, 5, 10, 13, 20, 21 triangles for n = 3, …, 9, over all surfaces | exact integer programs (solver, no separate proof check) |

The bound 5.917 of direction 1 is proved in Lean
([`TorusBound.filling_area_ge`](../../GromovFillingArea/TorusBound.lean)); a later
[refinement](../polyhedral/README.md) proves 6.0289. The other results are not
formalised, and nothing here is refereed.

![Bounds](01_bounds.png)

## 1. Calibrations with the true pointwise constant

**Statement.** Every compact oriented Riemannian surface that fills the circle of length 2π without
shortcuts has area at least **5.91708**.

**In Lean.** `TorusBound.filling_area_ge` proves the bound 5.917: `M` is a compact orientable C¹ surface
with a continuous Riemannian metric, and its boundary is an isometric image of the circle of length
2π. Area is π/4 times Mathlib's `μH[2]`. All 265,720 boxes are checked by the Lean kernel
through 5,659 integer certificates, one per symmetry class, with only the axioms `propext`,
`Classical.choice` and `Quot.sound`. [`verify/Headline.lean`](../../verify/Headline.lean), item 8,
states the theorem with every hypothesis written out, and
`scripts/directions/torus_lean/run.sh` regenerates the certificates.

For comparison: Züst proves 11π²/20 ≈ 5.428 and gives 5.535 as numerical evidence. This repository's
version of his program reached 5.577 (n = 10), and later [5.652 (n = 16)](../zust_lp/README.md), where a proof shows
that it cannot approach 2π. A web preprint
([Hexagon 2611.01488](https://hexagonmath.org/2611.01488v1)) claims 6.131, but describes itself as
AI-generated and unchecked, and we do not rely on it. We found no other larger bound; that describes
our search, not a proof of priority.

**Proof.** Let pᵢ = iπ/n for 0 ≤ i < n, with antipodes pᵢ′. Put
gᵢ = ½(d(·, pᵢ) − d(·, pᵢ′) + π) and uᵢ = (n/π)(gᵢ − π/2).

1. gᵢ is 1-Lipschitz and equals d(·, pᵢ) on the rim. The point u lies in
   Eₙ = {u : |uᵢ − uᵢ₊₁| ≤ 1, uₙ = −u₀}, whatever M is.
2. Cut the range of the uᵢ into cells and let Wₖ(s, t) be constant on products of cells. Put
   ω = Σ_{i<j} W_{j−i}(uᵢ, uⱼ) duᵢ∧duⱼ. Each term is pulled back from a plane by a Lipschitz map, so its
   integral over M depends only on the rim curve, which goes once round the rectangle
   Rₖ = {|s − t| ≤ k, |s + t| ≤ n − k}, k = j − i. Hence ∫ω = Σₖ (n − k) ∫_{Rₖ} Wₖ.
3. At almost every point the gradients of the gᵢ are vectors of length at most 1. The density of ω is
   linear in each of them, so it is at most (n/π)² times the maximum over unit vectors,
   C = max over boxes and angles of Σ_{i<j} W_{j−i} sin(θⱼ − θᵢ).
4. Therefore Area(M) ≥ (π/n)² · Σₖ (n − k) ∫_{Rₖ} Wₖ / C.

Points where some uᵢ lies on a cell boundary do no harm: duᵢ = 0 almost everywhere there, and the
remaining coordinates still lie in a box that meets the interior of Eₙ.

**What is new compared with Züst's program.** That program demands W ≥ 0 and ΣW ≤ 1, which treats all
sines as 1 at once. They cannot be. Using the true maximum gives a linear program with infinitely many
cuts, one per box and choice of angles. The maximum is a quadratic form on a product of circles, and
the semidefinite bound H ⪯ D (D diagonal, C ≤ tr D) certifies it. Asking for the certificate instead of
the true maximum costs at most about 0.001 here.

| Anchors n | Mesh | Boxes | Certified bound | Share of 2π |
| :-: | :-: | :-: | :-: | :-: |
| 2 | 1 | 4 | 4.93480 | 78.54% |
| 3 | 1/2 | 62 | 5.29324 | 84.24% |
| 4 | 1 | 40 | 5.39128 | 85.80% |
| 4 | 1/2 | 312 | 5.53351 | 88.07% |
| 4 | 1/4 | 3,280 | 5.56931 | 88.64% |
| 5 | 1† | 122 | 5.59050 | 88.98% |
| 5 | 1/2 | 1,562 | 5.66849 | 90.22% |
| 5 | 1/4 | 29,524 | 5.70699 | 90.83% |
| 6 | 1 | 364 | 5.64338 | 89.82% |
| 6 | 1/2 | 7,812 | 5.76198 | 91.70% |
| 6 | 1/4 | 265,720 | 5.79945 | 92.30% |
| 7 | 1† | 1,094 | 5.74845 | 91.49% |
| 7 | 1/2 | 39,062 | 5.82477 | 92.70% |
| 8 | 1 | 3,280 | 5.77453 | 91.90% |
| 8 | 1/2 | 195,312 | 5.87630 | 93.52% |
| 9 | 1† | 9,842 | 5.84449 | 93.02% |
| 10 | 1 | 29,524 | 5.85858 | 93.24% |
| 11 | 1† | 88,574 | 5.90780 | 94.03% |
| 12 | 1 | 265,720 | **5.91708** | 94.17% |

† The two end cells have half width.

![Convergence](02_convergence.png)

Each value is optimal for its n and grid up to about 10⁻³. The increments shrink. Fits of the mesh 1
values in 1/n, in 1/n² or geometrically give limits from about 6.05 to 6.2, so the data do not
decide whether this family reaches 2π.

**Check.** [`verify_torus.py`](../../scripts/directions/verify_torus.py) shares no code with the solver.
It rounds the weights to multiples of 2⁻³⁰, lists all boxes without using symmetry, computes the areas in
rational arithmetic, and proves D + 10⁻⁹ − H ≥ 0 for each box by a floating-point Cholesky factorisation
whose rounding error is far below the 5·10⁻¹⁰ kept in reserve. It then integrates ω over the round
hemisphere point by point: the integral agrees with Stokes to within 2·10⁻³, and the density never exceeds 1.

![Weights](03_weights.png)
![Hemisphere](04_hemisphere.png)

On the hemisphere the density is close to 1 in the whole interior. Nearly all of the loss sits in a collar
between neighbouring anchors, where two anchors span almost no area, and the collar narrows as n grows.
That is a hint that the limit could be 2π, and says where a proof would have to work.

**Constant weights need no Lasserre hierarchy.** If W does not depend on the uᵢ, averaging over rotations
makes the form circulant, so its maximum over unit vectors is its largest eigenvalue, attained at a
wrapped map p ↦ kp. Setting all odd eigenvalues to 1 gives exactly 14ζ(3)/π ≈ 5.357, the
Chen–Li–Zhong constant. So the continuum limit of constant weights is known, and only
position-dependent weights can go further.

## 2. Genus and gradient directions

Take a point x with distinct directions of shortest paths to N rim points. The star and the rim form a
ribbon graph in M. If its genus is g and it has F inner faces, Euler's formula gives F = N − 2g.

- **Block count.** Where neighbouring rim points have neighbouring directions, the face is a triangle.
  Merge such points. Then every inner face has at least two of the N corners at x, so
  2(N − 2g) = 2F ≤ N, which means N ≤ 4g. Hence for g ≥ 1 the directions are the rim order with **at most 4g blocks rearranged**.
- **Distance.** F is the number of cycles in Christie's graph of the permutation, so g is the least number of block
  interchanges that sorts the order. A breadth-first search confirms this for all orders with N ≤ 7.

![Stars](05_stars.png)

An earlier script here, `genus_config_lp.py`, samples at most 2g + 2 blocks. That is right for genus 1
but too few from genus 2 on.

**Constant weights cannot use this fully.** By duality, a measure on direction maps of genus ≤ g with the
moments of the round rim limits every choice of constant weights. In genus 0 the limit is 2π as N → ∞.
In genus 1, where the conjecture is a theorem, the value is 5.930 at N = 32. Its distance to the genus 0
value falls from 0.215 (N = 16) to 0.143 (N = 32), so genus 1 may or may not be recovered in the limit.
From genus 2 on the gain over no constraint is small. Values for genus 3 and 4 are in the data, but the
search for them was weaker.

![Genus](06_genus.png)

**Open next step.** Combine both: position-dependent weights with the genus constraint. That needs
the 2n true distance functions instead of the gᵢ, because the gradient of gᵢ is not a direction.

## 3. Santaló with an optimised scattering map

With u the sine of the angle to the normal, the area is at least (1/2π)∫τ ds du, and τ ≥ d(s, s′).

- **Measure preservation only:** the map (s, u) ↦ (s, −u) returns every chord to its start. Value 0.
- **Exactness as well:** dτ = u′ds′ − u ds. For s′ = s + ρ(u) this gives τ(u) = τ(0) + ∫₀ᵘ v ρ′(v) dv. If
  the chord through the centre joins antipodes, ρ(0) = π, the least value is 2π(4√2 − 5) ≈ 4.127, with one
  jump at u = √2 − 1. The linear program agrees to six digits. Without that condition the value is 0.

So this route needs input beyond the scattering map, namely that τ comes from an actual surface. The
closed form minimises over one-jump maps; that nothing beats them is the linear program's finding.

![Santaló](07_santalo.png)

## 4. Extremal length

Pu's inequality says extremal length π/2 for RP². For N = RP² with handles, the route needs at most π/2 in
every conformal class, that is, least area at least that of RP². We fixed the class (discs of radius r cut
out of the round RP² and glued in pairs) and solved the convex problem for the conformal factor.

| | r = 0.08 | r = 0.15 | r = 0.30 |
| :-- | :-: | :-: | :-: |
| one handle, discs 0.8 apart | 1.18 | 1.24 | 1.51 |
| one handle, 1.57 apart | 1.53 | 1.64 | 1.84 |
| one handle, 2.34 apart | 1.93 | 2.10 | 2.31 |
| two handles, 0.8 apart | 1.43 | 1.57 | 2.10 |

All ratios exceed 1 and fall as the discs shrink. This agrees with the eleven models in
[geomodels](../geomodels/README.md), and is not a proof: these are 12 classes on meshes of 600 to 750
points. Edge paths overestimate lengths, so each value is divided by the same computation without handles.

![Extremal length](08_extremal_length.png)

## 5. Triangle fillings and existence of minimisers

Every triangulated filling of the cycle Cₙ maps to the Helly hull of Cₙ, the smallest graph containing it
into which distance-preserving maps always extend. So the least number of triangles over surfaces of every
genus is the least size of a 2-chain in one finite complex, and any chain glues back to a surface.

| n | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| oriented surfaces | 1 | 4 | 5 | 10 | 13 | 20 | 21 | 30 to 32 |
| all surfaces | 1 | 4 | 5 | 10 | 13 | 20 | 21 | 26 to 32 |
| rational chains | 1 | 4 | 5 | 10 | 13 | 56/3 | 21 | 30 |

For n ≤ 9 the optimum found is a disk, and allowing non-orientable surfaces saves nothing. At n = 8 rational
chains are cheaper than surfaces, so a proof for surfaces has to use integrality.

![Triangles](09_triangles.png)

**On Müller's claim.** The withdrawal notice of [arXiv:2009.03172](https://arxiv.org/abs/2009.03172) says
that its second assertion is wrong, not only unproved. The statement that a filling of volume below 2π
would not be attained should not be used. Existence of minimisers (Züst's Question 1.2) was not tested.

## Limits

- The bound in 1 is for oriented Riemannian fillings. The weights take negative values and the argument
  uses Stokes, so non-orientable surfaces are not covered.
- The certificate checks a computation; the reduction in steps 1 to 4 is a short proof that nobody else
  has reviewed.
- `results/attack1_rank2_gram.md` in this repository lists "6.283 for all g" for a constant-weight
  method. That contradicts the 14ζ(3)/π limit above and should not be cited.

## Reproduce

```bash
python3 scripts/directions/verify_torus.py results/directions/torus_n*_m*.json
```

```bash
python3 -m pytest tests/test_directions.py
```

```bash
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/directions/torus_calibration.py 7 --mesh 1/2 --save
```

The other scripts are `genus_calibration.py`, `santalo_relaxation.py`, `extremal_length.py`,
`triangle_filling.py` and `figures.py` in [`scripts/directions`](../../scripts/directions). Data:
[`results/directions`](../../results/directions). `cvxpy`, `clarabel` and `networkx` are needed as well.

## References

- R. Züst, *Examples of absolutely minimal polyhedral chains in maximum norm spaces*, [arXiv:2610.29593](https://arxiv.org/abs/2610.29593).
- L. Chen, X. Li, Y. Zhong, *A Fourier approach to Gromov's filling area conjecture*, [arXiv:2609.08251](https://arxiv.org/abs/2609.08251).
- J. Briggs, C. Wells, *A discrete view of Gromov's filling area conjecture*, [arXiv:2602.17859](https://arxiv.org/abs/2602.17859).
- D. A. Christie, *Sorting permutations by block-interchanges*, Inform. Process. Lett. 60 (1996).
