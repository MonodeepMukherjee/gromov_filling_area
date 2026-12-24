# Flat slices of the cross-polytope against the filling area conjecture

**Outcome.** The proposal does not give a counterexample. Carried out exactly, it leads back to the
round hemisphere, from below, with area tending to 2π. Gromov's conjecture stays open.

1. **The targets are out of reach.** No filling has Busemann–Hausdorff (BH) area π: every filling has
   at least π³/8 (Lean). No oriented piecewise linear filling comes near π³/8 either: BH area is at
   least Holmes–Thompson (HT) area, which is at least 3π/2 (Lean). For discs, such as a dome, the sharp
   bound 2π is Ivanov's theorem.
2. **The construction has a floor in every genus.** A surface in ℓ₁ⁿ over the cube curve, the circle's
   copy with 2n corners, has HT area at least **2π(1 − 1/n)**. Handles and crosscaps do not help.
3. **The dome can be written down.** An explicit dome in ℓ₁ⁿ attains this floor for every n. Its tangent
   plane at the top is exactly the equally tilted slice of the proposal.
4. **The limit is sharp.** A surface of any genus that maps to L¹ without increasing distances, and
   whose rim maps isometrically, has area at least 2π. The hemisphere is such a surface.

![Domes](00_domes.png)

## The proposal, claim by claim

| Claim | Verdict |
| :--- | :--- |
| The slice is a centrally symmetric 2n-gon | correct for a generic plane. For the equally tilted plane it is regular |
| It tends to a disc of radius √(π/2n) | correct for a **random** plane. For the **equally tilted** plane the radius is π/√(8n), which is 11% smaller |
| Its rim has length 2π in its own norm | only in the limit. The length is 4n·sin(π/2n) for odd n and 4n·tan(π/2n) for even n: 8 for n = 2 and 6 for n = 3 |
| Scaled to rim length 2π, its BH area is π | the formula 4π³/L² is right. It gives π only if L = 2π. For n = 2, 3, 4 it gives 1.938, 3.445, 2.824 |
| Its diameter is π, as for the circle | **false**. The diameter is 4π/L, between π/2 and 2π/3. All antipodal pairs are too close, not only the other pairs |
| A slight bend removes the shortcuts | **false**. Opposite points must move from at most 2.09 to 3.14 apart. This takes the whole hemisphere |
| Every tangent plane stays a slice of the cross-polytope | correct for any surface in ℓ₁ⁿ. This is what gives the floor |
| BH area falls to π³/8, and to about 3.14 in higher dimensions | **false**. These are the BH and HT areas of the flat square, n = 2. Both rise with n, towards 2π |

A flat disc could also be made large enough for the circle: antipodal points at distance π force radius at
least π/2, so the BH area is at least π³/4 ≈ 7.75, above 2π
([Lean](../../GromovFillingArea/CrossPolytopeTargets.lean): `flat_disc_area`).

![Flat slices](01_flat_slices.png)

The effect that Burago and Ivanov found is real, but it is a different one: it concerns HT area and
surfaces whose rim runs several times round the circle. This repository computes it in
[finsler](../finsler/README.md). There the saving is 6.6% per turn.

## Area is a sum of shadows

Let a tangent plane of a surface in ℓ₁ⁿ have rows a₁, …, aₙ, so that its norm is Σ |⟨aᵢ, v⟩|. The polar of
its unit ball is the zonogon Σ [−aᵢ, aᵢ], of area 4 Σ_{i<j} |aᵢ∧aⱼ|. The HT density is this area over π, so

> **HT(S) = (4/π) · Σ_{i<j} area of the shadow of S on the (i, j) plane, counted with multiplicity.**

By the Blaschke–Santaló inequality, BH ≥ HT, with equality only for ellipses.

## The floor

Let e = π/n. The cube curve γₙ switches the coordinates on one after the other, from 0 to e, and then off
again in the same order. It has length 2π. Among its points at rim distance d, the ℓ₁ distance is at
least (1 − 1/n)·d, with equality for the midpoints of opposite edges.

> **Theorem.** Every compact surface in ℓ₁ⁿ with rim γₙ, of any genus, orientable or not, has
> BH ≥ HT ≥ 2π(1 − 1/n).

*Proof.* The shadow of γₙ on each coordinate plane runs once round a square of side e. By degree mod 2
the shadow of the surface covers this square. There are n(n − 1)/2 squares, and
(4/π)·(n(n − 1)/2)·(π/n)² = 2π(1 − 1/n). ∎

At finite n the rim is not isometric. Enlarging the surface by 1/(1 − 1/n) repairs this and multiplies
the area by (1 − 1/n)⁻². The result is at least 2πn/(n − 1), which is **above** 2π for every n.

![Shadows](03_shadows.png)

## The dome

For a point p of the hemisphere let sᵢ(p) be its signed distance from the great circle whose normal is
the rim point at longitude iπ/n. Put

> Dₙ(p)ᵢ = ½ (π/n + sᵢ₊₁(p) − sᵢ(p)),  i = 0, …, n − 1.

This is the measure of the great circles, with normal in the i-th lune, that separate p from a base
point. By Crofton's formula Dₙ is 1-Lipschitz, so its BH area is at most 2π. Its rim is γₙ, and it covers
every shadow square exactly once. So its HT area **equals** the floor, and its BH area lies between the
floor and 2π. At the top its rows are n equal vectors at equal angles: the regular 2n-gon.

| n | 2 | 3 | 4 | 6 | 8 | 12 | 24 | 64 |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| HT of the dome = floor | 3.1416 | 4.1888 | 4.7124 | 5.2360 | 5.4978 | 5.7596 | 6.0214 | 6.1850 |
| BH of the dome | 3.8758 | 4.7294 | 5.1309 | 5.5213 | 5.7134 | 5.9042 | 6.0939 | 6.2122 |
| BH, best descent | 3.8758 | 4.7087 | 5.1107 | 5.5092 | 5.7088 | 5.9094 | | |
| BH of n(n−1)/2 flat squares | 3.8758 | 5.1677 | 5.8137 | 6.4596 | 6.7826 | 7.1056 | 7.4286 | 7.6305 |

![Area against n](02_area_climbs.png)

For n = 3 the surfaces can be drawn.

![In the cube](04_cube_n3.png)

## The limit: every surface that maps to L¹

> **Theorem.** Let M be a compact surface with a Riemannian or reversible Finsler metric and one boundary
> circle of length 2π, of any genus, orientable or not. If a 1-Lipschitz map Φ: M → L¹ is isometric on the
> rim, then BH(M) ≥ HT(M) ≥ 2π.

*Proof.* Averaging over a finite partition is a 1-Lipschitz map L¹ → ℓ₁ⁿ. By compactness of the rim we can
choose it so that the rim curve γ keeps all distances up to ε. HT area does not increase, so work in ℓ₁ⁿ.

A *cut* is a set {γᵢ > s} of rim points. Let ν be the measure ds, summed over i, on the cuts that are
neither empty nor full.

1. The ℓ₁ distance of two rim points is the measure of the cuts that separate them. The length of γ is
   the integral of the number of end points. So ν ≤ π in total, and ν ≥ π − ε.
2. Cuts with four or more end points have measure at most ε. The other cuts are arcs. Averaging over
   antipodal pairs, the mean of 1 − (length of the shorter side)/π has integral at most ε. So all but
   measure O(√ε) of the cuts are half circles up to an error π√ε.
3. Cuts with an end point in a given arc have measure at most the length of the arc. So almost all pairs
   of cuts are linked: their end points alternate on the rim. The exceptions have measure O(√ε).
4. A linked pair (i, s), (j, t) means that the curve (γᵢ, γⱼ) runs once round the point (s, t). The shadow of
   M covers this point, by degree mod 2. Cuts of the same coordinate are nested, never linked.

So HT(M) ≥ (4/π)·½·(π² − O(√ε)). Let ε → 0. ∎

The hemisphere satisfies the hypothesis, by Crofton's formula, with area 2π. Two consequences:

- **Gromov's bound holds in every genus for metrics that embed isometrically in L¹.** A counterexample
  has to be a surface whose rim map to L¹ has no 1-Lipschitz extension.
- If the rim map extends with Lipschitz constant c, then the area is at least 2π/c².

This does not prove the conjecture. Lipschitz maps into L¹ need not extend with constant 1. The argument is
short integral geometry in the spirit of Crofton's formula. A brief search did not turn up this
statement, which is no evidence that it is new. It has not been refereed.

## Descents

56 descents tried to get below the floor: n = 2, …, 12, from discs and from shaken surfaces with one or
two handles, a Klein handle, a crosscap, or a handle and a crosscap. None did. All ended between 0% and
0.34% above it.

![Descents](05_descents.png)

![Trade-off](06_tradeoff.png)

## In Lean

[`CrossPolytopeFloor`](../../GromovFillingArea/CrossPolytopeFloor.lean) and
[`CrossPolytopeTargets`](../../GromovFillingArea/CrossPolytopeTargets.lean) contain no `sorry` and use only
`propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Statement |
| :--- | :--- |
| `ht_ge_shadows` | HT density ≥ (2/π) Σᵢⱼ \|aᵢ∧aⱼ\| for every norm that dominates the ℓ₁ norm of the rows |
| `htArea_ge_flux` | HT area ≥ (2/π) Σᵢⱼ \|flux of the rim in the (i, j) plane\|, any genus |
| `htArea_ge_floor` | HT area ≥ 2π(1 − 1/n) if the rim maps to the cube curve |
| `floor_tendsto`, `floor_repaired` | the floors tend to 2π, and are above 2π after the repair |
| `pi_lt_bh_area` | (π/4)·μH² > π for every `IsometricFilling` |
| `flat_disc_area` | a flat disc of radius at least π/2 has BH area at least π³/4 > 2π |

## Limits

- The Lean floor covers **oriented** piecewise linear surfaces whose rim has exactly 2n corners. The
  versions for crosscaps, for Lipschitz surfaces and for L¹ are proved on this page only.
- BH ≥ HT (Blaschke–Santaló) is used on paper. It is not formalised here.
- BH areas of the dome come from quadrature, and the best descents are upper bounds, not minima.
- Excluding π³/8 uses an orientation. For non-orientable fillings outside L¹ only BH ≥ π³/8 is known here.

## Reproduce

```bash
.venv/bin/python3 -m pytest tests/test_cross_polytope.py
```

```bash
.venv/bin/python3 scripts/cross_polytope/slices.py && .venv/bin/python3 scripts/cross_polytope/domes.py
```

```bash
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/cross_polytope/minimise.py
```

```bash
python3 scripts/verify_and_log.py GromovFillingArea.CrossPolytopeFloor GromovFillingArea/CrossPolytopeFloor.lean me
```

Figures come from `scripts/cross_polytope/fig_*.py`. Data: [`results/cross_polytope`](../../results/cross_polytope).
On Linux the memory guard counts cached library files, and can stop the axiom audit at its 4 GB cap although
the build succeeded. Running it again with a cold file cache helps.

## References

- M. Gromov, *Filling Riemannian manifolds*, J. Differential Geom. 18 (1983).
- S. Ivanov, *Filling minimality of Finslerian 2-discs*, arXiv:0910.2257.
- D. Burago, S. Ivanov, *On asymptotic volume of Finsler tori, minimal surfaces in normed spaces, and
  symplectic filling volume*, Ann. of Math. 156 (2002).
- M. Cossarini, *Discrete surfaces with length and area and minimal fillings of the circle*,
  arXiv:2009.02415.
