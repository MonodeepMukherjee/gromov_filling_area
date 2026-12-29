# Dehn functions against Gromov's filling area bound

**Outcome.** The conjecture stays open for genus ≥ 2, and the lower bounds for it do not move: 6.0289 of 2π for
oriented surfaces, any genus. What is new in this repository is a translation. Gromov's conjecture is a
statement about how cheaply loops in *any* metric space can be filled, so every bound for it becomes a test on Dehn functions:

> If loops of length ℓ in a Riemannian manifold bound oriented surfaces, of any genus, with area below **0.1527 δ² ℓ²**,
> then every such loop has a shortcut that saves more than the factor δ.

The conjecture is the same statement with 1/2π ≈ 0.1592 in place of 0.1527. The metric version is proved in Lean.

![Sweep over δ](00_delta_sweep.gif)

## 1. Two opposite questions

- The **Dehn function** of a space X bounds filling areas from above: δ_X(ℓ) is the least area that is enough to fill
  every loop of length at most ℓ.
- **Gromov's conjecture** bounds a filling area from below: a loop of length ℓ whose points are as far apart in the
  surface as along the loop needs area at least ℓ²/2π.

A loop has **shortcut factor δ** if δ is the largest number with d(a, b) ≥ δ · d_loop(a, b) for all its points. Isometric loops have
δ = 1. A filling of area C ℓ² has **Dehn constant C**. The two questions meet in the inequality C ≥ (constant) · δ².

| Fillings | Constant in C ≥ constant · δ² | Share of 1/2π | Status |
| :-- | :-: | :-: | :-- |
| all compact sets in all metric spaces | 1/8 in μH², that is π/32 ≈ 0.0982 in Riemannian area | 62% | Lean, `DehnFunction.le_fillArea` |
| oriented surfaces of any genus | 6.0289/4π² ≈ 0.1527 | 95.95% | Lean, `DehnSurface.riemannianArea_ge` |
| discs | 1/2π ≈ 0.1592 | 100% | Pu's inequality and the [δ² scaling law](../delta_lipschitz/README.md); on paper |
| surfaces of genus 1 | 1/2π | 100% | the same, with the theorem of Bangert, Croke, Ivanov and Katz; on paper |
| every genus | 1/2π | 100% | **open**: this is Gromov's conjecture |

![Phase diagram](01_phase_diagram.png)

Each point is a disc. Red is impossible for oriented surfaces of every genus. The yellow sliver is all that is left for a counterexample: discs
and genus 1 cannot enter it, genus ≥ 2 might. The bound is sharp for every δ, not only at the hemisphere (section 4).

## 2. What Lean proves

[`DehnFunction.lean`](../../GromovFillingArea/DehnFunction.lean) works in an arbitrary metric space X. A loop of scale s is an
s-Lipschitz map of the circle of length 2π, so its length is at most 2πs. A compact set fills it if the loop is not a retract
of the set. Images of compact surfaces of every genus qualify, so `fillArea` is at most the area of any such surface.

| Theorem | Statement |
| :-- | :-- |
| `le_fillArea` | if d(c a, c b) ≥ κ d(a, b), every filling of c has μH² ≥ κ² π²/2 |
| `le_dehn` | one loop of scale s with shortcut factor δ forces `dehn X s` ≥ (sδ)² π²/2 |
| `exists_shortcut` | if `dehn X s` < (sδ)² π²/2, every loop of scale s has a shortcut of factor δ |
| `exists_uniform_shortcut` | if `dehn X s` ≤ C s² for all s ≥ s₀ and C < π²/2, one δ < 1 works for all loops of scale ≥ s₀ |
| `conjecture_iff_fillArea` | Gromov's conjecture ⇔ `fillArea c` ≥ 8 s² for every isometric loop of scale s in every metric space |
| `le_dehn_of_conjecture` | under the conjecture, a space with an isometric loop of scale s has `dehn X s` ≥ 8 s² |

[`DehnSurface.lean`](../../GromovFillingArea/DehnSurface.lean) has the stronger constant 6.0289 δ² for compact oriented Riemannian
surfaces mapped to X by a 1-Lipschitz map, for loops of length 2π. Other lengths follow by scaling X.

These theorems are short consequences of bounds that were already in the repository (M1, M25, M26). They are a new way to use
those bounds, not an improvement of them.

## 3. What this says about spaces

![Dehn functions](02_dehn_functions.png)

**Large scale (on paper).** Let X be a Riemannian manifold in which every loop of length ℓ ≥ ℓ₀ bounds an oriented surface, of any genus, with
area at most C ℓ², and let C < 0.1527. Then every loop of length at least ℓ₀ has a shortcut of the same factor
δ = √(C / 0.1527) < 1, up to an arbitrarily small error. So there is a bound on the lengths of K-bi-Lipschitz circles for some K > 1,
which is the *strong shortcut property* of Hoda.
*Proof.* Pull the metric of X back to the surface, add a small multiple of any metric to make it positive, and apply M26. A
K-bi-Lipschitz circle has shortcut factor at least 1/K², which is above δ for K near 1. ∎

- **It covers a range that hyperbolicity does not.** By a theorem of Wenger, C < 1/4π ≈ 0.0796 at large scale forces X to be hyperbolic.
  Between 0.0796 and 0.1527 the space need not be hyperbolic, for example the plane itself, but its long loops still have shortcuts.
- **There is no converse.** A small Dehn constant gives shortcuts; a large one proves nothing about them.
- **The plane.** C = 1/4π gives δ ≤ 1/√2 ≈ 0.707 for every loop filled by discs. The round circle has 2/π ≈ 0.637, so the test is not sharp there.
- **The unit sphere** reaches 1/2π exactly at ℓ = 2π, where the great circles appear.

I found no source that states this consequence, but I only ran two searches, so it may well be known.

**A discrete version.** In a square complex with bipartite edge graph, a cycle of length 2n without shortcuts needs n(n − 1)/2 squares in every
oriented genus, for n ≤ 7 ([M11](../../GromovFillingArea/SquareHemisphere.lean)). The Dehn function of ℤ² at length 2n is ⌊n²/4⌋, which is smaller for
every n ≥ 3 and equal at n = 2. So the unit square is the only cycle without shortcuts, for those n. The enumeration
of all lattice polygons up to length 16 agrees:

| n | polygons | most squares | needed without shortcuts | best shortcut factor |
| :-: | :-: | :-: | :-: | :-: |
| 2 | 1 | 1 | 1 | 1 |
| 3 | 2 | 2 | 3 | 1/3 |
| 4 | 7 | 4 | 6 | 1/2 |
| 5 | 28 | 6 | 10 | 1/2 |
| 6 | 124 | 9 | 15 | 3/5 |
| 7 | 588 | 12 | 21 | 3/7 |
| 8 | 2938 | 16 | 28 (not proved in every genus) | 1/2 |

![All polygons of length 14](06_lattice_polygons.png)

## 4. The cheapest disc for each δ, as a linear programme

Take a rotationally symmetric disc with rim length 2π, and let f be the radius of the level circle at distance r from the centre, increasing from 0 to 1.
Describe the disc by w = dr/df. A geodesic between rim points with Clairaut constant c has

> swept angle φ(c) = 2 ∫ w c / (f √(f² − c²)) df,  length L(c) = 2 ∫ w f / √(f² − c²) df,  and area = 2π ∫ w f df.

All three are **linear in w**. So the least area with L(c) ≥ δ φ(c) for all c, and diameter 2R ≥ δπ, is a linear programme.

![Extremal domes](03_extremal_domes.png)

> **Proposition (on paper).** For discs in this class the least area is 2πδ². It is approached by a hemisphere of radius δ with a thin collar.

**Proof.** Give the constraint at c the weight 2 dc for 0 < c < δ, and the diameter constraint the weight 2δ. The total weight on w df is then

- 4 (πf/2 − δ) + 4δ = 2πf for f ≤ δ;
- 4f (arcsin x + x √(1 − x²)) with x = δ/f, for f > δ. This is at most 2πf, because arcsin x + x √(1 − x²) increases to π/2 at x = 1.

So area ≥ 2δ · 2R + ∫ 2 (L − δφ) dc ≥ 2δ · δπ = 2πδ². The hemisphere of radius δ has φ = π and L = δπ for every c, which gives equality. ∎

The class asks L ≥ δφ also of geodesics with φ > π, which are not shortest paths. The bound for all discs needs Pu's
inequality instead. The proof was read off the numerical dual solution, whose total weight up to c has slope 2 and stops at c = δ:

![Linear programme](05_linear_programme.png)

At 17 values of δ from 0.2 to 0.99 the computed optimum is within 0.001% of 2πδ². At δ = 1 the discrete problem has no solution, since a profile of
finite slope always has tiny shortcuts near the rim.

![Shortcut landscape](04_shortcut_landscape.png)

For discs of constant curvature the shortcut factor stays below the ceiling √(2πC) and meets it only at the hemisphere.

**Check.** 6,000 random rotational discs reach at most 98.8% of the bound, as they must. An earlier version of the code reported 150%: it sampled the
geodesics too coarsely and missed those near φ = π. It now samples inside every grid cell and interpolates there, and agrees with the closed
formulas for caps, hyperbolic discs and cones to 1.4 · 10⁻⁸.

## 5. What this does not do

- It does not prove or refute the conjecture, or raise a constant. `conjecture_iff_fillArea` shows that the Dehn version is exactly as hard.
- The computations are for discs, where the answer is known. No surface of genus ≥ 2 was searched here.
- The Lean definition of `fillArea` uses compact sets that do not retract to the loop. For a loop that crosses itself every compact set
  containing it qualifies, so the value can be smaller than the area of a surface. The lower bounds stay true.

## Reproduce

```bash
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/dehn/dehn_data.py   # results/dehn, under a minute
python3 scripts/dehn/render.py                                                # figures
python3 -m pytest tests/test_dehn.py
```

## Sources

- M. Gromov, *Filling Riemannian manifolds*, J. Differential Geom. 18 (1983).
- V. Bangert, C. Croke, S. Ivanov, M. Katz, *Filling area conjecture and ovalless real hyperelliptic surfaces*, GAFA 15 (2005).
- S. Wenger, *Gromov hyperbolic spaces and the sharp isoperimetric constant*, Invent. Math. 171 (2008), [arXiv:math/0609310](https://arxiv.org/abs/math/0609310).
- N. Hoda, *Strongly shortcut spaces*, Algebr. Geom. Topol. 24 (2024), [arXiv:2010.07400](https://arxiv.org/abs/2010.07400).
