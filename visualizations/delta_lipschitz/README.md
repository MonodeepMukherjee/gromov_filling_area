# δ-Lipschitz fillings: allowing shortcuts changes the constant by exactly δ²

**Outcome.** Gromov's conjecture stays open for genus ≥ 2. What is settled here is the δ-Lipschitz version of it: its
best constant is exactly δ² times the original one, in every genus. So the relaxed problem is exactly as hard as the
original, for every δ. It cannot give a proof by itself. It does carry every known bound over to surfaces with
shortcuts, and it gives a simpler test for counterexamples.

![Sweep over δ](00_delta_sweep.gif)

## 1. The problem

Let M be a compact surface whose rim is a circle of length 2π, and let 0 < δ ≤ 1. M is a **δ-Lipschitz filling** if
shortcuts through M save at most the factor δ:

> d_M(a, b) ≥ δ · d_circle(a, b) for all rim points a, b.

For δ = 1 this is Gromov's condition. Write Φ_g(δ) for the infimum of the areas of such surfaces of genus g.
Gromov's conjecture says that Φ_g(1) = 2π for all g.

The notion is studied in *A discrete view of Gromov's filling area conjecture*
([arXiv:2602.17859](https://arxiv.org/abs/2602.17859)). Corollary 3.4 there gives area ≥ (√3/16) δ³ℓ² for every compact
Riemannian surface whose rim is a circle of length ℓ, that is (√3π²/4) δ³ ≈ 4.27 δ³ here. The definition above is the one used
there. The authors use δ < 1 only as a tool: they need approximate fillings to pass from triangulations to surfaces.

## 2. The scaling law

> **Theorem.** Φ_g(δ) = δ² Φ_g(1) for every genus g and every δ in (0, 1], for orientable and for non-orientable surfaces.

![Frilled hemispheres](01_ruffled_hemispheres.png)

**Proof.** A collar is an annulus with metric ds² + ρ(s)² dθ², 0 ≤ s ≤ w, glued to the rim. Its area is at most 2πw·max ρ, so
it tends to 0 with w.

- *Φ_g(1) ≤ Φ_g(δ)/δ² (repair).* Let M be a δ-filling. Enlarge it by the factor 1/δ. Its rim now has length 2π/δ, and
  rim points are at least d_circle apart. Glue on a collar with ρ falling from 1/δ to 1. The new rim has length 2π. Take a path between
  two new rim points. Inside the collar its length is at least the angle it covers, because ρ ≥ 1. Each part inside M is at
  least as long as the arc between its ends. By the triangle inequality there is no shortcut. The
  area is area(M)/δ² plus as little as we like.
- *Φ_g(δ) ≤ δ² Φ_g(1) (shrink).* Shrink an isometric filling by δ and glue on a collar with ρ rising from δ to 1. The same argument
  with ρ ≥ δ gives distances of at least δ · d_circle.

Collars do not change genus or orientability. ∎

**A version without surgery, proved in Lean.** Send a point x of M to the function

> P(x)(a) = min over rim points b of ( d_circle(a, b) + d_M(x, b)/δ ).

This map is 1/δ-Lipschitz for the sup norm, and on the rim P(b) is the distance function of b. So P(M) is an isometric
filling with area at most area(M)/δ². It works in any compact metric space.

![Repair map](03_repair_map.png)

On the flat disk, δ = 2/π. The repaired distance to a (middle) has corners where the best rim point b jumps.

## 3. Consequences

![Bounds](02_bounds.png)

| Surfaces with shortcuts of factor δ | Area at least | Share of 2πδ² | Status |
| :-- | :-: | :-: | :-- |
| any compact metric space with a non-retractable rim | μH² ≥ δ² π²/2 | 61.7% | Lean |
| compact C¹ Riemannian surface, any genus, orientable or not | δ² π³/6 | 82.2% | Lean |
| compact oriented C¹ Riemannian surface, any genus | **6.0289 δ²** | 95.95% | **Lean** |
| genus 0 and 1, orientable | 2πδ² (sharp) | 100% | from Pu and Bangert–Croke–Ivanov–Katz, transfer on paper |
| compact Riemannian surface (arXiv:2602.17859) | 4.27 δ³ | 68% · δ | published |

- **The exponent is 2, not 3.** A bound of the form c·δ³ loses a further factor δ that no surface saves. All the
  δ² bounds above are better than 4.27 δ³ for every δ ≤ 1, except the one for general metric spaces, which is better for δ < 0.907.
- **Why 6.0289 δ² needs no collar.** The bound for δ = 1 integrates a differential form made from 21 differences of distances to
  antipodal rim points. Read these functions on P(M) instead of M. They have the exact rim values of an isometric circle, so
  Stokes' theorem gives the same boundary integral. They are 1/δ times steeper, and the form is quadratic in them, so the area bound drops by δ².
- **Equivalence, for one δ at a time.** If 2πδ² holds for a single δ, say δ = 0.01, the conjecture is true.
  If it fails for a single δ, the conjecture is false.
- **A test without constraints.** For any surface with rim length 2π let δ be the smallest ratio d_M/d_circle. If

  > Q = area / (2πδ²) < 1,

  the conjecture is false, whatever shortcuts the surface has. Earlier searches in this repository had to forbid shortcuts.
- **Example.** Spherical caps have Q ≥ 1, and only the hemisphere has Q = 1. The flat disk has Q = π²/8 = 1.234.

## 4. What is proved in Lean

[`DeltaLipschitzFilling`](../../GromovFillingArea/DeltaLipschitzFilling.lean) and
[`DeltaSurfaceBound`](../../GromovFillingArea/DeltaSurfaceBound.lean) have no `sorry` and use only the three standard axioms. In Mathlib's normalization the hemisphere has μH² = 8.

| Theorem | Statement |
| :-- | :-- |
| `exists_isometricFilling` | every δ-filling M has an isometric filling N with δ² μH²(N) ≤ μH²(M) |
| `exists_isDeltaFilling` | every isometric filling M has a δ-filling N with μH²(N) ≤ δ² μH²(M) |
| `conjecture_iff` | for each single δ in (0, 1]: the conjecture of [`Basic.lean`](../../GromovFillingArea/Basic.lean) ⇔ 8δ² ≤ μH² for all δ-fillings |
| `not_conjecture_of_lt` | one δ-filling with μH² < 8δ² refutes the conjecture |
| `pi_sq_div_two_le` | δ² π²/2 ≤ μH²(M) for every δ-filling |
| `DeltaSurfaceBound.isDeltaFilling` | a compact C¹ Riemannian surface with a δ-Lipschitz rim is a δ-filling: its rim is not a retract, for any genus, orientable or not |
| `DeltaSurfaceBound.riemannianArea_ge_pi_cube` | such a surface has area ≥ δ² π³/6 |
| `DeltaSurfaceBound.riemannianArea_ge` | if it is orientable, area ≥ 6.0289 δ² |
| `Petrie21Bound.filling_area_ge_of_map` | the general principle: if an L-Lipschitz map makes the rim an isometric circle, area ≥ 6.0289 / L² |

Stokes' theorem in this library used to need an isometric rim. It now needs only a bi-Lipschitz one (`TorusAnchors.RimBiLip`).

**Differences from the text above.** In Lean a filling is a compact metric space whose rim is not a retract, as in the rest of this
library. The two transfer theorems and the equivalence do not keep track of the genus. The δ-fillings in Lean satisfy δ·d_circle ≤ d_M ≤ d_circle on the
rim. The shrunk model used for `exists_isDeltaFilling` has a rim of length 2πδ, not 2π; the collar that restores the length is on paper only.

## 5. A search with Q

![Search](04_search.png)

A piecewise flat surface with 6 × 8 rim edges is optimised over all its interior edge lengths, starting from a hemisphere
or a flatter cap with 0 to 3 handles. The quantity minimised is Q, with no condition on shortcuts. First round: 34 runs, none
below 1 on the fine graph:

| Genus | Runs | Best Q, graph used in the descent | Best Q, fine graph | Its δ |
| :-: | :-: | :-: | :-: | :-: |
| 0 | 4 | 0.980 | **1.012** | 0.966 |
| 1 | 9 | 1.021 | **1.077** | 0.783 |
| 2 | 12 | 1.060 | **1.122** | 0.756 |
| 3 | 9 | 1.396 | **1.427** | 0.773 |

- **How to read Q.** Distances are shortest paths in a graph drawn on the surface, so they are too long, δ is too large and
  Q is too small. The true Q of each surface is at least the value shown, up to rounding.
- **Size of that error.** For genus 0 the true Q is at least 1 by Pu's theorem and section 2, yet the descent graph shows
  0.98. The descent exploits its own graph by about 2%. The hemisphere mesh itself reads 0.9986 on the fine graph.
- **The optimum does not choose δ.** The genus-0 runs end between δ = 0.87 and 0.97 with nearly the same Q, as the
  scaling law predicts.
- **Limits.** The mesh is coarse (217 vertices before gluing), and the runs end in local minima or are held back by it.

![Optimised handles](05_optimised_handles.png)

The surfaces are drawn on the hemisphere; their real shape is given only by the edge lengths. Handle kinds: `near`
joins close points, `inner` and `outer` sit near the pole and near the rim.

### Second round: finer meshes and shorter handles

![Polished runs](06_polished.png)

18 more runs with short handles of three widths (mesh 6 × 12), 12 runs on meshes 6 × 8, 6 × 12 and 6 × 16, and then a *polish*: the
four 6 × 12 surfaces are optimised further on a graph with 4 points per edge instead of 2, so the descent cannot use the errors
of the coarse graph. The result is measured on graphs that the descent did not use:

| Genus | First round, 6 points | Before polish, 6 points | Polished, 6 points | Polished, 16 points | Its δ |
| :-: | :-: | :-: | :-: | :-: | :-: |
| 0 | 1.012 | 1.009 | 0.999 | **1.003** | 0.978 |
| 1 | 1.077 | 1.039 | 1.007 | **1.012** | 0.961 |
| 2 | 1.122 | 1.037 | 1.008 | **1.016** | 0.939 |
| 3 | 1.427 | 1.064 | 1.012 | **1.025** | 0.881 |

- **No counterexample.** Every value that starts below 1 rises above 1 on finer graphs. The value 0.999 for genus 0 shows why
  this check is needed: there Q ≥ 1 is a theorem.
- **More handles cost more.** Q grows with the genus in the polished runs. No handle paid for itself.
- **Thinner handles did not help.** In the 18 runs the widest handle gave the lowest Q for every genus.
- **Limits.** The polished runs still approach 1, as they must: a hemisphere with tiny handles has Q as close to 1 as one
  likes. So values just above 1 are weak evidence, not a proof. The polish was run on one layout for each genus.

## 6. What this does not do

- It gives no new bound for δ = 1, which is Gromov's case.
- It shows that small δ is no easier: any argument that gives the sharp constant for one δ proves the conjecture.
- The equality Φ_g(δ) = δ² Φ_g(1) for a fixed genus is on paper only and has not been refereed. Lean would need gluing of
  Riemannian surfaces, which this library and Mathlib do not have. The lower bounds in the table do not depend on it.

## Reproduce

```bash
python3 scripts/verify_and_log.py GromovFillingArea.DeltaLipschitzFilling GromovFillingArea/DeltaLipschitzFilling.lean me
python3 scripts/verify_and_log.py GromovFillingArea.DeltaSurfaceBound GromovFillingArea/DeltaSurfaceBound.lean me
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/delta_lipschitz_search.py            # also --fine, --refine
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/delta_lipschitz_search.py --polish 12 --steps 600
.venv/bin/python3 scripts/delta_lipschitz_figures.py
.venv/bin/python3 -m pytest tests/test_delta_lipschitz.py
```

## Sources

- [A discrete view of Gromov's filling area conjecture](https://arxiv.org/abs/2602.17859), the δ-Lipschitz bound.
- [An Upper Bound for Discrete Isometric Filling of Cycles](https://arxiv.org/abs/2605.08909), the discrete problem.
- P. M. Pu (1952), genus 0. V. Bangert, C. Croke, S. Ivanov, M. Katz (2005), genus 1.
