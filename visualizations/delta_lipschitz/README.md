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
([arXiv:2602.17859](https://arxiv.org/abs/2602.17859)), which gives area ≥ (√3/16) δ³ℓ² for a circle of length ℓ, that
is (√3π²/4) δ³ ≈ 4.27 δ³ here. *This statement and the definition are taken from search summaries. The paper could not
be opened from the machine used here, so check it before citing.*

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
| C¹ Riemannian surface with a non-retractable rim, any genus, orientable or not | δ² π³/6 | 82.2% | Lean |
| oriented Riemannian surface, any genus | 6.0289 δ² | 95.95% | bound for δ = 1 in Lean, transfer by the theorem above on paper |
| genus 0 and 1, orientable | 2πδ² (sharp) | 100% | from Pu and Bangert–Croke–Ivanov–Katz, transfer on paper |
| published bound | 4.27 δ³ | 68% · δ | see section 1 |

- **The exponent is 2, not 3.** A bound of the form c·δ³ loses a further factor δ that no surface saves. All the
  δ² bounds above are better than 4.27 δ³ for every δ ≤ 1, except the one for general metric spaces, which is better for δ < 0.907.
- **Equivalence, for one δ at a time.** If 2πδ² holds for a single δ, say δ = 0.01, the conjecture is true.
  If it fails for a single δ, the conjecture is false.
- **A test without constraints.** For any surface with rim length 2π let δ be the smallest ratio d_M/d_circle. If

  > Q = area / (2πδ²) < 1,

  the conjecture is false, whatever shortcuts the surface has. Earlier searches in this repository had to forbid shortcuts.
- **Example.** Spherical caps have Q ≥ 1, and only the hemisphere has Q = 1. The flat disk has Q = π²/8 = 1.234.

## 4. What is proved in Lean

[`DeltaLipschitzFilling`](../../GromovFillingArea/DeltaLipschitzFilling.lean) has no `sorry` and uses only the three
standard axioms. In Mathlib's normalization the hemisphere has μH² = 8.

| Theorem | Statement |
| :-- | :-- |
| `exists_isometricFilling` | every δ-filling M has an isometric filling N with δ² μH²(N) ≤ μH²(M) |
| `exists_isDeltaFilling` | every isometric filling M has a δ-filling N with μH²(N) ≤ δ² μH²(M) |
| `conjecture_iff` | for each single δ in (0, 1]: the conjecture of [`Basic.lean`](../../GromovFillingArea/Basic.lean) ⇔ 8δ² ≤ μH² for all δ-fillings |
| `not_conjecture_of_lt` | one δ-filling with μH² < 8δ² refutes the conjecture |
| `pi_sq_div_two_le` | δ² π²/2 ≤ μH²(M) for every δ-filling |
| `pi_cube_div_six_le` | Riemannian area ≥ δ² π³/6 for C¹ Riemannian surfaces |

**Differences from the text above.** In Lean a filling is a compact metric space whose rim is not a retract, as in the rest of this
library. The Lean theorems do not keep track of the genus. The δ-fillings in Lean satisfy δ·d_circle ≤ d_M ≤ d_circle on the
rim. The shrunk model used for `exists_isDeltaFilling` has a rim of length 2πδ, not 2π; the collar that restores the length is on paper only.

## 5. A search with Q

![Search](04_search.png)

A piecewise flat surface with 6 × 8 rim edges is optimised over all its interior edge lengths, starting from a hemisphere
or a flatter cap with 0 to 3 handles. The quantity minimised is Q, with no condition on shortcuts. 34 runs, none below 1
on the fine graph:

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
- **Limits.** The mesh is coarse (217 vertices before gluing). Thin or small handles would bring Q close to 1 in every genus, and the runs do not get there, so
  they end in local minima or are held back by the mesh. This is weak evidence for the conjecture. The longer searches in [regge](../regge/README.md) go lower
  (1.021 for genus 3).

![Optimised handles](05_optimised_handles.png)

The surfaces are drawn on the hemisphere; their real shape is given only by the edge lengths. Handle kinds: `near`
joins close points, `inner` and `outer` sit near the pole and near the rim.

## 6. What this does not do

- It gives no new bound for δ = 1, which is Gromov's case.
- It shows that small δ is no easier: any argument that gives the sharp constant for one δ proves the conjecture.
- The collar proof has not been refereed and is not in Lean.

## Reproduce

```bash
python3 scripts/verify_and_log.py GromovFillingArea.DeltaLipschitzFilling GromovFillingArea/DeltaLipschitzFilling.lean me
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/delta_lipschitz_search.py
.venv/bin/python3 scripts/delta_lipschitz_figures.py
.venv/bin/python3 -m pytest tests/test_delta_lipschitz.py
```

## Sources

- [A discrete view of Gromov's filling area conjecture](https://arxiv.org/abs/2602.17859), the δ-Lipschitz bound.
- [An Upper Bound for Discrete Isometric Filling of Cycles](https://arxiv.org/abs/2605.08909), the discrete problem.
- P. M. Pu (1952), genus 0. V. Bangert, C. Croke, S. Ivanov, M. Katz (2005), genus 1.
