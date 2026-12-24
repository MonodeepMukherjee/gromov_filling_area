# Triangulated fillings: a search with exact surface distances

**Question.** Take a triangulated surface of genus g whose boundary is a cycle of N edges of length
2π/N. Choose the edge lengths so that no path through the surface shortcuts the boundary. Can the
total area drop below 2π?

**Answer so far: no example found.** 34 runs in genus 0, 1, 2, 3, 4, 6 and 7 all stay above 2π when
the constraint is checked at 4N boundary points. The best values are 6.407 in genus 2 and 6.415 in
genus 3 (1.020 and 1.021 times 2π). This is numerical evidence, not a proof.

![Optimised surfaces](01_surfaces.png)

## Findings

| # | Finding | Status |
| :-: | :--- | :--- |
| 1 | If only paths **along edges** count, the infimum of the area is 0 | explicit surfaces, checked in integers for genus 0 to 5 |
| 2 | In squared edge lengths the feasible set is **convex** and the area is **concave** | short proof below |
| 3 | With true surface distances, no run ends below 2π on the fine boundary check | numerical, 34 runs |
| 4 | Checking only at the N boundary vertices is not enough: 5.46 (genus 3) and 5.37 (genus 7) at N = 7 | becomes 7.93 and 7.87 at 28 points |
| 5 | In the best runs handles shrink and the rest looks like a hemisphere | observed, see the picture above |

## 1. Paths along edges are not enough

The literal version of the problem uses shortest paths in the edge graph. It has no positive lower
bound:

- Tile a 2n-gon by n(n−1)/2 unit rhombi. The edge distance of two vertices is the number of tile
  strips between them, so the boundary has no shortcut in the graph.
- Cut each rhombus by a diagonal of length 2. All triangles are (1, 1, 2), with **area 0**, and the
  diagonals shorten nothing.
- To add a handle, remove two tiles and join the holes by a tube of the same tiles, as long as the
  distance between them. The area is still 0.

With diagonals of length 2 − ε the triangles are honest, and the rescaled area still tends to 0. On
the true surface the same metrics are terrible, because paths cut across the thin triangles. So an
edge-graph search that dips below 2π says nothing about the conjecture.

![Edge graph](02_edge_graph_zero.png)

## 2. Why the exact problem has good structure

Let x be the vector of squared edge lengths.

- **Distances are concave in x.** In a flat triangle, a displacement with barycentric coordinates
  w (sum 0) has squared length −(w₀w₁x₀₁ + w₁w₂x₁₂ + w₂w₀x₂₀), which is linear in x. The length of a
  fixed curve is a sum of square roots of linear functions, so it is concave, and the distance is an
  infimum of such lengths.
- **The constraint set is convex**, because it is {distance ≥ c} for concave distances.
- **The area is concave**, because each triangle contributes ½√det of a 2 × 2 Gram matrix that is
  linear in x.

So for a fixed triangulation this is concave minimisation over a convex set, and minima sit at
extreme points. The difficulty is the number of local minima. It also gives the method: replacing the
area by its tangent plane is an upper bound, and each short curve gives one linear inequality.

![Landscape](06_landscape.png)

## 3. Method

1. **Exact distances.** Faces are unfolded along visibility cones from each boundary vertex and each
   vertex of cone angle above 2π. Dijkstra joins the straight segments.
2. **Descent.** Sequential linear programs with cutting planes and a trust region. Every step is
   rescaled to satisfy all constraints.
3. **Annealing over triangulations.** Random edge flips that keep the metric, each followed by a short
   descent, accepted by the Metropolis rule.
4. **Scoring.** Area × (smallest rescaling that satisfies every constraint)². It is reported at the N
   boundary vertices and again with 4N boundary points. The second number is the one to compare
   with 2π.

Starts are round hemispheres with handles, and symmetric surfaces with one vertex star removed.

![Symmetric starts](07_symmetric_starts.png)

## 4. Results

![Descent](03_descent.png)

![Scoreboard](04_scoreboard.png)

Genus 0 is the solved case and serves as calibration: the fine score falls from 1.089 to 1.003 times
2π as N grows from 8 to 32.

![Convergence](05_convergence.png)

| Genus | Start | N | Triangles | Start area | Final, N rim vertices | Final, 4N rim points | × 2π |
| :-: | :--- | :-: | :-: | :-: | :-: | :-: | :-: |
| 0 | round hemisphere | 8 | 20 | 10.56 | 6.4322 | 6.8407 | 1.0887 |
| 0 | round hemisphere | 12 | 44 | 7.42 | 6.3209 | 6.4942 | 1.0336 |
| 0 | round hemisphere | 16 | 100 | 6.60 | 6.2895 | 6.3683 | 1.0135 |
| 0 | round hemisphere | 20 | 150 | 6.40 | 6.2877 | 6.3266 | 1.0069 |
| 0 | round hemisphere | 24 | 212 | 6.38 | 6.2865 | 6.3124 | 1.0046 |
| 0 | round hemisphere | 32 | 370 | 6.38 | 6.2918 | 6.3019 | 1.0030 |
| 1 | hemisphere + handles | 16 | 110 | 8.55 | 6.2955 | 6.3792 | 1.0153 |
| 1 | hemisphere + handles, seed 2 | 16 | 110 | 9.25 | 6.6405 | 6.7122 | 1.0683 |
| 1 | hemisphere + handles | 24 | 222 | 7.24 | 6.4742 | 6.5218 | 1.0380 |
| 1 | Fermat cubic | 12 | 48 | 42.64 | 6.3917 | 6.5759 | 1.0466 |
| 1 | Fermat cubic | 24 | 192 | 46.26 | 7.3345 | 7.3918 | 1.1764 |
| 2 | hemisphere + handles | 16 | 120 | 10.48 | 6.3129 | 6.4069 | 1.0197 |
| 2 | hemisphere + handles, seed 2 | 16 | 120 | 12.49 | 7.8010 | 7.8874 | 1.2553 |
| 2 | hemisphere + handles | 24 | 232 | 8.26 | 6.7751 | 6.8136 | 1.0844 |
| 3 | hemisphere + handles | 16 | 130 | 13.58 | 6.3256 | 6.4147 | 1.0209 |
| 3 | hemisphere + handles, seed 2 | 16 | 130 | 16.23 | 9.8871 | 10.1093 | 1.6089 |
| 3 | hemisphere + handles | 24 | 242 | 10.18 | 7.3719 | 7.4113 | 1.1795 |
| 3 | Dyck / Fermat quartic | 8 | 24 | 47.84 | 8.1220 | 8.6328 | 1.3739 |
| 3 | Dyck / Fermat quartic | 16 | 96 | 52.78 | 6.4076 | 6.5106 | 1.0362 |
| 3 | Dyck / Fermat quartic, seed 2 | 16 | 96 | 54.26 | 8.6694 | 8.8360 | 1.4063 |
| 3 | Dyck / Fermat quartic | 32 | 384 | 55.26 | 10.4592 | 10.4835 | 1.6685 |
| 3 | Klein quartic | 7 | 49 | 51.38 | 5.4610 | 7.9297 | 1.2620 |
| 3 | Klein quartic | 14 | 196 | 51.38 | 6.7592 | 6.8686 | 1.0932 |
| 3 | Klein quartic, seed 2 | 14 | 196 | 55.12 | 6.7007 | 6.8229 | 1.0859 |
| 3 | Klein quartic | 28 | 784 | 51.38 | 10.9140 | 10.9539 | 1.7434 |
| 4 | hemisphere + handles | 16 | 140 | 16.73 | 6.9906 | 7.0515 | 1.1223 |
| 4 | hemisphere + handles, seed 2 | 16 | 140 | 18.60 | 11.0438 | 11.0857 | 1.7644 |
| 4 | hemisphere + handles | 24 | 252 | 12.64 | 7.8339 | 7.8992 | 1.2572 |
| 6 | Fermat quintic | 10 | 40 | 146.97 | 26.6202 | 26.6202 | 4.2367 |
| 6 | Fermat quintic | 20 | 160 | 162.91 | 57.9419 | 57.9419 | 9.2217 |
| 7 | Macbeath surface | 7 | 161 | 175.54 | 5.3740 | 7.8662 | 1.2519 |
| 7 | Macbeath surface | 14 | 644 | 175.54 | 14.5417 | 14.7714 | 2.3509 |

Two extra runs repeat genus 3, N = 16 with a different lower limit on triangle area. The standard
limit is 0.002 (2π/N)² and gives 6.415. Limits of 0.0001 and 0.02 give 7.459 and 6.482, so the
outcome depends on which local minimum is reached more than on the limit.

## 5. Checks

- **Second solver.** `verify_runs.py` recomputes areas by Heron's formula, the genus, and all boundary
  distances with a Steiner-point graph. Such a graph can only over-estimate. In all 34 runs its
  distances are never below the exact ones, and the difference shrinks as points are added.
- **Unit tests.** `test_regge.py` covers gradients, concavity, flips and refinements.
- **A loophole that was closed.** With free boundary edges the optimiser reached 3.57 in genus 1 by
  growing two boundary edges to nine and ten times their length. On a fine boundary the same surface
  scores 310. Boundary edges are now held within 0.5% of 2π/N before rescaling. The bad surface is
  kept in `results/regge/exploit`.

## 6. Limits

- The search finds local minima. A second seed often ends much higher (genus 3: 6.41 and 10.11).
- The larger meshes and genus 6 did not converge in the time given. Those values show only what the
  search reached, and say little about genus 6 and 7.
- Final rescaling leaves some boundaries longer than 2π, by 7% in the worst run. This is harmless for
  the comparison: a collar of arbitrarily small area restores length 2π without a shortcut.
- "4N points" is still a finite check, and all arithmetic is floating point. Nothing here is in Lean.
- The surfaces in the first picture are fitted to the edge lengths. The median error is at most 1.1%,
  and in the worst picture 5% of the edges are off by more than 10%.

## Reproduce

```bash
python3 scripts/regge/edge_graph.py
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/regge/campaign.py --workers 2
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/regge/verify_runs.py
python3 scripts/regge/landscape.py
python3 scripts/regge/immerse.py sphere_N24_g0_s0 sphere_N16_g2_s0 sphere_N16_g3_s0 \
  sphere_N16_g4_s0 F4_l1_s0 Klein_l1_s0
python3 scripts/regge/figures.py
```

The campaign takes about 40 minutes. It stops on time budgets, so scores vary a little between
machines.
