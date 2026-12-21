# Pseudo-Anosov attack on the filling area conjecture: results

Scripts: `scripts/pseudo_anosov_filling.py`, `scripts/plot_pseudo_anosov.py`.
Figures (400 dpi): `visualizations/pseudo_anosov/`.

## Corrections to the proposed attack

1. **φⁿ does not reach the thin part.** A pseudo-Anosov's Teichmüller axis
   projects to a *closed* geodesic in moduli space: X_{t+ln λ} ≅ X_t. Iterating φ
   only goes around one loop. Fig. A shows that the systole is periodic and
   bounded away from 0. Degenerating (non-pA) rays are a different family.
2. **Teichmüller flow preserves area.** In route A the area does not collapse.
   Rescaling the boundary to length 2π is the only change of scale.
3. **Thin strips shorten interior distances; they do not lengthen them.** A thin
   handle gives a short path between boundary points that are far apart along
   the boundary, so the filling condition d_M ≥ d_∂ fails. See ρ in the
   geometry figure.
4. **Route B:** a hyperbolic or pleated fiber Σ_{g,1} has area 2π(2g−1) ≥ 6π
   before the boundary constraint is even imposed. This is Gauss–Bonnet (Fig. B).
5. **Route C (train-track ribbons)** is a ribbon-graph filling. That case was
   already swept in commit 134b95f: deficit ≥ 2π/3, no counterexample.

## Numerical test of route A ("boundary at the zero")

The candidate filling is X_t on the φ-axis minus a flat ball of radius r centred
at the zero. The area of the smallest rescaling that is a genuine filling of the
circle of length 2π is F = Area(M)·(2πρ/L)², where ρ = max d_∂/d_M. Distances are
computed by grid Dijkstra with a 48-neighbour stencil. This slightly
under-estimates F, which biases the test toward finding a counterexample. Each X_t
is drawn in its least-distorted affine chart, found by reduction with the Veech
group; this is exact.

| surface | φ | λ | grid | min F over the whole axis |
|---|---|---|---|---|
| torus (g=1) | [[2,1],[1,1]] | 2.618 | 120² | 25.0 = **3.98·2π** |
| 3-square L (g=2, 6π cone) | [[5,2],[2,1]] | 5.828 | 3·100² | 45.0 = **7.17·2π** |

F(t) repeats exactly with the axis period, as the theory predicts. That repetition
also checks the numerics: an earlier run without chart reduction reached
2.05·2π, but this was an artifact of grid anisotropy. The genus-2 surface does
*worse* than the torus. The 6π cone point lets the boundary wrap three sheets, and
handle shortcuts between the sheets force ρ > 1 already at r ≈ 0.1·systole.

**Verdict: no counterexample, and the axis is structurally unable to produce one.**
The constructions in the paste remain unproven; to beat 2π one would need positive
curvature (for example, the cone-angle perturbations mentioned there). Flat or
hyperbolic pA geometry pushes F up.
