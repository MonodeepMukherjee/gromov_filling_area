# Ribbon-graph (fat-graph) fillings: tested, negative

**Proposal tested:** thicken a one-face ribbon graph G of genus g ≥ 2 into a surface of
width ε. Its boundary is one cycle of length 2·L(G) = 2π and its area is ≈ επ → 0.
The question was whether handles let boundary distances be kept, which would beat the
planar bound.

**Test:** the boundary-to-graph map is a quotient, so d_G ≤ d_S¹ always holds. The surface
is a filling only if the **isometry deficit** δ = max (d_S¹ − d_G) is 0. We listed every
one-face map with n ≤ 6 edges, which is every orientable side-pairing of a 2n-gon:
13,435 maps over genus 0–3. For the 12 best maps in each (n, g) we then optimised the edge
lengths (Nelder–Mead, 6 starts each, k = 10 samples per edge).

| genus | best δ / π | best map |
|---|---|---|
| 0 | **0.6667** (= 2/3) | tripod, legs π/3 |
| 1 | 0.6667 | handle edges shrink to ≈0, leaving a tripod |
| 2 | 0.6695 | handle edges shrink to ≈0, leaving a tripod |
| 3 | 0.8960 | one vertex; cannot degenerate |

**Result:**
- No ribbon graph comes close to being a filling. Every map, of every genus, has
  δ ≥ 2π/3 (numerically).
- Handles never help. When the optimiser starts from genus g ≥ 1, it shrinks the handle
  edges to length 0 and falls back to the planar tripod.
- The reason is that each edge is traversed twice by the boundary. Its two sides become
  points at graph distance 0 that are far apart on S¹. When the area goes to 0 (width
  ε → 0), d_G + O(ε) cannot recover these distances.
- This matches Gromov's lower bound: isometric fillings have area bounded away from 0.
- **Proved in Lean** (`GromovFillingArea/RibbonGraphDeficit.lean`,
  `ribbon_deficit_ge`, with no sorry or axioms): if a boundary walk with mesh η pairs each
  step with its reverse (one orientable face), then 2π ≤ 3δ + 2η. As η → 0 this gives
  **δ ≥ 2π/3**, which is sharp because the tripod attains it. The proof is a winding
  argument: the paired steps cancel, so the winding is 0, but if 3δ + 2η < 2π the same
  sum telescopes to 2π.

**Note on the prompt's premise:** this repo does not support the claim that the
L∞/Kuratowski filling area is "≈4". See the γ₃ projection-dual work (≈5.97 bound), which
was not re-checked here.

**Files:**
- `scripts/ribbon_graph_filling.py`: the sweep
- `scripts/ribbon_graph_viz.py`: the figures
- `summary.json`: the results
- `../ribbon_graph_run.log`: the run log
- Figures, each at 600 dpi as PNG, PDF and SVG, in `visualizations/ribbon_graph/`:
  `deficit_vs_edges`, `best_chord_diagrams`, `deficit_heatmaps`
