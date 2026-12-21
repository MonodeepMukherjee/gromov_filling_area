# Genus-3 non-hyperelliptic (asymmetric) Jenkins–Strebel fillings: convex conformal search

Script: `scripts/genus3_js_conformal.py`. Figures: `scripts/genus3_js_viz.py` (400 dpi).

**Model.** One-vertex, one-face chord diagrams on 12 half-edges give genus-3 ribbon
graphs with one boundary component. Each edge is thickened to a flat strip, standing in
for a horizontal strip of a Jenkins–Strebel differential. The vertex is a flat polar disk.
The strip lengths `L_e` are the moduli. Random `L_e` leave the diagram with no
symmetries, so every involution is broken, including hyperelliptic-type ones. On each
fixed conformal surface the convex QP is: minimise `∫ e^{2u}` subject to
`d_M ≥ d_{S¹}` on a dense boundary grid, solved by cutting planes (Dijkstra paths,
CLARABEL). Each iterate is a relaxation, so the area it reports is a **lower bound**
for the discrete optimum. The same mesh on a disk calibrates the grid bias (disk =
0.935·2π, against the exact 2π).

| surface | ribbon-graph symmetries | area / 2π | area / disk |
|---|---|---|---|
| disk (calibration) | – | 0.935 | 1.000 |
| g3 symmetric, all L=4 | 6 | 3.94 | **4.21** |
| g3 rand05 | 1 | 8.29 | 8.86 |
| g3 rand01 | 1 | 9.20 | 9.84 |
| g3 rand04 | 1 | 10.64 | 11.38 |
| g3 rand00 | 1 | 12.08 | 12.92 |
| g3 rand03 | 1 | 12.31 | 13.16 |
| g3 rand02 | 1 | 14.29 | 15.29 |

**Result: negative for the proposal.** Every genus-3 surface needs 4–15× the disk's
area. Breaking the symmetry made things *worse*: the most symmetric surface was the
best. Thin or unequal strips force a large conformal factor across them, because
boundary points that are close through a strip must still be `d_{S¹}`-far apart.
This is consistent with the filling area conjecture and with the repo's earlier
handle-surgery results.

**Caveats.**
- The boundary parametrisation is uniform, not optimised.
- Only one-vertex diagrams with strip width W=4 were sampled, 7 surfaces in all.
- The iteration cap of 40 left residual violations of about 1% of 2π. The reported
  areas are still valid lower bounds on the discrete optimum for each mesh.
- The pasted premise "hyperelliptic ⇒ area ≥ 2π" is not a known theorem. Only genus 1
  is proved (Bangert–Croke–Ivanov–Katz).
