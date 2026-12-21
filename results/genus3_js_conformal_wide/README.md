# Wide-strip (W=8) and multi-vertex genus-3 fillings

Follow-up to `../genus3_js_conformal/`. Command:
`scripts/genus3_js_conformal.py --W 8 --vertices 1 2 3 --trials 3`.
Multi-vertex diagrams are random one-face ribbon graphs with V vertices of degree ≥ 3
and E = V + 5 edges (genus 3, one boundary). Each vertex is its own polar disk.

| surface | V | lengths | area / 2π | area / disk |
|---|---|---|---|---|
| disk (calibration) | – | – | 1.200 | 1.00 |
| symmetric, all L=4 | 1 | 4×6 | 2.69 | **2.24** |
| V3_rand01 | 3 | 4,2,6,7,2,2,3,3 | 3.94 | 3.29 |
| V3_rand02 | 3 | 4,6,2,4,6,5,2,6 | 4.45 | 3.71 |
| V1_rand01 | 1 | 2,6,2,3,4,7 | 4.85 | 4.05 |
| V2_rand02 | 2 | 3,3,5,7,4,6,3 | 5.19 | 4.33 |
| V2_rand00 | 2 | 6,7,7,5,6,7,3 | 5.20 | 4.34 |
| V2_rand01 | 2 | 5,3,5,3,3,6,5 | 5.44 | 4.54 |
| V3_rand00 | 3 | 2,4,7,5,2,6,6,4 | 6.24 | 5.20 |
| V1_rand00 | 1 | 6,5,5,7,6,4 | 5.66 | 4.72 |
| V1_rand02 | 1 | 3,7,6,7,5,2 | 6.40 | 5.34 |

**Findings**
- Doubling the strip width roughly halved the excess over the disk. For the
  symmetric surface the ratio went from 4.21 to 2.24, and the random surfaces fell
  from 9–15× to 3.3–5.3×.
- The best multi-vertex surface (V=3) beats every random one-vertex surface. It is
  still worse than the symmetric one-vertex surface.
- No surface comes near ratio 1. The symmetric surface stays the best, so the
  negative verdict on breaking the hyperelliptic symmetry stands.

**Caveats**
- At W=8 the disk calibration reads 1.20·2π (it was 0.935·2π at W=4). The polar
  vertex mesh is too coarse for this ring count, so compare surfaces by their ratio
  to the disk on the same mesh, not by absolute area.
- The iteration cap of 40 left residual violations of 2–8% of 2π. Each area is a
  relaxation value: a valid lower bound on that mesh's discrete optimum. The
  ratios are therefore lower bounds as well.
- Only 3 random surfaces per vertex count were run.
- `fig6_best_V2.png` and `fig6_best_V3.png` show the best surface for each multi-vertex
  count.
