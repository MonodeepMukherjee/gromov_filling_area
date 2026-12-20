# Attack #17: Ribbon-graph quadrangulation face-packing (2 h)

Wall clock 1.83 h, 1818 instances, N = 256 anchors, V in [5519, 8519], 2 workers under `scripts/memguard.py`.

Heuristic numerics only: genus is modelled by handle shortcuts, weights by a
multiplicative-weight descent (not an exact LP/SDP), quad area by a Heron
split. Nothing here proves a bound.

**Caveat (proxy invalid as an area floor):** best g=0 values (~0.51·2π) lie
below the proven disk bound 2π. The rescaled-weight Heron quad area is not the
area of a filling metric with d ≥ d_S1, so these numbers are not counterexamples
and give no evidence about the conjecture; only the combinatorial checks
(Gauss-Bonnet, 4F + B = 2E) are meaningful.

Discrete Gauss-Bonnet on the disk (chi = 1): max |sum defect - 2pi| = 1.21e-12. Quadrangulation count 4F + B = 2E held in 1818/1818 instances.

| g | n | best area | best / 2π | mean / 2π |
|---|---|---|---|---|
| 0 | 303 | 3.1893 | 0.5076 | 0.5289 |
| 1 | 303 | 3.2083 | 0.5106 | 1.4603 |
| 2 | 303 | 3.7062 | 0.5899 | 1.8786 |
| 3 | 303 | 4.3772 | 0.6967 | 2.4979 |
| 4 | 303 | 4.6607 | 0.7418 | 2.6831 |
| 5 | 303 | 6.1270 | 0.9751 | 3.0922 |

Lean support: `GromovFillingArea/Combinatorics/RibbonGraphQuadrangulationFloor.lean`
(Gauss-Bonnet defect sum = 2π(2-2g-1), quad count 2F = 2V - 2 + 4g - B, face-sum packing,
hemisphere floor 2π under an explicit isoperimetric hypothesis).
