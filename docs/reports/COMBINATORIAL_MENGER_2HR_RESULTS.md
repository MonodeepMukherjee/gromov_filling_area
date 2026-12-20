# Attack #15: Combinatorial Menger / min-cut fillings (2 h)

Wall clock 1.84 h, 1278 instances, N = 256 boundary nodes, V in {5000, 6000, 8000}, 2 workers under `scripts/memguard.py`.

Heuristic numerics only: genus is modelled by handle shortcuts, weights by a
multiplicative-weight descent, not an exact LP/SDP. Nothing here proves a bound.

| g | n | best area | best / 2π | mean / 2π | min Menger | GH min cut |
|---|---|---|---|---|---|---|
| 0 | 213 | 7.1497 | 1.1379 | 1.1514 | 47 | 3 |
| 1 | 213 | 7.4813 | 1.1907 | 3.2204 | 51 | 3 |
| 2 | 213 | 9.0595 | 1.4419 | 4.3909 | 58 | 3 |
| 3 | 213 | 8.7243 | 1.3885 | 5.2367 | 45 | 3 |
| 4 | 213 | 11.7774 | 1.8744 | 6.4297 | 51 | 3 |
| 5 | 213 | 10.2847 | 1.6369 | 6.5003 | 59 | 3 |

Lean support: `GromovFillingArea/Combinatorics/MengerCutCapacityFloor.lean`
(weak Menger duality, Cauchy–Schwarz packing floor `(kπ)² ≤ m·A`, Euler counts
`E = 3V - 6 + 6g`, `F = 2V - 4 + 4g`).
