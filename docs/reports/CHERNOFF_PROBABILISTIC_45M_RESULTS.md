# Attack #18 — Chernoff–Hoeffding antipodal geodesic concentration (45 min)

Instances: 6135 triangulated hemispheres (V ∈ {3000, 3500, 4000}, N = 128 boundary nodes), genus g = 0..3 via handle edge bundles. Wall clock 2301 s.

Numerical checks only; no claim about Gromov's conjecture is made.

| g | inst | max(d_S1 − d_g) | min d_g(x,−x) | max edge Lip | min area | sparsifier max viol | emp > Hoeffding |
|---|---|---|---|---|---|---|---|
| 0 | 1534 | 0.00e+00 | 3.5228 | 1.0000 | 6.2832 | 0.00e+00 | 0 |
| 1 | 1534 | 0.00e+00 | 3.1971 | 1.0000 | 6.2845 | 0.00e+00 | 0 |
| 2 | 1534 | 0.00e+00 | 3.1866 | 1.0000 | 6.3104 | 0.00e+00 | 0 |
| 3 | 1533 | 0.00e+00 | 3.1695 | 1.0000 | 6.3912 | 0.00e+00 | 0 |

2π = 6.2832. `max(d_S1 − d_g) ≤ 0` confirms d_g ≥ d_S1; `emp > Hoeffding` counts (k, t) grid points where the empirical deviation frequency exceeded 2exp(−2kt²/π²) (expected 0). Edge Lipschitz ≤ 1 checks the McShane–Whitney lemma. Area = spherical-excess sum (hemisphere 2π) plus handles.

Lean: `GromovFillingArea/Combinatorics/ChernoffGeodesicConcentration.lean`.
