# Seven-hour adversarial filling search — results

*Final report, 6.84 h of compute. Script `experiments/run_7hr_adversarial_search.py` (2 workers under memguard). Lean: `GromovFillingArea/AdversarialMetric/DiscreteTriangleAreaFloor.lean`. Figure: `visuals/intense_7hr_adversarial_attack.png`.*

Each best state is re-validated against all 256 boundary sources. *Admissible* means a maximum boundary-distance defect of at most 0.02. The graph metric slightly overestimates distances, so admissibility is approximate.

| g | V | tasks | best obj | Area (full check) | defect | admissible | Area − 2π | λ₁ LB | σ₁ Steklov |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 12299 | 8 | 6.2510 | 6.2416 | 0.005 | Y | -0.0416 | 2.0111 | 1.0000 |
| 1 | 14015 | 8 | 7.2867 | 7.2774 | 0.005 | Y | +0.9942 | 1.7606 | 1.0001 |
| 2 | 15735 | 8 | 8.2915 | 8.2737 | 0.008 | Y | +1.9905 | 1.3361 | 1.0420 |
| 3 | 17454 | 8 | 9.3059 | 9.2899 | 0.008 | Y | +3.0067 | 1.3238 | 1.0523 |
| 4 | 19171 | 8 | 10.3527 | 10.3258 | 0.009 | Y | +4.0426 | 1.1713 | 1.0833 |

**Discretization floor.** The undeformed hemisphere mesh has area 6.2824 (chordal triangles), and graph distances overestimate true distances by about 0.4% on average and 2% at most. Lowering distances lowers area at roughly twice the relative rate, so admissible areas within about 1% below 2π (above about 6.22) cannot be separated from mesh error.

All findings are about this deformation family only (48-dimensional conformal deformations of fixed meshes). It is not a proof. A state below 2π with a defect of at most 0.02 would need exact re-checking before anyone reads it as a counterexample.
