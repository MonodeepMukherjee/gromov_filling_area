# Attack #13 — 100-hour spectral / Teichmüller filling search

*Interim report after 2.13 h. Script `run_100hr_spectral_teichmuller_attack.py` (2 workers under memguard). Lean: `GromovFillingArea/SpectralTeichmuller/WeilPeterssonHeatFloor.lean`. Figure: `visuals/spectral_teichmuller_100hr_attack.png`.*

Each row is the best state found for that genus, re-validated from all 512 boundary sources. *Adm.* means a maximum boundary-distance defect of at most 0.02. (ℓ, L) are the handle circumference and length (the Fenchel–Nielsen length coordinates; twists are not varied). λ₁ is the first nonzero Neumann Laplacian eigenvalue and σ₁ the first nonzero Steklov eigenvalue. log det′ is the discrete, unrenormalized determinant. A_W = 4π·59/λ₅₉ is the Weyl area estimate.

| g | V | tasks | (ℓ, L) | Area | defect | Adm. | Area − 2π | λ₁ | σ₁ | log det′ | Z(1) | A_W |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 48687 | 1 | (0.75, 1.50) | 6.2666 | 0.001 | Y | -0.0166 | 2.0039 | 1.0000 | 489815.3 | 1.277 | 6.730 |
| 1 | 55643 | 1 | (0.75, 1.50) | 7.2968 | 0.000 | Y | +1.0136 | 1.7570 | 1.0000 | 559291.3 | 1.336 | 8.228 |
| 2 | 62596 | 1 | (0.75, 1.50) | 8.3265 | 0.003 | Y | +2.0433 | 1.3157 | 1.0434 | 628749.9 | 1.444 | 8.897 |
| 3 | 69544 | 1 | (0.75, 1.50) | 9.3631 | 0.004 | Y | +3.0799 | 1.3010 | 1.0539 | 698113.1 | 1.561 | 9.831 |
| 4 | 76490 | 1 | (0.75, 1.50) | 10.3718 | 0.003 | Y | +4.0886 | 1.1599 | 1.0864 | 767665.3 | 1.693 | 10.007 |
| 5 | 83444 | 1 | (0.75, 1.50) | 12.2469 | 0.004 | Y | +5.9637 | 1.0212 | 1.0871 | 831667.1 | 1.813 | 11.456 |
| 6 | 90397 | 1 | (0.75, 1.50) | 13.0456 | 0.001 | Y | +6.7624 | 1.0503 | 1.0997 | 902807.0 | 1.869 | 11.754 |
| 7 | 97347 | 1 | (0.75, 1.50) | 13.8845 | 0.007 | Y | +7.6013 | 1.0003 | 1.1004 | 973340.0 | 1.931 | 12.202 |

**Discretization floor.** At N = 512 the undeformed hemisphere mesh has a chordal area just under 2π, and graph distances run slightly long. Admissible areas within about 1% of 2π therefore cannot be separated from mesh error. Any state below about 6.22 with a defect of at most 0.02 would need an exact re-check before anyone reads it as a counterexample.

**Scope.** The results cover only this family: flat-handle surfaces with varying (ℓ, L) and 48-dimensional conformal deformations. They are not a proof. The Lean module proves only the elementary facts listed in its header (heat-trace positivity and monotonicity, the Weyl leading-term comparison, collar area bounds, and the Gauss–Bonnet hyperbolic area 2π(2g−1) ≥ 2π).
