# Attack #13 — 100-hour spectral / Teichmüller filling search

*Interim report after 8.50 h. Script `run_100hr_spectral_teichmuller_attack.py` (2 workers under memguard). Lean: `GromovFillingArea/SpectralTeichmuller/WeilPeterssonHeatFloor.lean`. Figure: `visuals/spectral_teichmuller_100hr_attack.png`.*

Each row is the best state found for that genus, re-validated from all 512 boundary sources. *Adm.* means a maximum boundary-distance defect of at most 0.02. (ℓ, L) are the handle circumference and length (the Fenchel–Nielsen length coordinates; twists are not varied). λ₁ is the first nonzero Neumann Laplacian eigenvalue and σ₁ the first nonzero Steklov eigenvalue. log det′ is the discrete, unrenormalized determinant. A_W = 4π·59/λ₅₉ is the Weyl area estimate.

| g | V | tasks | (ℓ, L) | Area | defect | Adm. | Area − 2π | λ₁ | σ₁ | log det′ | Z(1) | A_W |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 48687 | 4 | (0.85, 0.89) | 6.2587 | 0.001 | Y | -0.0245 | 2.0076 | 1.0000 | 489876.3 | 1.276 | 6.725 |
| 1 | 55643 | 4 | (0.75, 1.50) | 7.2834 | 0.002 | Y | +1.0002 | 1.7623 | 1.0000 | 559389.6 | 1.335 | 8.218 |
| 2 | 61645 | 4 | (0.81, 1.35) | 8.2172 | 0.002 | Y | +1.9340 | 1.3897 | 1.0492 | 619058.5 | 1.405 | 8.849 |
| 3 | 69544 | 4 | (0.75, 1.50) | 9.3596 | 0.000 | Y | +3.0764 | 1.3040 | 1.0539 | 698132.8 | 1.560 | 9.815 |
| 4 | 76490 | 4 | (0.75, 1.50) | 10.3718 | 0.003 | Y | +4.0886 | 1.1599 | 1.0864 | 767665.3 | 1.693 | 10.007 |
| 5 | 83444 | 3 | (0.75, 1.50) | 12.2469 | 0.004 | Y | +5.9637 | 1.0212 | 1.0871 | 831667.1 | 1.813 | 11.456 |
| 6 | 90397 | 3 | (0.75, 1.50) | 12.9591 | 0.002 | Y | +6.6759 | 1.0523 | 1.0997 | 903308.4 | 1.859 | 11.651 |
| 7 | 97347 | 3 | (0.75, 1.50) | 13.8845 | 0.007 | Y | +7.6013 | 1.0003 | 1.1004 | 973340.0 | 1.931 | 12.202 |
| 8 | 104303 | 3 | (0.75, 1.50) | 14.5556 | 0.009 | Y | +8.2724 | 1.0035 | 1.1558 | 1047147.1 | 1.864 | 12.950 |

**Discretization floor.** At N = 512 the undeformed hemisphere mesh has a chordal area just under 2π, and graph distances run slightly long. Admissible areas within about 1% of 2π therefore cannot be separated from mesh error. Any state below about 6.22 with a defect of at most 0.02 would need an exact re-check before anyone reads it as a counterexample.

**Scope.** The results cover only this family: flat-handle surfaces with varying (ℓ, L) and 48-dimensional conformal deformations. They are not a proof. The Lean module proves only the elementary facts listed in its header (heat-trace positivity and monotonicity, the Weyl leading-term comparison, collar area bounds, and the Gauss–Bonnet hyperbolic area 2π(2g−1) ≥ 2π).
