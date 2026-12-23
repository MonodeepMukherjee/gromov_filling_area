# Optimal Transport ($W_2$) Antipodal Kantorovich Duality Attack

| Filling Metric Regime | Benamou–Brenier Action $\mathcal{E}_{\mathrm{BB}} \geq W_2^2$ | Swept Filling Area $A(M_g)$ | Ratio ($A / 2\pi$) | Area Compared with $2\pi$ |
| :--- | :---: | :---: | :---: | :--- |
| Round Hemisphere $S^2_+$ (Sharp Extremal) | 9.86960 | 6.28319 | 1.00000 | Equal to $2\pi$ |
| Zoll Asymmetric Blaschke Filling ($A = 2\pi$) | 10.25649 | 6.28319 | 1.00000 | Equal to $2\pi$ |
| Genus-2 Thin-Handle Bottleneck ($w = 0.25$) | 15.82125 | 8.95051 | 1.42452 | 42.5% above $2\pi$ |
| Hyperbolic Negative-Curvature Saddle ($K < 0$) | 10.39883 | 6.09300 | 0.96973 | 3.0% below $2\pi$ |

The width and speed profiles are hand-picked models, not computed from metrics, so an area below $2\pi$ is not a counterexample to the conjecture. It shows that the distance constraint $\int_0^1 v(t) dt \geq \pi$ alone does not force area $2\pi$. The Lean theorem `gromov_filling_area_wasserstein_bound` needs more: the flux $\Sigma(t) v(t)$ must be at least the hemisphere's at every $t$, and any profile with area below $2\pi$ breaks that hypothesis.
