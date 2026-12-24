# The punctured Klein quartic as a filling: symmetry does not save area

**Outcome.** No counterexample, and Gromov's conjecture stays open. Cost below means area ÷ 2π after
scaling a metric so that no shortcut joins two rim points. The hemisphere costs 1, and a
counterexample would cost less.

1. **Canonical metrics are far too expensive.** The best round hole in the hyperbolic Klein quartic
   costs **4.366**, the Bergman metric 4.36, and the flat metric of 56 equilateral triangles about 4.9.
2. **The best metric in the conformal class costs more than 1 at all 11 hole sizes computed.** The
   cost rises from between 1.006 and 1.022 at the smallest hole to between 5.92 and 5.97 at the
   largest. It approaches 1 only as the handles become negligible.
3. **Handles have a provable price.** For every orientable filling of the circle of length 2π,
   Area ≥ 14ζ(3)/π + (32/π)·x₁/(1−x₁), where x₁ ∈ [0, 1) is the Bergman mass defined below. A
   counterexample needs x₁ < 0.0834.
4. **More symmetry is not cheaper.** With the same polygon and the same hole, the less symmetric
   Wiman curve costs less than the Klein quartic when the hole is at its best point (k = 3 below).

![The punctured Klein quartic](00_punctured_klein_quartic.png)

## Two corrections to the starting idea

**Genus 3 is not the first open case.** The reduction to closed surfaces doubles the genus. Glue
opposite rim points of a filling of genus g: the closed surface N has odd Euler characteristic 1 − 2g,
and its orientable double cover has genus **2g**. "Every genus-2 surface is hyperelliptic" therefore
settles fillings of genus **1** (Bangert, Croke, Ivanov, Katz 2005). The first open case is genus 2,
whose double cover has genus 4. No orientable filling has a double cover of genus 3.

So the Klein quartic K is used here as the filling itself, K minus a disc. That is a filling of
genus 3, and its double cover has genus 6. K is not the cover for a non-orientable filling either:
all 28 orientation-reversing involutions of K are conjugate to mirror reflections, so none is free
of fixed points (checked by enumerating PGL(2,7)).

**The hole destroys most of the symmetry.** Only symmetries that fix the disc survive: at most 7
rotations, or 14 symmetries with reflections, out of 168 or 336.

![The Klein quartic as a glued 14-gon](01_klein_quartic_tessellation.png)

## What was computed

One regular hyperbolic 14-gon gives a controlled experiment. Side j is glued to side j + k (j odd).
The polygon and the hole stay the same and only the gluing changes.

| k | Surface | Hole at | Points linked by a handle |
| :-: | :--- | :--- | :-: |
| 1 | sphere, a control whose true cost is 1 | – | 26° apart |
| 3 | Wiman's curve y² = x⁷ − 1 | a fixed point of the order-7 symmetry | 77° |
| 5 | **Klein quartic** | a heptagon centre | 129° |
| 7 | Wiman's curve | a Weierstrass point | 180° |

![Four gluings](02_four_gluings.png)

### Hyperbolic, Bergman and flat metrics

For the hyperbolic metric the shortcuts have a closed formula, so the cost was scanned over 6000
hole positions with the best radius at each. Heptagon centres win on K.

| Hole position on K | Cost | Radius |
| :--- | :-: | :-: |
| heptagon centre (order 7) | **4.366** | 0.819 |
| heptagon vertex (order 3) | 5.800 | 0.733 |
| edge midpoint (order 2), the worst | 5.955 | 0.726 |

![Cost by hole position](03_puncture_map.png)

K has equally good heptagon centres everywhere, so its cost varies little. Wiman's curve has one
excellent kind of point (2.900) and many bad ones (up to 9.71).

### The best conformal metric

"Rescaled near the boundary" was taken to its limit: every metric conformal to K minus the round hole
is allowed. Lower bounds come from duality, upper bounds from explicit metrics.

| Hole radius r | Wiman, k = 3 | **Klein, k = 5** | Wiman, k = 7 | Control (lower bound only) |
| :-: | :-: | :-: | :-: | :-: |
| 0.05 | 1.001 – 1.025 | **1.006 – 1.022** | 1.009 – 1.026 | 0.995 |
| 0.1 | 1.019 – 1.054 | **1.036 – 1.055** | 1.049 – 1.069 | 0.995 |
| 0.15 | 1.047 – 1.079 | **1.086 – 1.107** | 1.114 – 1.135 | 0.995 |
| 0.25 | 1.134 – 1.171 | **1.234 – 1.260** | 1.310 – 1.339 | 0.993 |
| 0.35 | 1.252 – 1.285 | **1.429 – 1.461** | 1.569 – 1.598 | 0.991 |
| 0.5 | 1.464 – 1.502 | **1.742 – 1.776** | 2.007 – 2.037 | 0.986 |
| 0.65 | 1.688 – 1.727 | **2.045 – 2.074** | 2.503 – 2.535 | 0.980 |
| 0.82 | 1.950 – 2.015 | **2.382 – 2.409** | 3.158 – 3.194 | 0.973 |
| 1 | 2.227 – 2.281 | **2.831 – 2.857** | 4.028 – 4.061 | 0.964 |
| 1.25 | 2.617 – 2.723 | **3.878 – 3.920** | 5.947 – 5.968 | 0.953 |
| 1.5 | 3.161 – 3.278 | **5.927 – 5.969** | 9.483 – 9.509 | 0.957 |

![Cost by hole size](04_cost_by_hole_size.png)

The control column shows how weak the lower bounds are: the true value there is 1.

The optimal metric is thick at the rim and thin at the far corners, and leaves the paths between
opposite rim points almost no slack.

![Optimal metric](05_optimal_metric.png)

These numbers mark the rim uniformly by angle. A symmetric filling could also stretch the rim
unevenly. Stretches of up to 90% lower the bound for K by at most 0.0% at r = 0.15, 2.1% at r = 0.5, 1.1% at r = 0.82, 6.9% at r = 1.25,
so no computed value comes near 1 this way.

## The price of handles

Let M be an orientable filling: ∂M has length 2π and distances on ∂M equal arc length. Glue the flat
unit disc D to M along arc length. The result is a closed Riemann surface X with coordinate w on D.
Let ω_j = (Σ_m c_{j,m} wᵐ) dw be holomorphic 1-forms on X with (i/2)∫ω_i∧ω̄_j = δ_ij, and set

> x_n = (π/n) Σ_j |c_{j,n−1}|².

Some unit combination ω of the ω_j has |c_{n−1}|² = Σ_j|c_{j,n−1}|², and its mass on D is at least
(π/n)|c_{n−1}|². Its total mass is 1, so 0 ≤ x_n < 1. On the sphere all x_n vanish.

**Theorem.** Area(M) ≥ 14ζ(3)/π + (32/π) Σ_{n odd} x_n / (n³(1 − x_n)).

*Proof.*

1. **A test function.** Fix n and θ. Let u be harmonic on X minus the centre of D with
   u = Re(e^{−iθ}w^{−n} + Σ_{m≥1} γ_m wᵐ) near it. Write du = Re Ω and c = e^{−iθ}. Then Ω depends
   real-linearly on c, so Ω = cA + c̄B with B holomorphic on X.
2. **The coefficient.** For ε → 0, ∫_{|w|>ε} Ω̄∧ω_j = 2∫d(uω_j) = −2∮_{|w|=ε} uω_j = −2πi·c·c_{j,n−1}.
   Comparing the parts in c gives B = −π Σ_j c̄_{j,n−1} ω_j. Hence γ_n = αe^{−iθ} − x_n e^{iθ}, with α
   independent of θ.
3. **Energy and flux on M.** Fourier series on |w| = 1 give ∫_M|∇u|² = πn − πΣ m|γ_m|² ≤
   πn(1 − |γ_n|²). The flux of u through ∂M against f = cos(nt + θ) is πn(1 + T), where
   T = −Re(γ_n e^{−iθ}). Its mean over θ is x_n, and |T| ≤ |γ_n| < 1.
4. **Lower bound.** Every extension of f to M satisfies, by Green and Cauchy–Schwarz,
   ∫|∇f|² ≥ (flux)²/∫|∇u|² ≥ πn(1 + T)/(1 − T). This is convex in T, so its mean over θ is at least
   πn(1 + x_n)/(1 − x_n).
5. **Distance functions.** For y ∈ ∂M, d_M(y, ·) is 1-Lipschitz and restricts to
   π/2 − Σ_{n odd} (4/πn²) cos n(t − y). So Area(M) is at least the energy of its harmonic extension.
   Averaging over y removes the cross terms and leaves
   Σ_{n odd} (16/π²n⁴)·πn(1 + x_n)/(1 − x_n), which is the claim, since Σ_{n odd} 1/n³ = 7ζ(3)/8. ∎

With x = 0 this is the constant 14ζ(3)/π ≈ 5.357 of Chen, Li and Zhong. We did not find the handle
term in our search of the literature, which was limited to search results.

This repository's [torus calibration](../directions/README.md) gives Area ≥ 5.917 for every genus,
which is stronger when x₁ is small. The handle inequality is the better one for x₁ > 0.0522. The two
arguments are independent.

For a round hole of radius r at a heptagon centre x₁ = πB tanh²(r/2) with B = 0.4738474. So on K:

- a round hole with uniform rim and **r ≥ 0.4825 cannot carry a counterexample**, whatever the
  metric. This part needs no finite elements;
- for smaller holes only the 11 computed sizes are covered.

![Price of handles](06_price_of_handles.png)

## Status of each claim

| Claim | Status |
| :--- | :--- |
| Genus bookkeeping, no free reflection on K, surviving symmetry | proved, group facts enumerated by computer |
| Handle inequality, r ≥ 0.4825 excluded | proof above. Not formalised in Lean |
| Hyperbolic costs | exact formula, minimised numerically |
| Bergman and flat metrics | exact densities, shortest paths on a graph (within 0.3% of the exact hyperbolic values) |
| Lower bounds in the table | valid for every metric in the class, up to floating point and a polygon in place of the round rim |
| Upper bounds in the table | explicit metrics. Shortcuts checked on a finer graph, not proved |
| Best rim stretch, holes between the computed sizes, holes that are not round | not settled |

Not covered: metrics in other conformal classes, except through the inequality. The Klein quartic is
one point in the moduli space of genus 3.

## Reproduce

```bash
pip install -r requirements.txt          # figure 0 also needs: pip install mitsuba
cd scripts/klein_quartic
python3 surface.py                       # groups, genus, shortest geodesics
python3 conformal.py                     # accuracy of the conformal maps and densities
python3 round_hole.py                    # hyperbolic costs
python3 handle_cost.py                   # constants of the theorem, energy check
python3 marking.py                       # uneven rims
python3 ../memguard.py --max-gb 3 -- python3 canonical.py 5 .25 .35 .5 .65 .7 .75 .82 .9 1.0 1.1 1.25 1.5
python3 ../memguard.py --max-gb 3 -- python3 sweep.py --workers 2      # under an hour
python3 fig_tessellation.py; python3 fig_gluings.py; python3 fig_punctures.py
python3 fig_costs.py; python3 fig_metric.py
python3 sculpture.py && python3 render_surface.py --spp 320            # about 25 minutes
```

`pytest tests/test_klein_quartic.py` checks the main ingredients in seconds. Data are in
[`results/klein_quartic`](../../results/klein_quartic).

## References

- V. Bangert, C. Croke, S. Ivanov, M. Katz, *Filling area conjecture and ovalless real hyperelliptic
  surfaces*, GAFA 15 (2005).
- Chen, Li, Zhong, [arXiv 2609.08251](https://arxiv.org/pdf/2609.08251): the bound 14ζ(3)/π.
- S. Sabourau, [*Isosystolic genus three surfaces critical for slow metric
  variations*](https://arxiv.org/pdf/1007.0877), Geom. Topol. 15 (2011): Calabi's flat genus-3
  metrics. We could only read search extracts of this paper. That the metric used here is one of
  Calabi's is our reading, not checked against the source.
- P. Scholl, A. Schürmann, J. Wills, [*Polyhedral models of Felix Klein's
  group*](https://math.ucr.edu/home/baez/klein_quartic_scholl.pdf): the tetrahedral model behind
  figure 0.
