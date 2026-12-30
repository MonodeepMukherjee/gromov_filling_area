# The filling function of spherical caps

**Outcome.** The conjecture stays open for genus ≥ 2 and the constant 6.0289 for the hemisphere does not move. New here is a filling function that
starts at a solved problem and ends at Gromov's, with explicit bounds in between that hold for every genus. They show where a
counterexample would have to save its area: near the rim.

![Largest saving inside each circle](00_hemisphere.png)

## 1. The filling function

The cap of radius ρ in the unit sphere has area A(ρ) = 2π(1 − cos ρ). With s = sin ρ, rim points at angle t have distance

> ω_ρ(t) = 2 arcsin(s · sin(t/2)).

Let **F(ρ)** be the least area of a compact oriented surface, of any genus, whose rim points are at least that far apart, and
**D(ρ) = A(ρ) − F(ρ)** ≥ 0 the saving. At ρ = 90° we have ω(t) = t, so Gromov's conjecture is D(90°) = 0.

**D is non-decreasing (on paper).** Take a filling N of the rim at ρ₁ and glue the spherical ring between ρ₁ and ρ₂ to it. A path between points of the
outer rim enters N and leaves it at rim points, where N is no shortcut compared with the cap. So replacing each such piece by a geodesic of the cap
does not make it longer, and the result fills the rim at ρ₂ with the same saving. ∎

Consequences:

- Gromov's conjecture is equivalent to D(ρ) = 0 for all ρ < 90°. For one direction use monotonicity. For the other, ω_ρ(t) ≥ (2ρ/π) t, so
  F(ρ) ≥ (2ρ/π)² F(90°), and with F(90°) ≤ F(ρ) + 2π − A(ρ) this gives D(ρ) → D(90°).
- For small ρ, D(ρ) = 0 by the theorem of Burago and Ivanov that metrics close to a flat one are minimal fillings, among all orientable competitors.
  It gives no explicit radius. The question becomes how far this interval reaches.
- D(ρ) ≤ D(90°) ≤ 2π − 6.0289 = 0.2543 for every ρ.

(Gluing gives a metric that is only piecewise smooth. The Lean theorem behind 6.0289 is for C¹ surfaces, so this step uses a routine smoothing.)

## 2. A lower bound for every genus

> **Bound.** If h is a function on the circle with |h(a) − h(b)| ≤ ω(a − b), with Fourier modes of amplitude hₙ, then every oriented filling, of any
> genus, has area at least **π Σ n hₙ²**.

**Proof (on paper).** Extend each rotated copy h(· − a) to a 1-Lipschitz function f_a on the surface M. Let cₙ(x) be the n-th
Fourier coefficient of a ↦ f_a(x), a map from M to the plane. By Stokes its signed area is πn times the square of its rim amplitude, for every genus.
Pointwise |Jac cₙ| ≤ ½|∇cₙ|², and by Parseval the sum of the |∇cₙ|² is controlled by the mean of |∇f_a|² ≤ 1. ∎

For the cap we use the signed distance to a diameter, **h(t) = arcsin(s cos t)**. This gives

| radius ρ | bound / area of the cap | largest saving, share of 2π |
| :-: | :-: | :-: |
| 15° | 99.995% | 0.00017% |
| 30° | 99.92% | 0.011% |
| 45° | 99.55% | 0.13% |
| 60° | 98.37% | 0.81% |
| 75° | 95.18% | 3.6% |
| 90° | 95.95%, from 6.0289 (this bound: 85.26%) | 4.0% |

- For small ρ the bound misses the area of the cap by πs⁶/96 only.
- At 90° it is 14ζ(3)/π ≈ 5.357, the bound of Chen, Li and Zhong. So one formula joins the flat disc, where it is sharp, to their bound.
- Together with D ≤ 0.2543, every filling of every cap rim has at least 94.8% of the area of the cap. The weakest point is near 77°.

![Lower bounds](01_lower_bounds.png)

**What it means for a counterexample.** Let M agree with the hemisphere outside radius ρ, with anything inside and no shortcuts on the rim. Then the
inside has no shortcuts either: a shortcut between two points of the inner circle, continued along their great circle to the equator, would be one for M. So the saving is at
most D(ρ). Handles inside radius 45° save at most 0.13% of 2π.

![Largest saving](02_largest_saving.png)

**Is h the best choice?** The bound is a convex function of h, so I looked for better ones by ascent with linear programmes, from 6 starts at ρ = 30°, 60°, 75° and 90°.
None beats arcsin(s cos t) (at 90° the search returns the same value). This is evidence, not a proof. A first version of the search reported gains of 0.1%, more than the cap
allows at 30°: it enforced the Lipschitz condition at grid points only. Each candidate is now extended to the whole circle before it is scored.

## 3. What Lean proves

[`CapProfile.lean`](../../GromovFillingArea/CapProfile.lean) and [`CapFilling.lean`](../../GromovFillingArea/CapFilling.lean) prove a simpler version with three
functions, for compact oriented C¹ surfaces of every genus with a continuous Riemannian metric.

| Theorem | Statement |
| :-- | :-- |
| `abs_profile_sub_le` | x + x³/6 at x = s cos t is 1-Lipschitz for ω_ρ |
| `three_function_bound` | \|∮ f₀df₁ + f₁df₂ + f₂df₀\| ≤ (3√3/2) · area, for 1-Lipschitz f₀, f₁, f₂ |
| `riemannianArea_ge` | area ≥ π(s + s³/8)² |
| `riemannianArea_ge_cap` | area ≥ 2π(1 − cos ρ) − (47/64)π sin⁶ρ |

The three functions are the copies of x + x³/6 rotated by 120°. Their cyclic form sees the first Fourier mode and not the third, which is all there is.
At 30° this gives 99.2% of the cap and at 45° 96.4%. At 90° it gives 63%, weaker than the bounds already in the repository.

Not in Lean: the monotonicity of D, the bound with all Fourier modes, and the table above.

## 4. What this does not do

- It does not improve any bound at 90°, and it does not prove D(ρ) = 0 for any explicit ρ.
- I found no source for the bounds on caps, but I only ran two searches. The method is the one of Chen, Li and Zhong with another boundary function.

## Reproduce

```bash
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/cap_filling/caps.py   # results/cap_filling, seconds
python3 scripts/cap_filling/render.py
python3 -m pytest tests/test_cap_filling.py
```

## Sources

- D. Burago, S. Ivanov, *Boundary rigidity and filling volume minimality of metrics close to a flat one*, Ann. of Math. 171 (2010),
  [link](https://annals.math.princeton.edu/2010/171-2/p10).
- G. Chambers, *On minimal higher genus fillings*, [arXiv:2202.01342](https://arxiv.org/abs/2202.01342): for discs with unique interior geodesics, a bound with the
  factor 1 + 2G/π for genus G.
