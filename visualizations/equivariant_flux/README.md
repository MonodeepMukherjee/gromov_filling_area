# Equivariant distance maps and closed 2-forms ("Strategy B"), solved for few axes

**Outcome.** The conjecture stays open, and the best bound 6.0289 does not move. For three axes the exact problem is now solved to within 0.06%:
the best genus-independent bound V₃ satisfies **5.3825 ≤ V₃ ≤ 5.3856**, so n = 3 does not reach 2π = 6.2832. No finite n does.
Only the limit n → ∞ can work, and whether Vₙ → 2π is open.

![Bounds for n axes](03_bounds.png)

## 1. The problem

Take pₖ = (k−1)π/n and Φₖ(x) = d(pₖ, x) − d(pₖ′, x), where pₖ′ is the antipode. Vₙ is the largest rim integral of a closed 2-form ω on ℝⁿ whose value on every
admissible Jacobian is at most 1. Admissible means that Φₖ/2 is 1-Lipschitz for every k. Then Area(M) ≥ Vₙ for every oriented filling M of any genus, by Stokes.

(Φ + π)/2 is the map gᵢ of [directions](../directions/README.md) and [polyhedral](../polyhedral/README.md). So the bound **6.0289, proved in Lean, is already this strategy** with n = 21 and
forms of the special type Σ W(yᵢ, yⱼ) dyᵢ∧dyⱼ. New here: general closed forms, upper bounds for Vₙ, and a check of each step of the outline.
([tight_span](../tight_span/README.md) solved n = 3 for a different area, Busemann–Hausdorff, with value 4.70 to 4.71.)

## 2. The steps of the outline, checked

| Claim | Finding | Evidence |
| :-- | :-- | :-- |
| Φ(s + π) = −Φ(s) on the rim, and Φ ≠ 0 there | Correct | direct |
| The bound does not depend on the genus | Correct, for oriented M | Stokes |
| Φ(M) must pass through the origin | **False for n ≥ 3**; true for n = 2 | section 3 |
| α should be singular at 0, which gives "massive freedom" | **No gain at all** | section 4 |
| "Odd" α means A\*α = −α | **Sign error.** Then the two half circles cancel and the rim integral is 0. The example \|y\|⁻² Σ cᵢⱼ(yᵢdyⱼ − yⱼdyᵢ) has A\*α = +α, and that is the right condition | direct |
| On [0, π/3], Φ(s) = (π − 2s, π/3 − 2s, −π/3 − 2s) | **Wrong.** It is (2s − π, −π/3 − 2s, π/3 − 2s), and the hexagon winds round (1, −1, 1), not (1, 1, 1) | direct |
| \|u × v\| ≤ 4√3 for n = 3 | True but not sharp. The maximum is **6** | 4·√(sin²a + sin²b + sin²(a+b)) ≤ 6 |
| Some finite n ≥ 3 and some α give exactly 2π | **Impossible** | section 5 |
| The strategy avoids non-orientable counterexamples | Stokes does need orientation. But I know of no non-orientable counterexample, and this repository has none | – |

With a constant field B, the norm bound 1/(4√3) gives area ≥ 4.3865, and the sharp 1/6 gives 5.0651. Fields that vary raise this to 5.3825.

## 3. The image can miss the origin

![Zero sets](05_origin.png)

**Where the argument breaks.** The loop that generates π₁(ℝPⁿ⁻¹) is *half* of the rim. The whole rim is twice the generator, hence trivial for n ≥ 3, and can bound a surface away from 0.
For n = 2 the rim winds an odd number of times round 0, so there the claim holds.

**Counterexample, n = 3.** Multiply lengths of the round hemisphere by 1.6 on a disc of radius 0.28 whose centre lies at distance 0.8 from the pole, towards p₁. Lengths only grow and the rim is unchanged, so
this is still an isometric filling. The disc blocks the direct path from p₁ to the pole.

- Outside the disc, max|Φₖ| ≥ 0.0270 on a grid of spacing 0.006. Φₖ is 2-Lipschitz and detours cost at most a factor π/2, so it stays above 0.027 − 0.006π > 0.008 everywhere there.
- Inside, Φ₂ < 0. It is negative on the edge of the disc (at most −0.005 in 720 samples), and any path from p₂′ into the disc crosses the edge.

This metric jumps at the edge of the disc. Smoothing it changes Φ by an arbitrarily small amount. The numbers are floating point.

## 4. A singularity at the origin gains nothing

![Singular form and parity](07_singularity_and_parity.png)

> **Proposition (on paper).** For n ≥ 2, a 2-form that is closed on ℝⁿ∖{0} and has bounded comass is closed on ℝⁿ as a current, with no mass at 0.

**Proof.** The admissible Jacobians span all bivectors, so bounded comass means bounded coefficients. For n = 2 there is nothing to show. For n ≥ 3 take a cut-off χ that is 0 near 0 and 1 outside the ball of radius ε, with |dχ| ≤ C/ε.
For a test form η, ∫ω∧d(χη) = 0, and |∫ω∧dχ∧η| ≤ C′ε⁻¹εⁿ → 0. So ∫ω∧dη = 0. ∎

After mollifying (and shrinking by a factor close to 1), smooth forms on all of ℝⁿ reach the same supremum. A form such as d(|y|⁻² Σ cᵢⱼ(yᵢdyⱼ − yⱼdyᵢ)) is not admissible, because its comass grows like 1/|y|².
Evenness costs and gains nothing either: averaging ω with A\*ω keeps the value and the bound.

## 5. No finite n reaches 2π

![Loss near the rim](06_rim_loss.png)

> **Proposition (on paper).** Vₙ < 2π for every n.

**Proof.** Test the form on the round hemisphere. There dΦₖ/2 is a unit covector aₖ. Between two neighbouring rim points and close to the rim, all ±aₖ lie close to the direction of the rim. So some linear map T of the
tangent plane has det T > 1 and |T aₖ| ≤ 1 for all k. The covectors T aₖ are admissible too, so |ω| ≤ 1/det T < 1 there. On an open set the density is below 1, and it is at most 1 elsewhere, uniformly in ω. ∎

The share of area lost gives the ceiling Hₙ in the first figure: 5.5092, 5.7268 and 6.1822 for n = 3, 4 and 21, and about 2π − 2.12/n for large n. To beat 6.0289 at all, n ≥ 9 is needed.

## 6. The solution for three and four axes

![Surfaces](01_surfaces.png)
![Streamlines](02_flux.png)
![Convergence](04_convergence.png)

| n | Closed form (lower bound for Vₙ) | Surface (upper bound) | Hemisphere image Hₙ | Hₙ as share of 2π |
| :-: | :-: | :-: | :-: | :-: |
| 2 | π²/2 = 4.9348 | 4.9348 | 4.9348 | 78.5% |
| 3 | **5.3825** (before: 5.3778) | **5.3856** | 5.5092 | 87.7% |
| 4 | 5.5994 (earlier work; here 5.5922) | **5.6110** | 5.7268 | 91.1% |
| 5 | 5.7070 (earlier work) | **5.7568** | 5.8462 | 93.0% |
| 6 | 5.7995 (earlier work) | **5.8548** | 5.9226 | 94.3% |
| 8 | 5.8763 (earlier work) | **5.9904** | 6.0153 | 95.7% |

- **The hemisphere is not the cheapest surface** for n = 3, 4, 5, 6 and 8, so no form calibrates it there. The best form calibrates another surface to within 0.06% (n = 3).
- **Area.** The least area of a flat piece with bivector A is sup over weights λ of 2√(Σ λᵢλⱼAᵢⱼ²), by John's theorem. This is a supremum of Euclidean norms, hence convex for every n.
  Three weights suffice, which gives a closed formula: the largest, over triples, of the smallest disc diameter round a triangle with sides |Aᵢⱼ|, |Aⱼₖ|, |Aᵢₖ|.
- **Forms.** ω = dα with one unknown per edge of a triangulated cube, so ω is closed by construction. Comass is imposed by cutting planes, and each cell is certified by a semidefinite bound.
- **Check.** A saved n = 3 form (value 5.3810) integrates to 5.3812 over the hemisphere, 5.3810 over the least surface and 5.3849 over a rough third surface; the differences are quadrature error. On no triangle does it exceed the area.

## 7. What is left

- **Vₙ → 2π is the open question.** It would prove the conjecture for oriented fillings of every genus. The upper bounds leave room for it, and nothing here decides it.
- **From n = 4 on, forms see averages of surfaces**, which can be cheaper than any one surface. So the upper bounds above may not be sharp, and Vₙ could stay below 2π even if the conjecture is true.
- **Loss at the rim** is the visible obstacle. Unequally spaced points or more points near the loss would only move it, by the proof in section 5.

## Reliability

Nothing here is formalised in Lean, and the paper proofs are not refereed. The bounds are floating-point results with certificates (semidefinite for forms, explicit surfaces for areas), not interval arithmetic.
"Earlier work" values come from [`results/directions`](../../results/directions).

## Reproduce

```bash
pip install numpy scipy matplotlib highspy clarabel pytest
```

```bash
sh scripts/equivariant_flux/run_all.sh /tmp
```

```bash
python3 scripts/equivariant_flux/flux_claims.py && python3 scripts/equivariant_flux/flux_render.py
```

```bash
python3 -m pytest tests/test_equivariant_flux.py
```

The bounds take about 25 minutes, mostly for n = 4 with 31,104 cells; the rest takes about two minutes. Data: [`results/equivariant_flux`](../../results/equivariant_flux). All figures are 3840 × 2160.
