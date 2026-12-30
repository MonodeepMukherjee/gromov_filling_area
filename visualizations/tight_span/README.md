# Calibrations that vary from point to point, tested in the tight span of six points

**Outcome.** The conjecture stays open, and the best constant 6.0289 does not move. For six equally spaced points the programme can be carried
out completely: a varying calibration exists and its value is between **4.7039 and 4.7075**. But it calibrates a different surface, not the hemisphere,
whose image has area 4.7294. So this step does not lead to a formula for a calibration of the hemisphere in E(S¹).

![Least-area surface and hemisphere in E(X₆)](00_surfaces.png)

## 1. What was tested

E(X) is the tight span (injective hull) of X, and X₂ₙ is 2n equally spaced points on the circle of length 2π. The proposal: look for a closed 2-form on E(X₂ₙ)
that depends on the point, has comass ≤ 1 for the Busemann–Hausdorff area, and equals the area on the hemisphere. Start with n = 3, then let n → ∞.

Areas are normalised so that the round hemisphere has area 2π. Fₙ is the least area of a filling in E(X₂ₙ), and Hₙ the area of the image of the hemisphere.

| Claim in the proposal | Finding | Status |
| :-- | :-- | :-- |
| Forms need comass ≤ 1 only on T_f E(S¹), so there is more room than in C(S¹) | No extra room (section 2) | proof on paper |
| E(X₄) is a square with four fins | A square without fins | proof on paper; also Lean, [`TightSpanFour`](../../GromovFillingArea/TightSpanFour.lean) |
| E(X₆) is a complex of 3-cells, with one constant form on each | It is one 3-cell. One constant form gives only 4π³/27 = 4.5935 | proof on paper |
| A calibration on E(X₆) can be found by a finite convex programme | Yes, after cutting the cell into smaller ones: ≥ 4.7039 | numerical |
| It equals the area on the hemisphere | Impossible for n = 3, because F₃ ≤ 4.7075 < H₃ = 4.7294 | numerical |
| If it works for X₆, the limit gives the formula on E(S¹) | Does not follow (section 5) | – |

## 2. Restricting to the tight span gives no extra room

Functions in E(S¹) satisfy f(s) + f(s+π) = π. This holds on all of E(S¹), not only on the hemisphere. So tangent vectors are odd: u(s+π) = −u(s).

> **Proposition (on paper).** Every 2-form of comass ≤ 1 on the odd functions extends to C(S¹) with comass ≤ 1.

**Proof.** The projection Pu(s) = (u(s) − u(s+π))/2 onto the odd functions has norm 1, so pulling back by P does not raise the comass. ∎

At interior points of the hemisphere |f′| < 1, so every small smooth odd perturbation stays in E(S¹), and T_f E(S¹) is no smaller than the odd functions.
The room comes from letting the form **vary with the point**, not from the smaller space.

## 3. E(X₂ₙ) is a single cell

> **Proposition (on paper).** E(X₂ₙ) is the set of f with f(x) + f(x̄) = π and |f(x) − f(y)| ≤ π/n for neighbours x, y. In the coordinates f₀, …, fₙ₋₁ it is a
> parallelepiped in ℓ^∞ₙ: a cube, up to a linear map.

**Proof.** If f is in E, some y has f(x̄) = d(x̄, y) − f(y). With f(x) ≤ d(x, y) + f(y), which holds in E, this gives f(x) + f(x̄) ≤ d(x, y) + d(y, x̄) = π; the
opposite inequality is part of the definition. Conversely, a 1-Lipschitz f with f(x) + f(x̄) = π satisfies f(x) + f(y) = π + f(y) − f(x̄) ≥ π − d(y, x̄) = d(x, y),
with equality at y = x̄. The Lipschitz condition only has to be checked for neighbours. That is n conditions |ℓᵢ| ≤ π/n with ℓᵢ linearly independent. ∎

For n = 3 the boundary circle becomes the hexagon through six of the eight corners.

## 4. The value for six points

![Bounds from both sides](01_bounds.png)

In a 3-dimensional cell a closed 2-form is a flow without sources, and the hexagon cuts the surface of the cube into two halves. Largest flow equals
smallest cut, so **a calibration with value F₃ always exists** (up to an arbitrarily small loss), whatever the least-area surface is. Its existence is therefore no evidence for the conjecture.

- **Lower bound 4.7039.** The cube is cut into 10,368 tetrahedra with a constant form on each, and the forms agree on shared faces. The linear programme uses cutting
  planes for the comass, and the result is divided by its measured comass.
- **Upper bound 4.7075.** An explicit surface of 6,144 triangles with the hexagon as boundary. (The figure shows one with 1,536 triangles and area 4.7122.)
- **Check.** The saved form integrates to 4.7040 over that surface and to 4.7039 over the hemisphere, as a closed form must. The areas are 4.7122 and 4.7295 (triangulated).

The colours show the calibration divided by the area. On the hemisphere it falls short mostly near the rim. The patchy pattern comes from the mesh of the calibration.

## 5. What this means for n → ∞

![Ceiling for every n](02_ceiling.png)

- **No finite n reaches 2π this way.** A calibration of E(X₂ₙ) proves at most Fₙ ≤ Hₙ, and numerically Hₙ ≈ 2π − 4.54/n. To pass the known 6.0289 with this area,
  at least 18 antipodal pairs of equally spaced points are needed.
- **What a proof would need** is Fₙ → 2π. The case n = 3 says nothing about this.
- **From n = 4 on, a new obstacle appears.** Surfaces no longer separate the cell, so the best calibration measures the cheapest *average* of surfaces, which can cost less than any single one.
  For square-celled surfaces this happens at n = 7 ([`CalibrationGapN7`](../../GromovFillingArea/CalibrationGapN7.lean)). Whether it happens for this area is not known here.
- **Useful next test:** compute F₄ in the same way and see whether Hₙ − Fₙ shrinks. It was 0.022 to 0.026 at n = 3.

## Reliability

Nothing here was formalised in Lean, and the paper proofs are not refereed. The numbers are floating-point results, not interval-certified. In particular the comass is found by a
search. The search has no false local maxima, because the ratio form/area is quasi-concave, but it carries no error bound.

## Reproduce

```bash
pip install numpy scipy matplotlib highspy pytest
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/tight_span/run.py lower
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/tight_span/run.py upper
python3 scripts/tight_span/render.py
python3 -m pytest tests/test_tight_span.py
```

Data: [`results/tight_span`](../../results/tight_span).
