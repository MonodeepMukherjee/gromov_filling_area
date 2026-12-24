# Fritz John's theorem against the filling area conjecture

**Outcome.** No counterexample, and the conjecture stays open. John's theorem gives an exact
reformulation of the problem, not a way around it.

1. **A closed formula.** The John area of a flat face in ℓ∞ᴺ is the diameter of the smallest disc
   around a triangle whose sides are three shadow areas of the face. No ellipse has to be computed.
2. **The transfer has no slack.** The least John area with n anchor pairs, Jₙ, tends to the least
   Riemannian area over all genera. The search is therefore as hard as the conjecture itself.
3. **The proposed test needs a correction.** "John area below 2π" is passed by the round hemisphere for
   every finite n. A counterexample needs John area below **2π(1 − 1/n)²**.
4. **Two-sided bounds.** 5.3778 ≤ J₃ ≤ 5.3852 and 5.5993 ≤ J₄ ≤ 5.6162, for surfaces of every genus.
   For n ≤ 12 the corrected test cannot be passed.
5. **Handles did not pay.** 53 descents from surfaces with 1, 2 or 3 handles, two of them from the
   punctured Klein quartic, all end 0.00% to 0.91% above the disc.

![The John unit ball](01_john_ball.png)

## The proposed framework, claim by claim

| Claim | Verdict |
| :--- | :--- |
| John position: 2 or 3 contact pairs, weights of total 2, ‖v‖₂ ≤ √2 ‖v‖_B, and 2/√3 for the regular hexagon | correct |
| The face-by-face John metric creates no shortcuts beyond those of d_∞ | correct |
| Area below 2π gives a counterexample if d_∞ ≥ d on the rim | correct, but **the hypothesis fails for every finite N**. The loss is a factor 1 − 1/n, which gives the corrected test |
| Smoothing costs no area in the limit | correct, by an elementary argument below. The measurable Riemann mapping theorem is not needed. It controls angles, not lengths. One step was missing: John's metric can make the rim longer than 2π, which a thin collar repairs |
| Regular 2N-gon slices orthogonal to (1, …, 1) | possible exactly when N is not a power of 2, after changing signs. Regular slices exist for every N, but not always orthogonal to that vector |
| Rounder slices drive the distortion to 1 and so help | the distortion does tend to 1, but that removes only the loss of the transfer. It does not make area cheap. The hemisphere already has distortion 1 away from the rim |
| Joint optimisation of ellipses and vertices is an SDP because log det is concave | **false**. Minimising a concave function is not a convex problem. For fixed vertices it becomes convex in P = A⁻¹: maximise det P subject to the linear constraints aₖᵀP aₖ ≤ 1. In the vertices it stays non-convex: the maps diag(1, 0) and diag(0, 1) have area 0, their average has density 1/4 |

The convex problem that does belong here is the dual one: calibrations. It is the program of
[directions](../directions/README.md), and it supplies the lower bounds below.

## The formula

A linear map ℝ² → ℓ∞ᴺ has rows a₁, …, a_N, and its unit ball is B = {v : |⟨aᵢ, v⟩| ≤ 1}. Its John
density is J = π / |E|, with E the largest ellipse in B.

> **J = max over triples {i, j, k} of D(|aᵢ∧aⱼ|, |aⱼ∧aₖ|, |aₖ∧aᵢ|)**, where D(x, y, z) is the
> diameter of the smallest disc containing a triangle with sides x, y, z, and D = max(x, y, z) if
> there is no such triangle.

*Proof.* By John's theorem and duality, J is the maximum of √det(Σ cᵢ aᵢaᵢᵀ) over weights c ≥ 0 of
total 2, and at most three weights are needed. Cauchy–Binet gives

det(Σ cᵢ aᵢaᵢᵀ) = Σ_{i<j} cᵢcⱼ (aᵢ∧aⱼ)².

For three rows with squared shadows p, q, r the maximum over c is 4pqr / (2pq + 2qr + 2rp − p² − q² − r²)
if the triangle is acute. By Heron's formula this is (2R)², with R the circumradius. If the triangle is
not acute, one weight is 0 and the maximum is the largest of p, q, r. ∎

![Ellipse and triangle](02_ellipse_and_triangle.png)

**Flat faces are optimal.** Let c be the optimal weights for a. The constant 2-form
(1/2J) Σᵢⱼ cᵢcⱼ (aᵢ∧aⱼ) dxᵢ∧dxⱼ is at most the John density on every plane, with equality on the plane
of a: use Cauchy–Schwarz and the fact that Σ cᵢ bᵢbᵢᵀ has determinant at most 1 if all |bᵢ| ≤ 1. By
Stokes, a flat region has the least John area among all oriented surfaces with the same boundary, of
every genus. So a handle glued into a flat face never saves area.

The algebra is verified in Lean, in [`JohnArea`](../../GromovFillingArea/JohnArea.lean): `det_gram`,
`det_gram_le_one`, `john_calibration`, `triple_le`, `triple_attained`, `two_contact_le` and
`threshold`. The Lean file does not define John's ellipse. The step from ellipses to weights, and the
use of Stokes, are proved on paper only.

## The transfer theorem

Let pᵢ = iπ/n for 0 ≤ i < n, and let γₙ be the rim curve s ↦ (d(s, pᵢ))ᵢ in ℓ∞ⁿ. Let Jₙ be the least
John area over Lipschitz maps of compact oriented surfaces with boundary γₙ, and A* the least area
over oriented Riemannian fillings of the circle of length 2π. Both allow every genus.

> **Jₙ ≤ A\* ≤ Jₙ / (1 − 1/n)²**, so Jₙ → A\*.

*Left.* On a filling M the map x ↦ (d(x, pᵢ))ᵢ has 1-Lipschitz coordinates. The unit disc of M lies in B
at almost every point, so J ≤ 1 and the John area is at most Area(M).

*Right.*

1. **Rim distances.** max |d(s, pᵢ) − d(t, pᵢ)| ≥ (1 − 1/n) d(s, t), with equality for antipodal points
   halfway between anchors.
2. **Enlarge.** Approximate the surface by a piecewise linear one with rim γₙ and non-degenerate faces.
   This changes the area by as little as we like. Its John metric has distances at least d_∞. Enlarge it
   by 1/(1 − 1/n), so that d ≥ d_circle on the rim.
3. **Collar.** The rim may now be longer than 2π. Glue on a thin cylinder whose metric runs from ds² at
   the free end to the present rim metric, and is never below ds². Its area is as small as we like,
   and no shortcut appears.
4. **Smooth.** Take a smooth metric that is at least (1 − ε)g everywhere, at most (1 + ε)g away from
   the edges, and at most C·g in thin strips along them. The strips have area tending to 0. ∎

The functional is Ivanov's inscribed Riemannian area. That it links filling problems to ℓ∞ is known:
see Creutz for discs. We did not find the formula by enclosing discs or the factor (1 − 1/n)² in our
search, which was short.

## The hemisphere passes the uncorrected test

At a point of the hemisphere the rows are the unit directions to the anchors. J = 1 unless two
neighbouring directions, antipodes included, are more than 90° apart. In that case J = sin φ for this
angle φ. This happens in 2n lenses along the rim, so for n ≥ 3 the John area of the hemisphere is

Hₙ = 2π − 2n ∫_lens (1 − sin φ) = **2π (1 − π(4 − π)/(8n) + …)** ≈ 2π (1 − 0.337/n).

The constant comes from the flat limit of a lens over a chord of length h, where the integral is
h²(4 − π)/8. The corrected bar 2π(1 − 1/n)² ≈ 2π(1 − 2/n) lies below Hₙ, as it must.

![Lenses](03_hemisphere_lenses.png)

## Bounds on Jₙ

Lower bounds are calibrations from [directions](../directions/README.md). They hold for John area too:
retract the surface to the tight span of the anchors, which is a 1-Lipschitz map, and use that John's
metric makes every coordinate 1-Lipschitz. Upper bounds are explicit surfaces.

| n | Jₙ at least | Jₙ at most | Surface | Hemisphere Hₙ | Corrected bar | Gap |
| :-: | :-: | :-: | :-- | :-: | :-: | :-: |
| 2 | 4.9348 | 4.9349 | disc | 4.9348 | 1.5708 | 0.00% |
| 3 | 5.3778 | 5.3852 | disc | 5.5092 | 2.7925 | 0.14% |
| 4 | 5.5993 | 5.6162 | disc | 5.7268 | 3.5343 | 0.30% |
| 5 | 5.7069 | 5.7613 | disc | 5.8462 | 4.0212 | 0.95% |
| 6 | 5.7994 | 5.8662 | disc | 5.9226 | 4.3633 | 1.15% |
| 7 | 5.8247 | 5.9584 | disc | 5.9758 | 4.6162 | 2.29% |
| 8 | 5.8763 | 6.0153 | hemisphere | 6.0153 | 4.8106 | 2.36% |
| 9 | 5.8444 | 6.0457 | hemisphere | 6.0456 | 4.9645 | 3.44% |
| 10 | 5.8585 | 6.0698 | hemisphere | 6.0698 | 5.0894 | 3.60% |
| 11 | 5.9078 | 6.0895 | hemisphere | 6.0894 | 5.1927 | 3.07% |
| 12 | 5.9170 | 6.1058 | hemisphere | 6.1058 | 5.2796 | 3.19% |

![Two-sided bounds](04_two_sided_bounds.png)

- The last column is the most that handles can save at that n.
- For n ≤ 12 every lower bound exceeds the corrected bar. No surface seen by so few anchors can reveal
  a counterexample through this test.
- For n = 3 we expect both sides to have the same limit, since codimension 1 leaves no gap between
  surfaces and calibrations. The values agree with that, at about 5.38.

## The cheapest surface for three anchor pairs

For n = 3 the surfaces live in ordinary space. The best one found is 2.3% cheaper than the hemisphere.
It consists of six flat corners and one curved piece.

![Minimal surface](05_minimal_surface.png)

The corners have a reason. At an anchor the two rim directions differ in the sign of one coordinate, so
they span a plane with shadows (x, x, 0). That is one of the twelve sharp points of the solid in the
first figure. The computed corners lie in these planes to within 0.007 and carry 19% of the area.

## Handles

Discs were cut out of the hemisphere and joined in pairs by tubes, at random places and in two sizes.
The Klein quartic was mapped in with the largest map that its hyperbolic distances allow. All vertices
off the rim were then free.

| n | Disc | 1 handle | 2 handles | 3 handles | Klein quartic | Certified bound, any genus |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 3 | 5.3874 | 5.3875 | 5.3908 | 5.3901 | 5.4015 | 5.3778 |
| 4 | 5.6234 | 5.6241 | 5.6268 | 5.6460 | 5.6624 | 5.5993 |
| 6 | 5.8802 | 5.8825 | 5.8850 | 5.8864 | – | 5.7994 |

Each entry is the best run of its kind. The starting areas were 5.8 to 15.1. The meshes are similar in
size but not equal, and we did not separate mesh error from what is left of the handles. One more run,
the Klein quartic at n = 7 on a coarse mesh, went from 17.11 to 6.00 without a disc control.

![Handles](06_handles.png)

This is evidence from local descent. The certified lower bounds are what rules out larger savings.

## Finsler savings need round unit balls

The [Finsler study](../finsler/README.md) found surfaces that need only 0.93397 of 2π in Holmes–Thompson
area, with rims that run round several times. John's transfer multiplies the area of a face by J / HT,
where HT is its Holmes–Thompson density.

> If the unit ball has at most 2N sides, then J / HT ≥ π / (N sin(π/N)), with equality for the regular
> 2N-gon.

*Proof.* Put the John ellipse at the unit disc. Then the polar body is a polygon with at most 2N vertices
inside the disc, so its area is at most N sin(π/N), and HT is that area divided by π. ∎

| Sides | 4 | 6 | 8 | 10 | 12 | 16 | 24 |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| least J / HT | 1.571 | 1.209 | 1.111 | **1.069** | 1.047 | 1.026 | 1.012 |

A saving to 0.934 survives only if the average ratio stays below 1.0707. Squares, hexagons and octagons
all lose it. Faces need at least ten sides, that is, at least five active anchor pairs.

![Budget](07_distortion_budget.png)

## Limits

- Lower bounds rest on floating-point certificates with a safety margin and on the short proofs above.
  Nobody has refereed them. They hold for oriented surfaces only.
- Upper bounds are floating-point areas of explicit surfaces, computed with two versions of the formula.
- The descents find local minima. For n ≥ 8 the disc meshes were too coarse to beat the hemisphere, so
  the table uses the hemisphere there.
- The conjecture for n → ∞ is untouched. The best lower bound for A\* in this repository is still 5.917.

## Reproduce

```bash
python3 scripts/verify_and_log.py GromovFillingArea.JohnArea GromovFillingArea/JohnArea.lean me
```

```bash
.venv/bin/python3 -m pytest tests/test_john.py
```

```bash
cd scripts/john
python3 john_core.py; python3 hemisphere.py; python3 budget.py
python3 ../memguard.py --max-gb 3 -- python3 bounds.py 2 3 4 5 6 7 8 9 10 11 12   # 12 minutes
python3 ../memguard.py --max-gb 3 -- python3 handles.py 3                         # also 4, 6, 7
python3 corners.py; python3 bounds_table.py
for f in ball formula lenses bounds surface handles budget; do python3 fig_$f.py; done
```

New calibrations come from `scripts/directions/torus_calibration.py` and are checked by
`scripts/directions/verify_torus.py`. Data: [`results/john`](../../results/john) and
[`results/directions`](../../results/directions).

## References

- F. John, *Extremum problems with inequalities as subsidiary conditions* (1948).
- S. Ivanov, *Volumes and areas of Lipschitz metrics*, St. Petersburg Math. J. 20 (2009). Cited from
  memory for the inscribed Riemannian area; not re-read for this study.
- P. Creutz, *Rigidity of the Pu inequality and quadratic isoperimetric constants of normed spaces*,
  [arXiv:2004.01076](https://arxiv.org/abs/2004.01076).
- A. Lytchak, S. Wenger, *Energy and area minimizers in metric spaces*,
  [arXiv:1507.02670](https://arxiv.org/abs/1507.02670).
