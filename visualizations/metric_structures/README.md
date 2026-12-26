# Metric structures: fillings close to the hemisphere, and spaces that are not Riemannian

**Outcome.** The conjecture stays open for genus ≥ 2. New here: a filling whose rim distances are within ε of the
hemisphere's has area at least 2π − 31 ε^(4/5), for **every genus**. For ε ≤ 10⁻⁵ the area is at
least 2π − 10.1 ε^(4/5) − 72 ε. Both are proved in Lean. Section 1 is an older argument with rate ε^(2/3). So handles cannot save a
fixed amount of area while the surface stays close to the hemisphere. The tools come from Gromov's *Metric Structures for
Riemannian and Non-Riemannian Spaces*: closeness of metric spaces, dilatation, and areas for metrics that are not
Riemannian.

## 1. Area near the hemisphere

![Bound](01_stability.png)

**Statement.** Let H be the round hemisphere and M a compact surface, of any genus and orientable or not, that fills the circle
of length 2π without shortcuts. Suppose every point p of M has a partner a in H such that

> |d_M(x, p) − d_H(x, a)| ≤ ε for all rim points x.

Then Area(M) ≥ B(ε):

| ε | 0.00001 | 0.0001 | 0.0004 | 0.001 | 0.0015 | 0.002 | 0.004 | 0.01 |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| B(ε) | 6.266 | 6.228 | 6.147 | 6.031 | 5.954 | 5.884 | 5.651 | 5.169 |
| share of 2π | 99.7% | 99.1% | 97.8% | 95.9% | 94.7% | 93.6% | 89.9% | 82.2% |

- **Which area.** Riemannian area, and Gromov's mass\* for reversible Finsler metrics. For other metric spaces the same number
  bounds μH², where the hemisphere has 8, not 2π.
- **Gromov–Hausdorff form.** If M and H lie in one metric space, with Hausdorff distance at most δ and matching rim points at most
  δ apart, the hypothesis holds with ε = 2δ.
- **What it excludes.** A filling with area below 6.031 has a point whose rim distances differ by more than 0.001 from those
  of every point of H.
- **Range.** It improves on this repository's [bound 6.0289](../polyhedral/README.md) for all oriented surfaces only up to
  ε = 0.001. That is a small neighbourhood.

### Proof of the table

This argument gives the numbers B(ε). The Lean proof of the rate is shorter (section 2).

![One tile](03_one_tile.png)

1. *The rim sees everything.* For a, b in H, the great circle through a and b meets the rim, so
   sup over x of |d(x, a) − d(x, b)| is d(a, b). Hence partners of nearby points of M are at most about 2ε apart.
2. *A continuous map.* Average partners with a partition of unity (centre of mass in H). This gives a continuous h: M → H, with
   h(p) at most 2ε from the partners used. For a rim point x, Taylor's formula gives |d_M(x, p) − d_H(x, h(p))| ≤ s, where
   s = min(3ε, ε + 2Cε²) and C is the largest |cot d_H(x, ·)| within 2ε. Rim points move by at most ε. (Each
   statement holds up to an error as small as we like.)
3. *One tile.* Let V be a tile of H, and u, v the distances to two rim points a quarter turn apart. On H the pair g = (u, v) is
   one-to-one. Let q be a point whose error rectangle (half-sides s_u, s_v) lies in the interior of g(V). Then the pair f of the same
   distances in M takes the value q at some p with h(p) in V. Otherwise, deform g∘h towards f where g∘h is near q; the
   result misses q. Followed by g⁻¹ it maps M to H minus a point, and on the rim it can be deformed to the identity
   without meeting that point. By homotopy extension M would retract onto its rim, which is impossible in every genus.
4. *Add up.* u and v are 1-Lipschitz, so f does not increase area. Different tiles use disjoint parts of M. Hence Area(M) is
   at least the sum of the areas of the eroded images. ∎

**Rate.** Take tiles of size r. At their centres u and v have orthogonal gradients, so distortion costs a share r² and the error costs a share
ε/r. The best r is ε^(1/3), which gives ε^(2/3). The computed loss is about 25 ε^(2/3) between ε = 0.0001 and 0.001.

![Tilings](02_tilings.png)

## 2. What is proved in Lean

Standard axioms only.

**The stability theorem**, [`StabilitySlab`](../../GromovFillingArea/StabilitySlab.lean) and [`HemisphereStability`](../../GromovFillingArea/HemisphereStability.lean). Under the hypothesis of section 1, for
every ε ≥ 0:

| Theorem | Fillings | Bound |
| :-- | :-- | :-- |
| `riemannian_stability_four_fifths` | compact C¹ surfaces with a continuous Riemannian metric, any genus | **Area(M) ≥ 2π − 31 ε^(4/5)** |
| `metric_stability_four_fifths` | every compact metric filling | **μH²(M) ≥ 2π − 31 ε^(4/5)** (the hemisphere has μH² = 8) |
| `riemannian_stability_level` | compact C¹ surfaces with a continuous Riemannian metric, any genus | **Area(M) ≥ 2π − 10.1 ε^(4/5) − 72 ε** for ε ≤ 10⁻⁵ |
| `metric_stability_level` | every compact metric filling | **μH²(M) ≥ 2π − 10.1 ε^(4/5) − 72 ε** for ε ≤ 10⁻⁵ |
| `metric_stability_level_all` | every compact metric filling | μH²(M) ≥ 2π − 10.1 ε^(4/5) − 209 ε for every ε |
| `riemannian_stability_small` | compact C¹ surfaces with a continuous Riemannian metric, any genus | **Area(M) ≥ 2π − 11.2 ε^(4/5) − 24 ε^(9/10)** for ε ≤ 10⁻⁵ |
| `metric_stability_small` | every compact metric filling | **μH²(M) ≥ 2π − 11.2 ε^(4/5) − 24 ε^(9/10)** for ε ≤ 10⁻⁵ |
| `metric_stability_nineteen` | every compact metric filling | μH²(M) ≥ 2π − 19 ε^(4/5) for ε ≤ 10⁻⁵ |
| `metric_stability_two_terms` | every compact metric filling | μH²(M) ≥ 2π − 11.2 ε^(4/5) − 63 ε^(9/10) for every ε |
| `riemannian_stability` | compact C¹ surfaces with a continuous Riemannian metric, any genus | Area(M) ≥ 2π − 45 ε^(2/3) |
| `metric_stability` | every compact metric filling | μH²(M) ≥ 2π − 45 ε^(2/3) (the hemisphere has μH² = 8) |
| `riemannian_of_exact_profiles` | as in the first row, ε = 0 | Area(M) ≥ 2π |

- **The size of the bound.** The bound with ε^(4/5) is positive for ε < 0.135 and beats 6.0289 for ε ≤ 0.0024. It is better than the one with ε^(2/3)
  for every ε where either is positive, and gives 99.6% of 2π at ε = 0.0001. The table of section 1 has 99.1% there, so Lean now proves more than the table.
- **Small ε.** Written as 2π − C ε^(4/5), the two-term bound of [`StabilitySmall`](../../GromovFillingArea/StabilitySmall.lean) has C = 18.8 at ε = 10⁻⁵, 13.6 at 10⁻¹⁰ and
  tends to 11.2. With equally spaced cuts this method cannot go below about 11.18 in the limit.
- **Other tiles.** The bound of [`StabilityOptimal`](../../GromovFillingArea/StabilityOptimal.lean) has C = 17.3 at ε = 10⁻⁵, 10.8 at 10⁻¹⁰ and tends to 10.1, so it is
  better than the one above for every ε ≤ 10⁻⁵. By calculation (not in Lean) these tiles cannot go below about 10.02. Sectors whose width also
  adapts to the height would give about 9.3.
- **The older bound** 2π − 45 ε^(2/3) comes from tiles whose borders all lose area. Its losses are about 44.4 ε^(2/3) at the worst ε, and about 25 ε^(2/3) as ε → 0.
- **Topology** enters only as "M does not retract onto its rim", a field of `IsometricFilling`. This holds for every compact
  surface whose boundary is the rim, orientable or not.

*The Lean proof of 2π − 45 ε^(2/3).* It needs no averaging and no homotopy.

1. [`StabilityTile`](../../GromovFillingArea/StabilityTile.lean): take rim points φ and φ + π/2, and let u, v be the distances to them (cut off at π).
   On the rim, (cos u, cos v) is *exactly* the unit circle. So it covers the disk, or M would retract onto its rim.
2. Each tile uses its own φ, the longitude of its centre. The covering point of q is then placed *exactly* at q by the chart of its own tile. Points of M
   go to the first tile that contains them: higher bands first, then by sector number. So each border loses a strip on one side only, of width between 2ε and 3ε
   between sectors and between 2.2ε and 4.5ε below a higher band, and the pieces are disjoint by construction.
3. [`StabilityChart`](../../GromovFillingArea/StabilityChart.lean): on the hemisphere, (u, v) keeps at least the share 1 − t²/(2z²) of the area at height z and
   longitude t from φ. Averaged over a tile this costs a third of its value at the edge.
4. [`RiemannianPairArea`](../../GromovFillingArea/RiemannianPairArea.lean): a pair of 1-Lipschitz functions does not increase Riemannian area.
5. Height bands (2^-(k+1), 2^-k] are cut into ⌈27/(10δ) 2^(2k/3)⌉ sectors, δ = ε^(1/3), as long as sectors are no wider than the band is high.
   The loss is then at most 45 δ²: nine cases for one to nine bands, and one estimate for ten or more.

*The Lean proof of 2π − 31 ε^(4/5).* The covering step is the same. The tiles are different.

1. Cut the hemisphere into 8J sectors. In the sector around φ, let u be the distance to φ + π/2. Its level sets are half circles, almost great circles.
2. Cut each sector into thin slabs c ≤ u < c + σ. All slabs use the same function u, so slabs do not overlap in M and lose nothing at their borders.
   Hence σ → 0 costs nothing.
3. Cut each level arc into J pieces ([`StabilityArc`](../../GromovFillingArea/StabilityArc.lean)). For each piece, v is the distance to the rim point on the great circle through its two ends.
   So v sees the length of the chord. An arc of length ℓ at level w is longer than its chord by about w²ℓ³/24, in total about J⁻⁴.
4. A point of M belongs to a cell if all its partners do ([`StabilityCell`](../../GromovFillingArea/StabilityCell.lean)). Borders of sectors and pieces lose strips of width O(ε), in total O(Jε).
5. J = ⌈0.3 ε^(−1/5)⌉ balances the two losses.

*From 31 to 11.2 for small ε* ([`StabilitySums`](../../GromovFillingArea/StabilitySums.lean), [`StabilityFine`](../../GromovFillingArea/StabilityFine.lean), [`StabilitySmall`](../../GromovFillingArea/StabilitySmall.lean)). Same tiles, counted more carefully.

1. The strip on each side of a cut has width ε(1 + O(w + ε)) at level w, instead of 2.5ε. The error grows near the rim point, like 1/sin of the angle of the cut.
2. The level arcs of a sector get shorter towards its sides. A cut at angle c, or a chord that starts there, only costs something on levels |w| ≲ η cos c.
3. The number N of sectors no longer depends on J. The choice N ≈ 1.4237 ε^(−1/5), J ≈ 0.5591 ε^(−1/5) is optimal. The sides then cost 4.473 ε^(4/5),
   the cuts 4.473 ε^(4/5) and the chords 2.236 ε^(4/5), up to terms of order ε^(9/10).

*From 11.2 to 10.1: cuts that depend on the level* ([`StabilityTilt`](../../GromovFillingArea/StabilityTilt.lean), [`StabilityLevel`](../../GromovFillingArea/StabilityLevel.lean), [`StabilityOptimal`](../../GromovFillingArea/StabilityOptimal.lean)).

1. All slabs of a sector share the function u, so slabs never overlap. Hence each slab can have its own cuts at no extra cost.
2. At level w a cut costs 2ε and a piece of length ℓ costs w²ℓ³/24. The best length is (24ε/w²)^(1/3): the middle of a sector needs few cuts, its sides need many.
   The loss per length is then 1.04 ε^(2/3) w^(2/3), and the integral over the levels is ∫ t^(2/3) arccos t dt ≈ 0.505. Lean uses a cubic above t^(2/3), which gives 0.51.
3. The rim point of a piece lies on the great circle through its two ends. So the errors of level and distance almost decouple, and the strip at every cut has
   width ε(1 + O(ε^(1/5))), also near the rim. This improves the second term from ε^(9/10) to ε.

**Other bounds**, [`MetricStructures`](../../GromovFillingArea/MetricStructures.lean). M is any compact metric space whose rim is
not a retract.

| Theorem | Statement |
| :-- | :-- |
| `rim_defect_bound` | If rim distances fall short of the circle's by at most ε, then (π − 2ε)²/2 ≤ μH²(M). For ε = 0 this is the universal π²/2. |
| `eight_le_sq_mul_muH_of_sphere_map` | A K-Lipschitz map to a round sphere of any dimension, with the rim going once round a great circle, gives 8 ≤ K² μH²(M). |
| `mem_range_of_segments` | The covering step (3 in section 1) for the diamond: a map to the plane covers q if correcting its rim values along segments never meets q. |
| `sum_volume_le_muH` | The adding-up step (4 in section 1), in the sup norm. |

The dilatation bound covers Gromov's Lipschitz distance: a filling at Lipschitz distance log K from the hemisphere, rims matched, has
area at least 2π/K². It beats π²/2 as long as K < 4/π.

## 3. A family that leaves Riemannian geometry

![Berger spheres](04_towards_subriemannian.png)

Stretch the Hopf fibres of S³ by λ ≥ 1. For λ → ∞ the metrics tend to a Carnot–Carathéodory (sub-Riemannian) metric.

- A great circle orthogonal to the fibres keeps its length and all its distances, so it is a legal rim for every λ.
- The identity map to the round S³ is 1-Lipschitz. By [`SphericalFilling`](../../GromovFillingArea/SphericalFilling.lean) every filling
  of this rim, of any genus, has area at least 2π.
- The hemisphere it spans has area π ∫₋₁¹ √(1 + (λ² − 1)(1 − y²)) dy: 2π at λ = 1, and (π²/2) λ to leading order. Whether another surface does
  better for large λ was not studied.
- In the limit, surfaces have Hausdorff dimension at least 3 (Gromov), so μH² is infinite. Going to the
  sub-Riemannian limit gives no cheap filling.

These hemispheres leave the range of section 1 quickly: the profile error is about (π/2)(λ − 1), already 0.03 at λ = 1.02.

## Limits

- **Not refereed**, and novelty was not checked. Lower semicontinuity of area under Gromov–Hausdorff limits is known in several settings (Ivanov);
  the explicit constants and the hypothesis on rim distances alone are what this study adds.
- **Numbers.** B(ε) is floating point, rounded down to three decimals. The table takes the smaller of two polygon computations, one with an
  exact erosion. A Monte Carlo test with the inverse chart agrees. This is not interval arithmetic.
- **Not optimal.** Other tiles and rim points would give a larger B(ε).
- **Profile errors in section 3** come from a graph with distances up to 0.002 too long, at 251 sample points.

## Reproduce

```bash
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/metric_structures/stability.py
```

```bash
.venv/bin/python3 scripts/metric_structures/check.py && .venv/bin/python3 scripts/metric_structures/berger.py
```

```bash
.venv/bin/python3 scripts/metric_structures/figures.py
```

These take about one minute in total.

## References

- M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Birkhäuser (1999).
- M. Gromov, *Filling Riemannian manifolds*, J. Differential Geom. 18 (1983).
- M. Gromov, *Carnot–Carathéodory spaces seen from within*, in *Sub-Riemannian Geometry*, Birkhäuser (1996).
- S. V. Ivanov, *Gromov–Hausdorff convergence and volumes of manifolds*, St. Petersburg Math. J. 9 (1998).
