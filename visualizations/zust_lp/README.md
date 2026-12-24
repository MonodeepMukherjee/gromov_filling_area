# Do Züst's linear programs approach 2π?

**Answer: no.** The bounds for n = 4, 6, 8 are 5.4283, 5.5366 and 5.5851. They keep rising, up to 5.6520
at n = 16, but they head for about **5.8**, not for 2π ≈ 6.283. There is also a proof that they stay below
a constant smaller than 2π for every n and every mesh.

![Trend](01_trend.png)

| Claim | Status |
| :-- | :-- |
| 63 programs solved, n = 3 to 24, meshes 1 to 1/20 | each bound checked in exact arithmetic |
| Best value of this program: **5.65201** (n = 16, mesh ½), up from 5.5825 in this repository | same |
| All values are at most some M < 2π | proof below, not refereed, not in Lean; the gap 2π − M is not quantified |
| The limit is about 5.76 to 5.80, or 92% of 2π | extrapolation, not a proof |

This does not change the status of the conjecture. It closes one route: programs of this kind cannot prove
it. It says nothing against other calibrations, and the
[calibration with the true pointwise constant](../directions/README.md) already gives 5.917.

## The program

Take n anchors on a half circle, spaced by π/n, and rescale distances so that neighbours are 1 apart. The
distance functions of any filling, centred, give a point x of
Eₙ = {|xᵢ − xᵢ₊₁| ≤ 1, xₙ = −x₀}. The program is

> Aₙ = max Σ₀<ₖ<ₙ (n − k) ∫ fₖ over the rectangles Rₖ = {|s − t| ≤ k, |s + t| ≤ n − k},
> with fₖ ≥ 0 and Σ_{i<j} f_{j−i}(xᵢ, xⱼ) ≤ 1 on Eₙ,

and Area ≥ (π/n)² Aₙ. Here fₖ is constant on squares of side 1/m, which makes it a finite linear program
with one constraint per box of cells, ((2m + 1)ⁿ − 1)/2 in total.

**Source.** The program comes from R. Züst, [arXiv:2610.29593](https://arxiv.org/abs/2610.29593). The paper
could not be opened from the machine used here, so the statement was taken from the existing
[`zust_linf_lp.py`](../../scripts/zust_linf_lp.py). It reproduces the published 11π²/20 for n = 4.

## Results for n = 4, 6, 8

| Mesh | n = 4 | n = 6 | n = 8 |
| :-: | :-: | :-: | :-: |
| 1 | 4.93480 | 5.20895 | 5.34603 |
| 1/2 | 5.34603 | 5.48311 | 5.52595 |
| 1/3 | 5.39172 | 5.51357 | 5.57449 |
| 1/4 | 5.39743 | 5.53451 | 5.58084 |
| 1/5 | **5.42828** | 5.52941 | 5.57937 |
| 1/6 | 5.41457 | 5.53420 | 5.58361 |
| 1/7 | 5.42156 | 5.53290 | 5.58513 |
| 1/8 | 5.42314 | 5.53576 | **5.58514** |
| finest | 5.42828 (1/20) | **5.53664** (1/12) | 5.58514 (1/8) |
| share of 2π | 86.39% | 88.12% | 88.89% |

Decimals are rounded down. A finer mesh need not be better unless it contains the coarser one. For n = 4 the
meshes 1/5, 1/10, 1/15 and 1/20 all give exactly A₄ = 44/5, which is Züst's value 11π²/20. The values 44/5,
20, 323/16 (n = 6, mesh ¼) and 215/6 (n = 8, mesh ½) also agree with this repository's
[certificate log](../../benchmarks/certified_log.md).

![Meshes](02_mesh.png)

The black lines are upper bounds. A map with rows aᵢ has Ambrosio–Kirchheim mass density maxᵢ<ⱼ |aᵢ ∧ aⱼ|, and
no surface with the same rim can have less mass than the value of the program. For n = 4 an explicit disc
comes within 0.07% of it. For n = 6 and 8 the cheapest discs found cost 2.9% and 4.5% more. Better discs may
exist, so these gaps are upper estimates.

![Discs](06_discs.png)

## Larger n

| n | Best bound | Mesh | Share of 2π | Mesh 1 only | Hemisphere mass |
| :-: | :-: | :-: | :-: | :-: | :-: |
| 4 | 5.42828 | 1/5 | 86.39% | 4.93480 | 5.6858 |
| 6 | 5.53664 | 1/12 | 88.12% | 5.20895 | 5.9049 |
| 8 | 5.58514 | 1/8 | 88.89% | 5.34603 | 6.0063 |
| 10 | 5.62688 | 1/4 | 89.55% | 5.42828 | 6.0639 |
| 12 | 5.64089 | 1/3 | 89.78% | 5.48311 | 6.1017 |
| 14 | 5.63378 | 1/2 | 89.66% | 5.52087 | 6.1281 |
| 16 | **5.65201** | 1/2 | 89.95% | 5.55183 | 6.1479 |
| 18 | 5.57902 | 1 | 88.79% | 5.57902 | 6.1632 |
| 20 | 5.60066 | 1 | 89.14% | 5.60066 | 6.1753 |
| 22 | 5.61761 | 1 | 89.41% | 5.61761 | 6.1852 |
| 24 | 5.63306 | 1 | 89.65% | 5.63306 | 6.1934 |

The "best bound" column drops after n = 16 only because finer meshes were too large there. Odd n lag behind:
4.93480, 5.29668, 5.49313 and 5.54688 for n = 3, 5, 7, 9.

**Reading the limit.** Compare n with 2n on the same mesh. If the values tended to 2π like 1/n, the distance to 2π
would halve. It does not:

| Mesh | Distance to 2π at n | at 2n | Limit if the error is like 1/n |
| :-: | :-: | :-: | :-: |
| 1 | 0.800 (n = 12) | 0.650 (n = 24) | 5.783 |
| 1/2 | 0.757 (n = 8) | 0.631 (n = 16) | 5.778 |
| 1/3 | 0.770 (n = 6) | 0.642 (n = 12) | 5.768 |

Straight-line fits in 1/n through the last three or four values give 5.758 to 5.795 over all four meshes. The
meshes have to agree in the limit, because the actual grid step π/(nm) tends to 0 for each m, and they do.

**A formula that fails.** On mesh 1 the values for n = 4, 6, 8, 10, 12 equal 7n²/12 − n/3 to all computed digits, which would mean
a limit of 7π²/12 ≈ 5.757. From n = 14 on this breaks: 109.6388 instead of 109.6667 there, and 226.9865
instead of 226.6667 at n = 20.

## Why 2π is out of reach

![Weights](03_weights.png)

On the hemisphere, the weight at a pair of distances counts with the sine of the angle at which the point sees
the two anchors. To reach 2π, all weight has to sit at right angles, on the green curves. The optimal
weights do gather there, but they cannot be large enough.

![Hemisphere](04_hemisphere.png)

**Theorem.** There is a constant M < 2π with (π/n)² Aₙ ≤ M for every n and every mesh.

**Proof.** Call u: ℝ → ℝ *admissible* if it is 1-Lipschitz and u(a + π) = −u(a).

*1. Duality.* Let μ be a finite measure on admissible functions such that for all a < b < a + π the pair
(u(a), u(b)) has density at least 1 on R = {|s − t| ≤ b − a, |s + t| ≤ π − (b − a)}. Put xᵢ = (n/π) u(iπ/n), a
point of Eₙ. Integrating Σ f_{j−i}(xᵢ, xⱼ) ≤ 1 over μ and using f ≥ 0 gives (π/n)² Σ (n − k) ∫ fₖ ≤ mass(μ).
So every such μ bounds all programs at once. (For the measures below, almost every x lies inside a cell box that
meets the interior of Eₙ, so it does not matter how the constraint is read on cell boundaries.)

*2. The hemisphere.* Let μ_H be the area measure on points x of the hemisphere, with u_x = d(x, ·) − π/2. Its
mass is 2π. Two distances determine x, and the Jacobian is sin φ, where φ is the angle at x between the
directions to a and b. The density is 1/sin φ ≥ 1, with equality only at φ = 90°. So it suffices to find a
measure ν with mass below 2π and density at least 1 where |φ − 90°| < w for some w > 0. Then
(1 − ε)μ_H + εν with ε = w²/4 has density at least 1 everywhere, since (1 − w²/4)(1 + w²/2) ≥ 1, and its mass is
below 2π.

*3. Wiggling.* Let θ be the direction at x towards a, measured from the nearest rim point, and λ the latitude
of x. Put

> u(a) = u_x(a) + (δ χ(λ)/K) cos θ sin(Kθ + ω), K ≡ 2 mod 4, ω uniform,

where the cutoff χ is 1 for λ₀ ≤ λ ≤ π/2 − λ₁ and vanishes near the rim and the pole. K is even, so u is
antiperiodic. On the support of χ the slope of u_x stays below 1, so u is 1-Lipschitz for small δ and large K.

Let φ = 90°, and s, t the distances from x to a, b. As x moves, θ changes at rate cot s = cot λ cos θ, plus a
rotation of the reference direction that is the same for a and b. That common part only shifts ω, which is
uniform, so it drops out as K → ∞. The two wiggles have opposite phase, because Kπ/2 is an odd
multiple of π. The Jacobian becomes 1 − δ²χ²(cot λ sin θ cos θ)² cos²(Kθ + ω), up to O(δ³), and
averaging over ω gives the density

> 1 + (δ²χ²/2)(cot λ sin θ cos θ)² + O(δ³) + o(1) as K → ∞, uniformly.

*4. Where the gain is uniform.* At φ = 90° we have cos s cos t = cos(b − a), so
|cot λ sin θ cos θ| = tan λ · |cot s cot t| ≥ tan λ₀ sin κ whenever λ ≥ λ₀ and |b − a − π/2| ≥ κ. This also keeps
x away from the pole, where φ = b − a, so λ₁ can be chosen small enough for χ to be 1 there.

*5. The rest.* The remaining pairs near φ = 90° are covered by a measure ν₂ of mass below 2π:
- λ < λ₀: use μ_H restricted to these points. Its mass is 2π sin λ₀.
- λ ≥ λ₀ and |b − a − π/2| < κ, with |φ − 90°| < w ≤ κ: here |cos s cos t| ≤ 2κ, so the values v = u_x(a),
  v′ = u_x(b) lie in T = {|v v′| ≤ 5κ, |v|, |v′| ≤ π/2 − λ₀}, a set of area O(κ log(1/κ)). Take an arc I of
  length λ₀/2 and functions equal to v on I, v′ on I + π/2, −v on I + π, −v′ on I + 3π/2 and linear in between.
  They are 1-Lipschitz because |v| + |v′| ≤ π/2 − λ₀/2 once 5κ ≤ λ₀²/4. With (v, v′) uniform on T and I rotated
  uniformly, a total mass of O(κ log(1/κ)/λ₀) gives density at least 1. This tends to 0 with κ.

*6. Combination.* Fix λ₀ and κ so that mass(ν₂) < 2π. Let ν₁ be the wiggled measure, of mass 2π, and let
δ′ = (δ²/8) tan²λ₀ sin²κ. Put ν = (1 − δ′)ν₁ + (δ′ + Cδ³)ν₂. At φ = 90° its density is at least
(1 − δ′)(1 + 4δ′ − Cδ³) where the gain is uniform and (1 − δ′)(1 − Cδ³) + δ′ + Cδ³ elsewhere on the support of χ,
once K is large. Both exceed 1 for small δ, so by continuity the density stays above 1 for |φ − 90°| < w, with some
w > 0 that depends on K. Off the support of χ nothing is wiggled and the density is at least 1. The mass is 2π − 2πδ′ + (δ′ + Cδ³) mass(ν₂), which is below 2π for small δ. ∎

![Lemma](05_lemma.png)

**Test of step 3.** [`gap_lemma.py`](../../scripts/zust_lp/gap_lemma.py) solves for the point x on the exact
sphere, for 45 choices of latitude, direction and δ with K = 4002. The density at right angles is above 1 in
all of them, by up to 6.3%, and matches the formula. At latitude 0.5 and θ = 45° the excess is 0.39%, 1.59% and
5.43%, against 0.39%, 1.55% and 5.02% from the formula, whose error is of higher order in δ.

**What the theorem does not say.** It uses f ≥ 0 and the constraint Σf ≤ 1, which treats all sines as 1 at once.
It does not cover calibrations that use the true angles, or weights that depend on more than two coordinates.
The constant M that the proof gives is only slightly below 2π. The figure 5.8 comes from the numbers.

## How the numbers were checked

- **Solver** ([`program.py`](../../scripts/zust_lp/program.py)): cutting planes in HiGHS. A branch and bound
  search finds the worst box, so no list of boxes is stored; for n = 24 there are 1.4 · 10¹¹. Lower and upper
  values agree to 10⁻⁶ in all 63 cases.
- **Exact check** ([`verify.py`](../../scripts/zust_lp/verify.py)): weights are rounded to multiples of 2⁻⁴⁰, and
  the largest box sum is found in integer arithmetic. In 52 cases every box is enumerated from the definition, without
  symmetry and without the solver's code. The 11 largest use the solver's search on integers. So these
  bounds hold exactly for the program as stated; that no larger value exists rests on the floating-point solver.
- **Hemisphere:** the average density in the figure above equals the bound divided by 2π to within 0.003, as
  Stokes demands.
- **Tests:** brute force against the search, cell areas against the older script, known values, certificates,
  weak duality against the discs, and the lemma.

## Reproduce

```bash
bash scripts/zust_lp/campaign.sh small      # also: fine, large
```

```bash
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/zust_lp/verify.py
```

```bash
.venv/bin/python3 scripts/zust_lp/trend.py && .venv/bin/python3 scripts/zust_lp/figures.py
```

```bash
.venv/bin/python3 -m pytest tests/test_zust_lp.py
```

`discs.py 4 6 8` and `gap_lemma.py` recompute the discs and the test of the lemma. Data:
[`results/zust_lp`](../../results/zust_lp). Needed: `numpy`, `scipy`, `numba`, `highspy`, `matplotlib`.

## References

- R. Züst, *Examples of absolutely minimal polyhedral chains in maximum norm spaces*,
  [arXiv:2610.29593](https://arxiv.org/abs/2610.29593).
- M. Gromov, *Filling Riemannian manifolds*, J. Differential Geom. 18 (1983).
