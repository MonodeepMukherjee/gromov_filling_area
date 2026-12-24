# Which definitions of Finsler area break the filling conjecture?

**Outcome.** Gromov's conjecture stays open. The starting point was a note claiming that it is
proved for Holmes–Thompson (HT) area in every genus and that cross-polytope norms break it for
Busemann–Hausdorff (BH) area. Neither claim holds. What does hold:

- **One-way metrics break it completely for BH area.** Disks without shortcuts can have BH area as
  close to 0 as we like (Lean).
- **Two-way (reversible) disks never break it for BH area.** Cross-polytopes make BH area larger.
- **Cross-polytopes do break it for a third definition, Gromov's mass**, down to 78.5% of 2π. An
  explicit disk with 10 cells is already below 2π (Lean).
- **Neither example leads to a Riemannian counterexample**, even with many handles.

![A walk with and without wind](05_same_rim_times.webp)

*A one-way metric delays climbing and refunds it on the way down, so rim distances stay the same.
The right dome has 8.3% of the BH area of the left one.*

## Corrections to the starting note

| The note says | What is true |
| :--- | :--- |
| For HT area the conjecture is proved for reversible Finsler fillings of any genus (Ivanov) | Ivanov proved it for **disks**. A proof for every genus would settle Gromov's conjecture, because Riemannian metrics are a special case. Known in every genus: 75% in Lean, 77.6% by certificate ([earlier work](../finsler/README.md)) |
| Cross-polytope norms give disks with BH area below 2π | **No.** For reversible norms BH ≥ HT, and HT ≥ 2π for disks. For the cross-polytope BH is 23.4% larger than HT |
| Asymmetric unit balls give such disks | **Yes**, and there is no positive lower bound at all (B) |
| Such disks may show how Riemannian surfaces of high genus could beat 2π | Not by approximating them (D, E) |

## Statements and their status

M is a compact surface whose rim is a circle of length 2π without shortcuts.

| | Statement | Status |
| :-: | :--- | :--- |
| A | For reversible norms BH ≥ HT and mass ≥ (π/4)·HT. So reversible disks have BH ≥ 2π and mass ≥ π²/2 | densities in Lean, including Blaschke–Santaló for every planar set: [`PlanarSantalo`](../../GromovFillingArea/PlanarSantalo.lean), [`FinslerAreaComparison`](../../GromovFillingArea/FinslerAreaComparison.lean). The step to disks cites Ivanov |
| B | One-way disks have BH area as small as we like, while HT stays 2π | Lean, [`RandersBusemannCollapse`](../../GromovFillingArea/RandersBusemannCollapse.lean) |
| C | There are reversible disks of mass (π²/2)(1 + 1/n) for every n. This is below 2π from n = 4 on, and by A the limit π²/2 is optimal for disks | Lean, [`RhombusDisk`](../../GromovFillingArea/RhombusDisk.lean); rim distances also checked in integers for 36 tilings |
| D | A Riemannian surface of any genus that replaces a flat normed cell without shortcuts has at least the area of the ellipse metric defined below. For ℓ¹ cells: at least 2 per unit cell | Lean for piecewise flat surfaces, [`RiemannianCellPrice`](../../GromovFillingArea/RiemannianCellPrice.lean) |
| E | If Riemannian fillings of any genus converge to a reversible Finsler surface, handles that vanish in the limit saved nothing | proof below, **not formalised or refereed** |
| F | In every genus, reversible fillings have BH ≥ 3π/2 (75%) and mass ≥ 3π²/8 (58.9%) | piecewise linear case in Lean, `busemannArea_ge`, `massArea_ge`. The certificate of the earlier work gives 77.6% and 61.0% |

## A. Comparing the definitions

Let B be the unit ball of a norm on the plane and B° its dual. All densities below are 1 for the
Euclidean norm.

| Area | Density | Cross-polytope, ÷ HT | Range over reversible norms, ÷ HT |
| :--- | :--- | :-: | :-: |
| Gromov's mass | 1 / max \|v∧w\|, v, w ∈ B | 0.785 | [π/4, π/3] |
| Holmes–Thompson | \|B°\| / π | 1 | 1 |
| Busemann–Hausdorff | π / \|B\| | 1.234 | [1, π²/8] |
| mass\* | max \|ξ∧η\|, ξ, η ∈ B° | 1.571 | [1, π/2] |
| Riemannian copy | \|smallest ellipse around B°\| / π | 1.571 | [1, π/2] |

![Ranges](01_which_areas_go_below.png)

BH ≥ HT is the Blaschke–Santaló inequality \|B\|·\|B°\| ≤ π². The mass bound holds because v, w ∈ B
force B° into a parallelogram of area 4/\|v∧w\|. The other ends are classical: Mahler for BH, Petty
for the mass. For one-way norms BH/HT takes the values in (0, 4π²/27]. The maximum belongs to a
triangle about its centroid (Mahler). 6,000 random norms per row respect all these ranges.

## B. The one-way wind

Let g be the round hemisphere, h a function that vanishes on the rim, \|dh\| < 1, and
F(v) = \|v\|_g + dh(v). A path from p to q has F-length equal to its g-length plus h(q) − h(p). So
shortest paths and rim distances do not change. The unit ball becomes an ellipse with a focus at 0
and area π/(1 − \|dh\|²)^(3/2), while the dual ball is only translated. Hence HT = 2π and
BH = ∫(1 − \|dh\|²)^(3/2) dA.

| Wind s | h = s · latitude: (1 − s²)^(3/2) | h = s · height (smooth) |
| :-: | :-: | :-: |
| 0.5 | 64.95% | 76.30% |
| 0.75 | 28.94% | 50.72% |
| 0.9 | 8.28% | 34.34% |
| 0.99 | 0.28% | 25.79% |
| s → 1 | 0 | 25% |

The first choice is not smooth at the pole; rounding it off there costs arbitrarily little area.

![Balls](04_one_way_wind.png)

![Rim times](05_same_rim_times.png)

## C. Rhombus disks

Cut a regular 2n-gon into n(n−1)/2 rhombi and give each the ℓ¹ metric of a unit square. Points of
the disk are points of the cube [0,1]ⁿ, and path length is at least ℓ¹ distance in the cube. Two rim
points can then be closer than their arc, but by at most 1. A collar of width ½ on each edge removes
exactly that. The disk has n(n+1)/2 unit cells and rim length 2n.

![Rhombus disks](02_rhombus_disks.png)

![Four areas](03_one_family_four_areas.png)

These metrics are piecewise flat. Smooth ones come arbitrarily close: approximate the norms from
above and add a thin collar.

## D. What a Riemannian copy costs

Take the largest ellipse inside B and choose coordinates in which it is the unit disk. John's theorem
gives unit vectors ξᵢ ∈ B° and weights cᵢ ≥ 0 with Σcᵢ ξᵢ⊗ξᵢ = 1, so Σcᵢ = 2. Let a Riemannian surface
S replace the polygon P without shortcuts.

1. ξᵢ is 1-Lipschitz for the norm, so its values on ∂P extend to a 1-Lipschitz function hᵢ on S.
2. Φ = Σcᵢ hᵢ ξᵢ maps S to the plane and is the identity on ∂P. So Φ covers P.
3. \|Jac Φ\| ≤ ½ Σcᵢ\|dhᵢ\|² ≤ 1. So area(S) ≥ \|P\| in these coordinates.

The genus never enters. The flat ellipse metric attains the bound. Copies of rhombus disks, cell by
cell, therefore cost at least π²(1 + 1/n), more than 157% of 2π.

As an attack on this, an optimiser searched for cheaper surfaces with 1 to 6 handles. The smallest
certified lower bound over 138 surfaces is 2.028; the flat copy costs 2. (The bounds are for the
problem on a grid.)

![Tunnels](06_tunnels_never_pay.png)

## E. Limits of Riemannian surfaces

Write J(S) for the area of the ellipse metric of a reversible Finsler surface S. By A, J ≥ HT.

> **Theorem.** Let oriented Riemannian fillings Mₖ, of any genus, converge in the Gromov–Hausdorff
> sense to a compact surface S with a (piecewise) continuous reversible Finsler metric. Then S
> contains an orientable filling S′ of the circle with lim inf area(Mₖ) ≥ J(S′).

*Proof.*

1. *The part S′.* Almost-isometries fₖ : Mₖ → S can be made continuous, because S is locally
   contractible, and equal on the rim to one isometric embedding c of the circle. The pushed-forward
   fundamental class has boundary c. So its degree is constant off c, jumps by ±1 across c, and is 0
   on pieces that are non-orientable or have other boundary. Hence some piece S′ has ∂S′ = c and
   nonzero degree.
2. *Cells.* Fix δ > 0. Fill S′ up to δ by disjoint small cells P on which the norm is constant up to a
   factor 1 + δ, with John frames as in D. Extend each ξᵢ from P to a (1+δ)-Lipschitz function hᵢ on S,
   and put h′ᵢ(x) = inf_z [hᵢ(fₖ z) + (1+δ) d(x, z)] on Mₖ. It is (1+δ)-Lipschitz and close to hᵢ∘fₖ.
3. *Area.* On fₖ⁻¹(P) the map Σcᵢ h′ᵢ ξᵢ is uniformly close to fₖ. So it has nonzero degree over P
   minus a thin border, and its Jacobian is at most (1+δ)². Hence area(fₖ⁻¹(P)) is at least
   (1+δ)⁻²·\|P minus border\|. Sum over the cells, let k → ∞, then δ → 0. ∎

Consequences:

- The ellipse metric on S′, with a thin collar, is itself a Riemannian filling of area at most
  J(S′) + ε. So a counterexample with such a limit gives one with the genus of S′. If S′ is a disk or
  has one handle, the limit is at least 2π.
- Riemannian surfaces that converge to a rhombus disk have area at least π²(1 + 1/n) in the limit.
- One-way metrics are never limits, since Riemannian distances are symmetric.

## Limits and open routes

- E says nothing about sequences whose limit is not a surface, or keeps two or more handles. A
  Riemannian counterexample would have to come from there.
- D in Lean covers piecewise flat surfaces and assumes that the 1-Lipschitz extensions are affine on
  faces. B in Lean uses explicit coordinates on the hemisphere, not an abstract Finsler manifold.
- I could not check whether Ivanov's disk theorem covers one-way metrics. It is used only for
  reversible ones.
- **Not new:** Züst showed that Gromov's mass admits fillings below 2π. The trick in B is known to
  break systolic inequalities for BH area. D is close to Ivanov's theorem that inscribed Riemannian
  area is semi-elliptic. I did not find the explicit disks in C, their optimal constant or E stated
  elsewhere, but the search was limited: the papers' sites were blocked here, so I read abstracts and
  search excerpts only.

## Reproduce

```bash
.venv/bin/python3 -m pytest tests/test_finsler_areas.py
```

```bash
for s in densities rhombus_disk randers handles; do
  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/finsler_areas/$s.py
done
```

```bash
.venv/bin/python3 scripts/finsler_areas/figures.py
```

Data: [`results/finsler_areas`](../../results/finsler_areas). Main statements in full:
[`verify/Headline.lean`](../../verify/Headline.lean), items 8–11.

## References

- S. Ivanov, *Filling minimality of Finslerian 2-discs*, [arXiv:0910.2257](https://arxiv.org/abs/0910.2257).
- S. Ivanov, *Volumes and areas of Lipschitz metrics*,
  [St. Petersburg Math. J. 20 (2009)](https://www.ams.org/spmj/2009-20-03/S1061-0022-09-01053-X/).
- R. Züst, *The Riemannian hemisphere is almost calibrated in the injective hull of its boundary*,
  [arXiv:2104.04498](https://arxiv.org/abs/2104.04498).
- V. Bangert, C. Croke, S. Ivanov, M. Katz, *Filling area conjecture and ovalless real hyperelliptic
  surfaces*, [arXiv:math/0405583](https://arxiv.org/abs/math/0405583).
- K. Böröczky, E. Makai, M. Meyer, S. Reisner, *Volume product of planar polar convex bodies*,
  [arXiv:1507.01481](https://arxiv.org/abs/1507.01481) (Mahler's planar bounds).
- H. Martini, K. Swanepoel, G. Weiß, *The geometry of Minkowski spaces, a survey, Part I*,
  [arXiv:0708.2900](https://arxiv.org/abs/0708.2900) (Petty's bound).
- Systolic freedom of one-way metrics: [EMS Surv. Math. Sci. 11 (2024)](https://ems.press/content/serial-article-files/48631).
