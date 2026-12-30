# Voronoi cells and ribbon-graph surgery

**Outcome: the plan does not prove the conjecture for genus ≥ 2.** One of its three lemmas is false
and the other two are each at least as strong as the conjecture. Two collar bounds come out of it.

M is a compact oriented Riemannian surface of genus g that fills the circle of length 2π without
shortcuts, and R is the distance to the rim. "Pu/BCIK" is the known bound Area ≥ 2π for genus 0 (Pu)
and genus 1 (Bangert–Croke–Ivanov–Katz).

| Step of the plan | Verdict | Where |
| :-- | :-- | :-- |
| Voronoi cells are disks | false for a fixed N; true once N is large, depending on M | §1 |
| M ≃ 𝒢 ∪ ∂M | false; M ≃ 𝒢 when all cells are disks, so b₁(𝒢) = 2g is right | §1 |
| E = 3N+6g−3, F = 2N+4g−2 | wrong; E = 2N+6g−3, F = N+4g−2 | Lean |
| Lemma 1 (Operation A keeps rim distances) | **false**, whenever the two geodesics leave in different directions | §2, Lean |
| Lemma 2 (collar area ≥ 2π sin r) | contains the conjecture (take r = π/2); **proved for rotationally symmetric collars** | §3 |
| weaker collar bound 2π(r − r²/4) | **proved** up to the depth where a second handle appears | §3, Lean |
| Lemma 3 (short core cycle) | **equivalent to the conjecture** | §4, Lean |
| Pigeonhole step of Operation B | fails: the level sets are too long, not short | §4, Lean |

Lean: [`VoronoiSurgery`](../../GromovFillingArea/VoronoiSurgery.lean), standard axioms only. The
geometry (Voronoi cells, first variation, capping, coarea, Pu/BCIK) enters there as hypotheses or is
argued on paper below. Nothing here is refereed, and no literature search was made for priority.

Related: [Strategy D](../../visualizations/genus_reduction/README.md) treats surgery on single short loops and the
existence of an optimal surface.

## 1. The cells

Star-shaped does not imply disk: two shortest paths from pᵢ to the same point can go round a handle.

![Cells on a genus-2 filling](../../visualizations/voronoi_ribbon/01_cells.png)

| genus | N | cells that are not disks | b₁(𝒢) | triple points | N + 4g − 2 |
| :-: | :-: | :-: | :-: | :-: | :-: |
| 0 | 64 | 0 | 0 | 62 | 62 |
| 1 | 32 | 0 | 2 | 34 | 34 |
| 1 | 64 | 1 | 1 | 64 | 66 |
| 2 | 32 | 1 | 3 | 36 | 38 |
| 2 | 64 | 2 | 2 | 66 | 70 |
| 3 | 64 | 4 | 3 | 66 | 74 |

In every run b₁(𝒢) = 2g − 1 + (components of 𝒢) − Σ b₁(cells), as Euler's formula requires.

*For large N the cells are disks* (smooth M). Otherwise some cell has, for arbitrarily large N, two
shortest paths from its site to one point that form a non-contractible loop. In the limit both are
shortest paths to the rim from the same foot point. The perpendicular geodesic there is unique, so
the two paths become close and the loop contracts, a contradiction. N = 64 was not enough here.

If no two cells touch twice, the dual graph is simple, and genus 2 then needs N ≥ 8
(`eight_le_of_simple`).

## 2. Operation A always creates a shortcut

Let a₁, a₂ be the two geodesics from pᵢ to pⱼ through e₁ and e₂. At pᵢ they cut the straight angle π
of the rim into three sectors. The only orientable re-gluing other than the original joins the two
outer sectors. The middle one is lost, so the rim gets a corner of angle less than π, and corners
can be cut.

**Statement.** Let a₁, a₂ make angles φ₁ < φ₂ with the rim. After gluing points at equal distance from
pᵢ, the rim points at distance s on either side of pᵢ are closer than 2s for small s. So are the
neighbouring sites pᵢ₋₁ and pᵢ₊₁, for every N ≥ 4.

**Proof.** Go from one rim point to a₁ at distance ks from pᵢ, then on from a₂ to the other. Up to O(s²)
the length is s times √(1+k²−2k cos φ₁) + √(1+k²+2k cos φ₂), which is less than 2 for
0 < k < cos φ₁ − cos φ₂ (`shortcut`, `exists_shortcut`). For the sites, follow the rim to
distance s first. ∎

The plan checks only paths between pᵢ and pⱼ, and those do survive. Pairs on either side of pᵢ do
not. A second gap: the slits have lengths 2R(x₁) and 2R(x₂), and these need not be equal.

![Operation A](../../visualizations/voronoi_ribbon/02_operation_a.png)

On the meshes, pairs of disk cells that touch twice around a handle do occur. Gluing brings the
neighbours of the site 13–22% closer whenever the directions clearly differ. In one pair they
differ by one to two degrees; the predicted effect is under 0.02% and the measured ratio, 1.008, is mesh error.

This rules out the zero-area gluing. It does not rule out surgeries that add area, such as capping.

## 3. Collar area

Let A(r) be the area of {R ≤ r} and L(r) the total length of {R = r}, so A' = L (coarea).

**Capping inequality.** If {R ≤ r} has genus at most 1, then A(r) + L(r)²/(2π) ≥ 2π.

*Proof.* Close each component of {R = r}, of length ℓₖ, with a round hemisphere of area ℓₖ²/(2π). A path
through a cap can be replaced by an arc of the curve that is no longer, so no shortcut appears. The
result is a filling of genus at most 1, and Pu/BCIK applies. Finally Σ ℓₖ² ≤ L². (For almost every r
the level set is a finite union of closed curves; the seams need the usual smoothing.) ∎

**Collar bound, every genus.** As long as {R ≤ r} has genus at most 1 and r ≤ 2,

> **A(r) ≥ 2π (r − r²/4).**

*Proof.* While A < 2π, the inequality gives (√(2π − A))' ≤ −√(2π)/2; integrate. ∎ Lean:
`collar_area_ge`, for a level length that is the derivative of A at every depth. In general that
holds at almost every depth and A is absolutely continuous, which is enough on paper.

*Consequence.* In a counterexample of area 2π(1 − δ), a second handle shows up at depth at
most 2(1 − √δ), so always before depth 2.

**Sharp bound, symmetric collars, every genus.** Suppose the metric on {R ≤ r} is ds² + f(s)² dθ² with f
continuous and positive, f(0) = 1, and r ≤ π/2. Whatever lies beyond the collar,

> **A(r) ≥ 2π sin r.**

*Proof.* Let F = min f on [0, r]; F ≤ 1.
1. For F < c < 1 let s_c be the first depth with f = c. Walk down with Clairaut constant c, along the
   circle f = c, and back up symmetrically, sweeping angle π in total; if the descent alone would
   sweep more than π/2, turn round when it reaches π/2. The length is at most
   cπ + 2∫₀^{s_c} √(f²−c²)/f ds. The ends are opposite rim points, so this is at least π, that is
   2∫₀^{s_c} √(f²−c²)/f ds ≥ π(1 − c).
2. Multiply by m(c)/2 with m(c) = (2/π)(U/c + c/U), U = √(c²−F²), and integrate over c from F to 1. Since
   ∫_F^x m(c)√(x²−c²) dc = x(x − F), the left side is at most ∫₀^r (f − F) ds. The right side is
   √(1−F²) − F arccos F.
3. With F = cos a this gives A(r)/2π ≥ sin a + (r − a) cos a ≥ sin r, because sin lies below its
   tangents (`sin_le_tangent`). (F = 0 does not occur, as f is positive.) ∎

The two integrals in step 2 are checked numerically to 4·10⁻⁹. Steps 1 and 2 are not in Lean. So a
counterexample has no rotationally symmetric collar of depth π/2.

![Collar bounds](../../visualizations/voronoi_ribbon/03_collar.png)

![Symmetric collars](../../visualizations/voronoi_ribbon/05_symmetric_collars.png)

**Why the sharp bound is not a stepping stone in general.** At r = π/2 it says Area(M) ≥ A(π/2) ≥ 2π,
which is the conjecture. It is even stronger, since it speaks only about the collar. Whether it
holds for all collars is open here. All four mesh surfaces satisfy it up to mesh error (0.03%).

## 4. Operation B

**The core-cycle lemma is the conjecture.** It says that every filling with g ≥ 2 and area below 2π has a
non-separating curve shorter than √(π(2π − Area)). If the conjecture holds, there are no such
fillings and the lemma is vacuous. If the lemma holds, cut-and-cap and Pu/BCIK give the
conjecture. Lean: `core_cycle_iff`. So it may be true, but it cannot be easier.

**The pigeonhole step runs the wrong way.** It looks for a depth r* in front of all handles where the
total level length is below √(π(2π − Area)). The capping inequality gives, at every such depth,

> **L(r) ≥ √(2π (2π − Area)) > √(π (2π − Area))**

(`threshold_lt_perimeter`). In a counterexample r* never exists. Three further problems:

- The threshold tends to 0 as Area → 2π, while an average over depths does not.
- One connected level curve separates the rim from the core. Cutting it is not a handle reduction.
- "Total length of the cycles ≤ ∫ Σ Lᵢ dr" compares a length with an area.

Single components of a level set can be shorter than the threshold when there are at least three;
the inequality bounds only their total.

![Operation B](../../visualizations/voronoi_ribbon/04_operation_b.png)

Right: the profile L(r) = 2π(1 − r/2) satisfies coarea and capping at every depth with total area
0.97·2π and never meets the threshold. It is a profile, not a surface: it shows that these two
facts alone cannot finish the proof.

## What is left

The open part is the region behind the first handles, where capping leaves genus ≥ 2. A next step that
is not the conjecture in disguise: the bound 2π sin r for small fixed r and general collars.
For small r depending on the surface it is now [proved](../collar_area/README.md); a uniform r is open.

## Reproduce

```
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/voronoi_ribbon.py   # 3 min
.venv/bin/python3 scripts/voronoi_ribbon_viz.py
.venv/bin/python3 -m pytest tests/test_voronoi_ribbon.py
python3 scripts/verify_and_log.py GromovFillingArea.VoronoiSurgery \
  GromovFillingArea/VoronoiSurgery.lean claude-app
```

The script needs `scikit-image` and `pygeodesic`. The surfaces are domes with arch handles outside the
unit ball, hence genuine fillings; distances are exact on the mesh. Labels are refined twice by linear
interpolation, and at most 0.04% of them are moved to keep thin cells connected.
