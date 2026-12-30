# The filling radius of the circle in Banach spaces, against the filling area bound

**Outcome.** The conjecture stays open, and the best constant 6.0289 does not move. The filling radius of the circle in a Banach space is now pinned
down: it lies in [π/3, 4π/9], and both ends occur. As a way to bound the filling **area** it is a dead end: it gives 52% of 2π, and
this method cannot pass 76%.

![Fillings in two Banach spaces](00_fillings.png)

## 1. The question

Let C be a circle of length 2π, embedded in a Banach space V so that ‖c(a) − c(b)‖ is the distance along the circle. The **filling radius** FillRad(C ⊂ V) is the least r such that
C can be filled inside its r-neighbourhood. Gromov used V = L^∞, where it is π/3 (Katz). Gromov's area problem allows
every surface, and each surface sits in some Banach space. So two questions arise: how does the filling radius depend on V, and how much area does it force?

| Space V | FillRad | Status |
| :-- | :-: | :-- |
| any normed space | in [π/3, 4π/9] | **Lean**, `fillRad_mem_Icc` |
| C(S¹) with the sup norm | π/3 | **Lean**, `fillRad_distCircle` |
| L¹ | π/3 | on paper (section 2) |
| Lipschitz-free space of the circle | 4π/9 | on paper, with a linear programme as check |
| Hilbert space, finite-dimensional spaces | – | contain no isometric circle |

## 2. Three points decide

> **Proposition (on paper).** FillRad(C ⊂ V) is the least circumradius in V of three points of C whose three arcs all have length at most π.

**Proof.** *Upper bound.* Let m be within R of u₁, u₂, u₃. Then R is at least half of each arc. Contract each arc uᵢuⱼ onto the path uᵢ → m → uⱼ by straight segments,
matching halves. Each segment has both ends in the ball of radius R around uᵢ or uⱼ, so it stays there. What remains is a tripod, which contracts to m.
*Lower bound.* If a filling stays within r of C and r is below the least circumradius, take the points of C that are within r of a point x. No three
of them have all arcs ≤ π, so they lie in an open half circle, and a weighted mean of them is not zero. Its direction retracts the filling to C. ∎

![Circumradius of all triples](01_circumradius.png)

- **At least π/3:** the largest arc is at least 2π/3, and the circumradius is at least half of it.
- **At most 4π/9:** the centroid m of three equally spaced points has ‖m − u₁‖ ≤ (0 + 2π/3 + 2π/3)/3 = 4π/9.
- **L^∞ and L¹ reach π/3.** In L^∞ balls that meet in pairs have a common point. In L¹ the pointwise median of three points at mutual distance 2π/3 is at distance π/3 from each.
- **The Lipschitz-free space reaches 4π/9** at equally spaced points. There the points are Dirac masses and the norm is the transport distance.
  Let f(x) = max(4π/9 − d(x, 0), −2π/9). It is 1-Lipschitz, and its three rotations fᵢ add up to 0. For every measure m of mass 1,
  Σ‖m − δᵢ‖ ≥ Σ (fᵢ(uᵢ) − ∫fᵢ dm) = 3 · 4π/9, so one of the three distances is at least 4π/9. That unequal triples are not better was only
  computed: all triples on grids of 12 and 36 points, by linear programmes.

## 3. What Lean proves

[`FillingRadius.lean`](../../GromovFillingArea/FillingRadius.lean). A compact set fills C if it contains C and does not retract onto it. Images of compact surfaces of every genus qualify.

| Theorem | Statement |
| :-- | :-- |
| `exists_far_point` | in every metric space, every filling has a point at distance ≥ π/3 from all of C |
| `IsometricFilling.exists_far_point` | the same for the fillings of the area problem, any genus |
| `exists_filling_of_center` | a point within R ≥ π/3 of three equally spaced points gives a filling within R |
| `fillRad_mem_Icc` | FillRad ∈ [π/3, 4π/9] in every normed space |
| `fillRad_distCircle` | FillRad = π/3 in C(S¹) |

The far point comes from an explicit map: if all of S were closer than π/3, then x ↦ ∫ max(0, T − d(x, c(u))) e^{iu} du would have no zero and would retract S onto C.
The older file `GromovFillingRadius.lean` only combines inequalities that it assumes; this one has no such hypotheses.

The Lean definition uses "does not retract". Fillings by chains, as in Gromov's definition, are fillings in this sense, and the ones built here
are discs. So the bounds hold for both definitions.

## 4. How much area does it force?

Let M be a filling and cut it at distance t from the boundary. The level curves are homologous to C within t of it, in L^∞(M).
A loop of length ℓ can be filled in L^∞ within ℓ/6 of itself, so t + ℓ/6 ≥ π/3 for the longest one. That is

> length(t) ≥ 2π − 6t, and by the coarea inequality **area ≥ ∫₀^{π/3} (2π − 6t) dt = π²/3 ≈ 3.29**, on paper, for every genus.

![Level curves and area](02_area.png)

This is weaker than π²/2 from two distance functions, which is in Lean. **Could a better estimate of the level curves rescue it?** No. In L^∞ I looked for
short loops within t of C and homologous to it there. Since L^∞ is injective only the distances matter, and the shortest loop for given contact points is
a linear programme. The loops found (orange) are explicit, so any lower bound for the length lies below them. Their integral is 4.75, or 76% of 2π. The search is random, so better loops
may exist; they would lower the ceiling further.

Two reasons for the loss:

- the hemisphere reaches depth π/2, but the filling radius guarantees only π/3;
- the estimate treats each level curve alone, and forgets that one surface carries them all.

The ceiling is for this method: length of level curves up to depth π/3, with distances in L^∞. It says nothing against the conjecture.

## 5. What this does not do

- No area bound improves.
- The proposition, the L¹ and Lipschitz-free values, and section 4 are not in Lean.
- I found no source for the interval [π/3, 4π/9], but I ran only one search. The value π/3 in L^∞ is Katz's.

## Reproduce

```bash
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/filling_radius/radius.py   # about half a minute
python3 scripts/filling_radius/render.py
python3 -m pytest tests/test_filling_radius.py
```

The search for short loops stops on time, so its last digits depend on the machine.

## Sources

- M. Gromov, *Filling Riemannian manifolds*, J. Differential Geom. 18 (1983).
- M. Katz, *The filling radius of two-point homogeneous spaces*, J. Differential Geom. 18 (1983).
- M. Katz, C. Lescop, *Filling area conjecture, optimal systolic inequalities, and the fiber class in abelian covers*, [arXiv:math/0412011](https://arxiv.org/abs/math/0412011).
