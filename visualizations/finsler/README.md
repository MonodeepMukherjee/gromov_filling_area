# Filling area with Finsler metrics: a bound for every genus, and where such bounds stop

**Outcome.** Gromov's conjecture stays open. Allowing reversible Finsler metrics and measuring
Holmes–Thompson (HT) area gives three results that we did not find in the literature.

1. **A lower bound for every genus.** Every oriented filling of the circle of length 2π has HT area
   at least 3π/2, which is 75% of 2π. The piecewise-linear case is proved in Lean. An exact
   computer certificate raises the bound to **77.649%**.
2. **A ceiling for the method.** Surfaces whose rim runs several times round the circle need only
   **93.397%** of 2π per turn. No calibration can prove more than that. A proof of the conjecture for
   Finsler metrics therefore has to use that the rim runs round once.
3. **Exact values for the discrete problem.** With such multiple turns allowed, the number of
   squares needed to fill a cycle of length 2n first drops below the hemisphere's n(n−1)/2 at n = 7,
   where it is 41/2. This answers the task in section 14.1 of Cossarini's paper. For surfaces whose
   rim runs once round, the minimum is still n(n−1)/2 for all n ≤ 8, in every genus. Lean proves
   this for n ≤ 7.

![Bounds and ceiling](01_bounds_window.png)

## Comparison with known bounds

| Fillings | Area | Known for every genus | Here |
| :--- | :--- | :--- | :--- |
| Riemannian, orientable | Riemannian | 11π²/20 ≈ 5.428, 86.4% (Züst 2026) | 77.6%, which is **weaker** |
| Reversible Finsler, orientable | HT | no published bound found; this repository's 2π²/3 for μH² and Mahler's inequality give 4π/3, 66.7% | **75%** in Lean, **77.6%** certified |

For disks the sharp HT bound 2π is known (Ivanov). HT area is at most Busemann–Hausdorff area and at
most Gromov's mass\*, so the lower bounds here hold for those areas too.

## Statements and their status

| | Statement | Status |
| :-: | :--- | :--- |
| A | The HT comass of a constant 2-form K on ℓ∞ₙ is (π/4)·‖K‖, where ‖K‖ = max pᵀKr over sign vectors p, r (a cut norm) | proof below; the inequality in Lean, [`FinslerCutNorm`](../../GromovFillingArea/FinslerCutNorm.lean) `zonotope_comass` |
| B | HT(M) ≥ 3π/2 for every oriented filling M | proof below; piecewise-linear surfaces in Lean, [`FinslerPLFilling`](../../GromovFillingArea/FinslerPLFilling.lean) `htArea_ge` |
| C | HT(M) ≥ 4.87885 = 0.77649 · 2π for every oriented filling M | proof below plus an exact certificate, [`whitney_n9_k1.txt.gz`](../../results/finsler/whitney_n9_k1.txt.gz) |
| D | An oriented square-celled surface that fills the cycle C₂ₙ without shortcuts has at least 0.77649 · n(n−1)/2 squares, for every n, in any genus | proof below from C; the bound 6m² for C₈ₘ in Lean, [`OrientedSquareFilling`](../../GromovFillingArea/OrientedSquareFilling.lean) `six_mul_sq_le_card` |
| E | The rational filling number f_Q(n) of C₂ₙ is 1, 3, 6, 10, 15, 41/2, 373/14, 1359/40 for n = 2, …, 9 | exact primal and dual certificates |
| F | The least number of squares in an even oriented filling of C₂ₙ is n(n−1)/2 for n ≤ 8, over surfaces of every genus. For n = 9 it is 35 or 36 | n ≤ 7 in Lean, [`SquareHemisphere`](../../GromovFillingArea/SquareHemisphere.lean) `isLeast_card`; n = 8, 9 by exact computation |
| G | No calibration proves more than 0.93397 · 2π | proof below plus an exact chain for n = 10; the discrete case n = 7 in Lean, [`CalibrationGapN7`](../../GromovFillingArea/CalibrationGapN7.lean) `calibration_le` |

"Exact" means rational numbers, checked in integer arithmetic by a script that shares no code with
the solver. The Lean modules use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Proofs

M is a compact oriented surface with a reversible Finsler metric, ∂M is a circle of length 2π, and
d(x, y) on ∂M is the arc distance (no shortcuts). The HT area is ∫ |B°|/π, where B° is the dual unit
ball at each point.

### A. Comass is a cut norm

Let c₁, …, cₙ be vectors in the plane and Z = conv{±cᵢ}. A centrally symmetric polygon is a sum of
segments, Z = Σₖ [−gₖ, gₖ]. So cᵢ = Σₖ εₖᵢ gₖ with |εₖᵢ| ≤ 1, and |Z| = 2 Σₖₗ |det(gₖ, gₗ)|. Hence

> Σᵢⱼ Kᵢⱼ det(cᵢ, cⱼ) = Σₖₗ det(gₖ, gₗ) · εₖᵀKεₗ ≤ ‖K‖ · |Z| / 2.

If the cᵢ are differentials of 1-Lipschitz functions gᵢ, then Z ⊂ B°. So Σ_{i<j} Kᵢⱼ dgᵢ∧dgⱼ is at
most (π/4)‖K‖ times the HT density. Taking cᵢ = pᵢe₁ + rᵢe₂ with optimal signs gives equality.

### B. Four functions give 3π/2

Let x₀, …, x₃ be boundary points at angles 0, π/4, π/2, 3π/4, let xᵢ′ be their antipodes, and
gᵢ = ½(d(·, xᵢ) − d(·, xᵢ′) + π). Each gᵢ is 1-Lipschitz and equals d(·, xᵢ) on ∂M. By Stokes,
∫ dgᵢ∧dgⱼ is the area enclosed by the boundary curve (gᵢ, gⱼ). It is 3π²/8 for each of the pairs 01,
12, 23, 03. These four pairs form a K with ‖K‖ = 4. So 3π²/2 ≤ π · HT(M).

![Proof in pictures](05_four_anchor_proof.png)

### C. Whitney forms give 77.6%

Take n antipodal pairs and scale the circle to length 2nk. The functions gₚ map M into the polytope
E = {F ∈ ℝⁿ : |Fₚ₊₁ − Fₚ| ≤ k, Fₙ = nk − F₀}, whatever the genus and metric of M.

![Every filling maps into one polytope](06_tight_span.png)

Triangulate E by the simplices v₀, v₁ = v₀ ± e_{π(1)}, v₂ = v₁ ± e_{π(2)}, …, where v₀ is an integer
point with v₀,ₚ ≡ kp (mod 2). The image of ∂M runs along edges. Give each edge a number
α(u → v) = −α(v → u), and let α also denote the Whitney 1-form with these edge integrals. Its
restriction to a face is the same from every adjacent simplex, so Stokes holds for Lipschitz maps
into E. On each simplex dα is constant. In the basis of steps vᵢ − vᵢ₋₁ its matrix is

> Wᵢⱼ = 2 [ αᵢ,ⱼ − αᵢ₋₁,ⱼ − αᵢ,ⱼ₋₁ + αᵢ₋₁,ⱼ₋₁ ],  i < j,  αᵢⱼ = α(vᵢ → vⱼ).

Steps are signed coordinate vectors, so A applies with the cut norm of W. Let
L = (sum of α along ∂M) / (k² · max ‖W‖), the maximum taken over all simplices. Then

> **HT(M) ≥ 4πL/n².**

Every α gives a valid bound, and the best one solves a linear program. Certified values, rounded
down:

| n | k | L | HT(M) ≥ | share of 2π |
| :-: | :-: | :-: | :-: | :-: |
| 4 | 1 | 6 | 4.71238 | 75.000% |
| 5 | 1 | 9.33332 | 4.69144 | 74.666% |
| 5 | 2 | 9.39111 | 4.72048 | 75.128% |
| 6 | 1 | 13.51660 | 4.71818 | 75.092% |
| 7 | 1 | 18.78391 | 4.81725 | 76.669% |
| 8 | 1 | 24.73510 | 4.85672 | 77.297% |
| 9 | 1 | 31.44798 | **4.87885** | **77.649%** |

As an independent test, `hemisphere.py` integrates the pulled-back form over the round hemisphere,
point by point. The mean agrees with 2L/n² to within 10⁻⁴, as Stokes demands.

![Efficiency on the hemisphere](02_calibrations_on_hemisphere.png)

### D. Squares

A unit square with the ℓ¹ metric has HT area 4/π. The argument of C then shows that every oriented
square-celled filling of C₂ₙ has at least L squares, for the L of the table with k = 1. For n = 5 this
gives 10 = n(n−1)/2, which is sharp. The surface need not be even. For larger n the bound at the end
of G is better.

### E, F. Rational and integral fillings

A square-celled surface is even if its edge graph is bipartite. Even fillings of C₂ₙ map, without
increasing distances, to the bipartite injective hull of C₂ₙ: a graph on the 2ⁿ sign vectors with
(3ⁿ−1)/2 edges. The map is explicit. For a vertex v and p < n take (d(v, p) − d(v, p+n) + n)/2 and
round it to the parity of d(v, 0) + p, towards n/2
([`EvenSquareRetraction`](../../GromovFillingArea/EvenSquareRetraction.lean)). Let f_Q(n) be the
least weight of a rational combination of oriented 4-cycles of the hull with boundary C₂ₙ. It bounds
the number of squares from below, and it is a linear program.

| n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| hemisphere, n(n−1)/2 | 1 | 3 | 6 | 10 | 15 | 21 | 28 | 36 | 45 |
| f_Q(n) | 1 | 3 | 6 | 10 | 15 | **41/2** | **373/14** | **1359/40** | 39885/949 (†) |
| even surfaces need | 1 | 3 | 6 | 10 | 15 | 21 | 28 | 35 or 36 | 43 to 45 |

(†) Exact upper bound. The certified lower bound is smaller by less than 10⁻⁸.

At n = 7 the value 41/2 comes from one disk of 41 squares whose rim runs twice round the cycle.

![41 squares](03_fortyone_squares.png)

For n ≤ 7 the last row is f_Q(n) rounded up. In Lean this is a certificate: an integer edge function
with flux at most D around every square of the hull and more than D(n(n−1)/2 − 1) along the cycle.
The kernel checks all pairs of consecutive edges, about 41,000 for n = 7
([`HullCertificate`](../../GromovFillingArea/HullCertificate.lean),
[`SharpSquareCount`](../../GromovFillingArea/SharpSquareCount.lean)). At n = 8 one more step is needed. A filling by 27
squares can only use squares whose slack is at most 27 − f_Q(8) in every optimal dual. With 277
rational duals this leaves 3,488 of the 587,584 oriented squares. A branch-and-bound tree with 4
leaves, each closed by a dual bound in integer arithmetic, excludes those. CP-SAT and HiGHS agree.
The same method excludes 34 squares at n = 9.

![Rational filling numbers](04_rational_filling_numbers.png)

### G. The ceiling

Let S be an oriented surface whose rim runs N ≥ 1 times round the circle, without shortcuts: rim
points are at least as far apart in S as their images on the circle. Let c be the infimum of
HT(S)/(2πN) over all such S. Distance functions to points of the circle still extend to 1-Lipschitz
functions on S. So a calibration that proves HT(M) ≥ c₀ · 2π for all fillings M also proves c ≥ c₀.

> **c ≤ f_Q(n) / (n(n−1)/2) for every n.**

Take an optimal rational chain for C₂ₙ and clear denominators. Gluing cancelling sides gives a
square-celled surface with N·f_Q(n) squares whose rim runs N times round the cycle, without shortcuts
between vertices. Give the squares the ℓ¹ metric, so each has HT area 4/π. There are nN walls that
end on the rim. For each of them, cut a slit along one edge that the wall crosses. The slit is a
circle of length 2. Fill it with a surface that is optimal for c up to ε. If the rim of that surface
runs N′ times round the slit, take N′ copies of everything else and glue sheet by sheet. Now every
strip of squares from rim to rim is blocked. A shortest path between rim points can therefore be
pushed through a vertex, and there are no shortcuts at all. Per turn the HT area is
(4f_Q(n) + 2nc)/π for a circle of length 2n. As a share of the hemisphere this is

> c ≤ 2f_Q(n)/n² + c/n,

which is the claim. [`verify_composition.py`](../../scripts/finsler/verify_composition.py) builds one
step of this from the 41-square disk of n = 7: a surface with 4592 squares whose rim runs 4 times round
C₉₈. It checks all rim distances. That is 1148 squares per turn, against 1176 for the hemisphere.

With hemispheres in the slits the construction is Cossarini's Theorem 8.1. The value at n = 10 is
c ≤ 0.93397.

Burago and Ivanov (2002) showed that calibrations must fail for the HT area. Cossarini estimated the
saving in their example at about 0.05%. Here it is 6.6%.

The same construction turns lower bounds for c into lower bounds for squares. An oriented
square-celled filling of C₂ₙ with m squares satisfies (4m + 2nc)/π ≥ 2cn²/π, so
m ≥ c · n(n−1)/2. With C this gives D for every n.

## Limits

- The conjecture itself is untouched. For Riemannian metrics stronger bounds are known.
- C, the general form of D, and G rest on the proofs above, which are not formalised or refereed, and
  on exact computer certificates.
- The Lean theorem for B covers piecewise-linear surfaces. It assumes that the four functions are
  affine and 1-Lipschitz on each face, and that the rim has a vertex at each multiple of π/4.
- Everything needs an orientation. Non-orientable fillings are not covered.
- F concerns even surfaces. For general oriented square-celled surfaces the count n(n−1)/2 is
  certified for n ≤ 5 only. The cases n = 8 and 9 of F are computations, not Lean theorems.
- The ceiling G limits calibrations for the HT area of Finsler metrics. It says nothing about methods
  that use that a metric is Riemannian.
- "Not found in the literature" describes our search. It is not a proof of novelty.

## Reproduce

Check all stored certificates:

```bash
.venv/bin/python3 -m pytest tests/test_finsler.py
```

```bash
.venv/bin/python3 scripts/finsler/verify_rational_filling.py
```

```bash
.venv/bin/python3 scripts/finsler/verify_whitney.py results/finsler/whitney_n*.txt.gz
```

```bash
.venv/bin/python3 scripts/finsler/verify_composition.py
```

Recompute them:

```bash
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/finsler/rational_filling.py 2 10
```

```bash
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/finsler/integer_filling.py 8 27
```

```bash
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/finsler/whitney_calibration.py 7 1 --out out
```

Write the Lean certificates for F again:

```bash
.venv/bin/python3 scripts/finsler/export_hull_certificate.py
```

Figures come from `scripts/finsler/fig_*.py` (300 dpi). Packages are listed in
[`requirements.txt`](../../requirements.txt). Data: [`results/finsler`](../../results/finsler).

## References

- M. Gromov, *Filling Riemannian manifolds*, J. Differential Geom. 18 (1983).
- S. Ivanov, *Filling minimality of Finslerian 2-discs*, arXiv:0910.2257.
- D. Burago, S. Ivanov, *On asymptotic volume of Finsler tori, minimal surfaces in normed spaces, and
  symplectic filling volume*, Ann. of Math. 156 (2002).
- M. Cossarini, *Discrete surfaces with length and area and minimal fillings of the circle*,
  arXiv:2009.02415.
- J. Briggs, C. Wells, *A discrete view of Gromov's filling area conjecture*, arXiv:2602.17859.
- L. Chen, X. Li, Y. Zhong, *A Fourier approach to Gromov's filling area conjecture*,
  arXiv:2609.08251.
- R. Züst, *Examples of absolutely minimal polyhedral chains in maximum norm spaces*,
  arXiv:2610.29593.
