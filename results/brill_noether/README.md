# Strategy C: Brill–Noether pencils on the antipodal double cover

**Status: the conjecture for g ≥ 2 stays open.** Part 1 shows that the strategy as first written
does not work, and why. Part 2 repairs its Brill–Noether half into an inequality that is sharp on
explicit non-hyperelliptic conformal classes in every genus. The proofs are on paper, not in Lean.
Survey percentages are sampled numerics. No literature search for the inequality was made beyond
the two papers cited, so no claim of novelty is made.

**Notation.** M is an isometric filling of genus g of the circle of length 2π. Σ is M with
antipodal boundary points glued along the seam Γ, so χ(Σ) = 1 − 2g. X → Σ is the orientation double
cover, of genus γ = 2g, with deck map τ. An *odd* loop of Σ is an orientation-reversing one; it
crosses Γ an odd number of times. BCIK is Bangert–Croke–Ivanov–Katz, arXiv:math/0405583. KS is
Katz–Sabourau, arXiv:math/0410312.

## 1. Audit of the strategy

| Claim | Verdict |
|---|---|
| Every non-contractible loop of Σ has length ≥ π | **False.** Only odd loops do (1.1) |
| Large g follows from Gromov's systolic inequality | **False**, since it needs the row above (1.1) |
| SR(2g) grows like 2g/(π log² 2g) | Constant inverted: KS give area/sys² ≳ π·2g/log² 2g |
| For g = 1, τ descends to the antipodal map of S² | **False.** It descends to a reflection (1.2) |
| Every genus-4 X has a τ-equivariant g¹₃ | **False** on a non-empty open set (1.3) |
| One degree-d map gives Area(M) ≥ 4π/d | Constant off by 2: it gives 2π/d (d = 1 is Pu) |
| ρ(2g, 1, d) ≥ 0 iff d ≥ g + 1 | Correct |
| Crofton with hyperplanes in CP^(2g−1) | Hyperplanes meet X in points; that counts degree, not length |

### 1.1 Handle loops can be arbitrarily short
Take the unit hemisphere and remove the cap of radius r at the pole. Glue on a cylinder of
circumference 2π sin r and height (π/2) sin r, close it with a flat disc, and attach g handles of
size δ ≪ r to the disc.

- *This is an isometric filling.* A path entering the cylinder and coming back either stays in it,
  and then projects to the rim circle without getting longer, or climbs it twice, which costs at
  least π sin r, half the rim. Either way it is at least as long as a rim arc, which is at least
  the distance across the removed cap. So boundary distances do not drop.
- *Area* = 2π cos r + (π² + π) sin² r + O(gδ) → 2π, and *shortest non-contractible loop* ≤ O(δ) → 0.

So in every genus there are fillings with area as close to 2π as desired. No lower bound that grows
with g can hold, and no cutoff g₀ exists.

What survives: *if* a filling also has every non-contractible loop of Σ of length ≥ π, then KS
Cor. 3.5 gives Area(X) ≥ 4π once 2g − 1 > 30.198, that is g ≥ 16. (The same code returns the
published 18.201 for the Loewner constant.)

![Short handles](../../visualizations/brill_noether/fig1_systole_counterexample.png)

### 1.2 The degree of an antipodal map is odd
Let f: X → S² have degree d and satisfy f∘τ = −f. It descends to Σ → RP², which pulls w₁(RP²)
back to w₁(Σ). Hence d ≡ w₁(Σ)² ≡ χ(Σ) ≡ 1 (mod 2). A hyperelliptic map has degree 2, so it is never
antipodal. BCIK Lemma 6.1 says the same: τ descends to an inversion in a circle. That circle is what
their genus-1 argument uses, so the g = 1 proof is not the d = 2 case of an antipodal argument.

*Existence.* For every X there is a holomorphic antipodal map of some odd degree ≤ 2g + 1. Take a
quaternionic line bundle of degree 2g + 1; these exist because 2g + 1 ≡ γ − 1 mod 2 and X has no
real points (Gross–Harris). Riemann–Roch gives h⁰ ≥ 2. A section s and its image js are
independent, and s/js is antipodal after removing base points, which come in τ-pairs.

### 1.3 Genus 2: two kinds of conformal class
A non-hyperelliptic X of genus 4 is a quadric ∩ cubic in P³ (both real), and its g¹₃'s are the
rulings of the quadric. A smooth real quadric is one of three types.

- **Signature (4,0):** both rulings are preserved, each giving an antipodal degree-3 map.
- **Signature (2,2):** impossible. It would give a real pencil of odd degree, but τ has no fixed
  points, so real divisors have even degree.
- **Signature (3,1):** τ *swaps* the rulings, so there is no equivariant g¹₃ at all.

The third type occurs: x₀² = x₁² + x₂² + x₃², 4x₀³ + x₁³ + 2x₂³ + 3x₃³ = 0. It has no real points,
since on the sphere x₀ = 1 the cubic is at least 1. It is smooth (checked by Gröbner basis mod 101).
Both conditions are open. On this set the least antipodal degree is 5.

## 2. The monodromy inequality

Let f: Σ → RP² be the quotient of an antipodal map of odd degree d. A line ℓ ⊂ RP² missing the
branch points has a monodromy permutation σ_ℓ ∈ S_d. Let E_ℓ be the average over lines (uniform
measure).

> **Theorem A.** For every isometric filling M whose Σ lies in the conformal class of f,
>
> Area(M) ≥ 2π · B(f),  B(f) = E_ℓ [ Σ 1/|c| over the odd cycles c of σ_ℓ ].

*Proof.* A k-cycle of σ_ℓ is a closed curve in f⁻¹(ℓ) covering ℓ k times. As f pulls w₁ back to w₁,
the curve is an odd loop when k is odd. Its h-length is then ≥ π: it splits at Γ into arcs of M
whose ends, read modulo antipodes, go once around, and the triangle inequality applies. Let g₀ be
the pulled-back round metric, h = φ²g₀, and give a k-cycle with k odd the weight c = 1/k, others 0.
Let w(x) be the mean weight over the directions at x. Crofton gives

    π B ≤ E_ℓ ∫_{f⁻¹ℓ} c φ ds₀ = ½ ∫_Σ φ w dA₀ ≤ ½ Area(h)^½ (∫ w² dA₀)^½,
    ∫ w² dA₀ ≤ 2 E_ℓ ∫_{f⁻¹ℓ} c² ds₀ = 2 E_ℓ Σ (1/k²)·πk = 2π B.

So Area(h) ≥ 4π²B²/(2πB) = 2πB. ∎ (h is Lipschitz across Γ, so conformal coordinates exist.)

The case d = 1 is Pu's sharp inequality. The weight 1/k is the best that depends only on the line.
Skipping the last estimate gives **N(f) = B² / mean_x Σ_s w(x,s)² ≥ B**. Any other weights
c ≥ 0 are also allowed; **N_opt** optimises them over the cells of the line arrangement.

**Degree 3.** Let p, q, r be the shares of lines with trivial, transposition and 3-cycle monodromy.
Then B = 3p + q + r/3, and **Area(M) ≥ 2π whenever r ≤ 3p**. The plain Cauchy–Schwarz bound was
2π/3 ([results/real_gonal_systole](../real_gonal_systole/README.md), Prop. 1).

![Monodromy of lines](../../visualizations/brill_noether/fig2_line_monodromy.png)

> **Theorem B (explicit classes, every genus).** If all branch points lie in a cap of radius r and
> lines missing the cap have trivial monodromy, then B ≥ d − (d − 1/d) sin r. So Area(M) ≥ 2π when
> sin r ≤ d/(d+1); for d = 3 this is r ≤ 48.6°.

*Proof.* A random line meets the cap with probability sin r. Off it, B's integrand is d; on it, at
least 1/d, because an odd-degree permutation has an odd cycle. ∎

> **Theorem C (the degree penalty disappears on average).** Fix any n = d + 2g − 1 distinct points
> of RP². The mean of B over all connected simple degree-d covers branched there does not depend
> on the points. For d = 3 it is (20T/3 − 12)/(6T − 6) with T = 3^(2g+1), which exceeds 1.

*Proof.* Covers are tuples (t₁,…,t_n, a) with a²t₁⋯t_n = 1, and any line can play the role of a, so
the mean of B is the mean of the odd-cycle weight of a. For d = 3 the connected tuples number T − 3
with a = 1, 3T − 3 with a a transposition and 2T with a a 3-cycle, each up to a common factor. ∎
Here the counts are 3(T/3·…) normalised as in `tests/test_brill_noether.py`, which checks the
formula by full enumeration.

*Consequence.* **For every g ≥ 2 and every choice of 2g + 2 distinct points in RP², some
connected triple cover branched there has a conformal class on which Area(M) ≥ 2π is proved.** Its X is trigonal of
genus 2g ≥ 4, hence not hyperelliptic, so it is not covered by BCIK.

Exact means (rational values in `results.json`):

| g | d = 3 | d = 5 | d = 7 | d = 9 |
|---|---|---|---|---|
| 2 | 1.107 | 1.076 | 1.008 | 0.954 |
| 3 | 1.111 | 1.124 | 1.087 | 1.043 |
| 4 | 1.111 | 1.141 | 1.127 | 1.096 |
| 12 | 1.111 | 1.151 | 1.171 | 1.182 |

If a were uniform in S_d, the mean would be Σ 1/k² over odd k ≤ d, which increases to π²/8. The
table approaches these values as g grows. The old bound was 1/d.

![No degree penalty](../../visualizations/brill_noether/fig4_no_degree_penalty.png)

## 3. Numerics

Random covers: uniform branch points and uniform connected monodromy. This is *not* a natural
measure on moduli space. The values are Monte Carlo estimates, not certificates.

| filling genus, degree | covers | B ≥ 1 | N ≥ 1 | N_opt ≥ 1 | lowest N_opt |
|---|---|---|---|---|---|
| 2, 3 | 2000 | 55.8% | 92.2% | 99.9% | 0.94 |
| 2, 5 | 500 | 52.6% | 82.6% | 95.0% | 0.64 |
| 3, 3 | 500 | 60.4% | 96.8% | 100% | 1.18 |
| 3, 5 | 500 | 53.6% | 91.6% | 99.2% | 0.63 |

These replace the figures of the first version, whose direction sampling was unreliable when branch
points cluster. Directions are now integrated exactly and points are importance-sampled.

![Genus 2 survey](../../visualizations/brill_noether/fig3_genus2_survey.png)

**Independent check.** `results/real_gonal_systole` computed, by a separate convex program on
meshes, the true least area R (in units of 2π) for 70 triple covers. Theorem A requires bound ≤ R.
B and N respect this on all 70. N_opt does on 69; the exception, `g2tw_s00`, has N_opt = 1.829
against R ≤ 1.821 on the level-3 mesh, but R = 1.867–1.878 on the finer level-4 mesh.

![Mesh check](../../visualizations/brill_noether/fig6_mesh_crosscheck.png)

## 4. Both pencils of a genus-2 class

A genus-2 class of signature (4,0) is a (3,3) form F(z,w) on P¹×P¹ invariant under the antipodal
map on both factors (16 real parameters, 9 moduli). Its two projections are its two antipodal
degree-3 maps. `scripts/brill_noether_two_pencils.py` samples such forms with the
SU(2)×SU(2)-invariant Gaussian measure, a more natural measure than random branch data.

**The second pencil alone does not help.** On 400 random classes:

| bound ≥ 1 | one pencil | better of the two |
|---|---|---|
| B | 4.3% | 4.5% |
| N | 50.8% | 57.3% |
| N_opt | 99.75% | 99.75% |

The two values of B have correlation 0.95, and the median of B is 0.63. So the 56% success of the
closed criterion in section 3 is an artefact of sampling branch data uniformly. For typical
genus-2 classes the criterion r ≤ 3p fails, and optimised weights are needed. A search that
minimises the better of the two N_opt finds classes where both are below 1 (0.80 and 0.78).

**The two pencils used together do help.** Let ρ₁, ρ₂ be the two pulled-back round conformal
factors, and give weights c ≥ 0 to odd components over lines of *either* sphere. The proof of
Theorem A then gives, with w_i the direction averages for pencil i and dA any reference area,

    Area(M) ≥ 4π² (E Σ c)² / ∫_Σ (w₁ ρ₁ + w₂ ρ₂)² dA,

where E Σ c adds the means over both families of lines. Because the integrand is one square, the
bound gains wherever the two families put length in different places.

| Search (6 runs each) | first pencil | second pencil | joint |
|---|---|---|---|
| against each pencil | 0.87–1.26 | 0.84–1.26 | **1.23–1.52** |
| against the joint bound | 0.80–1.12 | 0.78–1.14 | **1.02–1.42** |

The lowest joint value, for run 0 of the second search, is 1.02 and 1.14 on two samples and 1.04
and 1.08 on two larger ones. These searches found no class below 1, but they were short (50 steps in
32 parameters) and **missed a region where the joint bound does fail**: see section 5.

![Two pencils](../../visualizations/brill_noether/fig7_two_pencils.png)

## 5. Pinching the handles: the joint bound fails too

> **Theorem D.** There are smooth genus-2 classes of signature (4,0) on which no choice of
> weights on lines of the two degree-3 pencils, used separately or jointly, proves Area(M) ≥ 2π.

*The family.* Choose p, q ∈ RP² at angle δ with 0 < δ ≤ 90°. In a coordinate where the critical
points are ±a and their antipodes, with s = a² + a⁻², there are exactly two antipodal cubic maps
with these critical points up to rotation:

    f_b(u) = u(u² + b)/(1 + bu²),   b² − sb − 3 = 0.

The image of u ↦ (f_b₁(u), f_b₂(u)) is a real (3,3) curve F₀ = 0 with four cusps. For generic real
G the curve X_t = {F₀ + tG = 0} is smooth of genus 4. As t → 0 it becomes a sphere Y with a torus
tail at each of ±p, ±q, which are the two pinched handles, and its pencils tend to f_b₁ and f_b₂.

*Weak duality.* Let φ be a density on Σ for which every odd component over every line of either
pencil has length ≥ π. For weights c ≥ 0 and w as in section 4, π·E Σc ≤ ½∫φw ≤ ½‖φ‖‖w‖, so the
joint bound is at most Area(φ)/2π.

*Step 1: the limit.* Let J₀ be the best bound for f_b₁, f_b₂ on the round RP² = Y/τ. The round
density gives J₀ ≤ 1. The best measure on lines exists by weak compactness. If J₀ = 1, equality in
duality with the round density forces almost every curve used to be a great circle and w to be
constant. By injectivity of the Funk transform the curves then fill out all great circles
uniformly. So for some b a set of lines of positive measure, hence by analyticity an open set, has
a preimage component that is a great circle. A holomorphic map taking an open set of great circles
to great circles is Möbius, but f_b has degree 3. Hence J₀ < 1.

*Step 2: small t.* Take a near-optimal density for J₀ on Y and add logarithmic annuli of width π in
the necks. Their area tends to 0 because the necks have modulus tending to ∞. An odd component
either crosses an annulus, so has length ≥ π, or stays in Y away from the necks and is close to a
limit curve. None stays inside a tail, since tails contain no odd loops. So the joint bound on X_t
is at most J₀ + o(1) < 1. ∎

*Size of the gap* (`scripts/brill_noether_degeneration.py`: a convex program for φ, rescaled by the
shortest curve among 3000 fresh lines per pencil; numerical, not interval-certified):

| δ | 10° | 20° | 35° | 50° | 70° | 90° |
|---|---|---|---|---|---|---|
| cap on J₀ (φ of degree 8) | 0.9998 | 0.996 | 0.977 | 0.962 | 0.923 | 0.906 |

At 90° the cap falls to **0.895** with φ of degree 16.

*Check on smooth curves.* The code of section 4, which knows nothing of the limit, gives these
joint bounds on X_t at δ = 90° (three random G each):

| t | 10⁻¹ | 10⁻² | 10⁻³ | 10⁻⁴ | 10⁻⁵ |
|---|---|---|---|---|---|
| joint bound | 1.35–1.64 | 1.03–1.17 | 0.89–0.97 | 0.85–0.89 | 0.84–0.88 |

![Pinched handles](../../visualizations/brill_noether/fig8_degeneration.png)

**This is not a counterexample to the conjecture.** The least area on X_t tends to exactly 2π (the
round metric with the annuli above has area 2π + o(1)). Degree-3 lines simply are not the shortest
odd loops, which here are round geodesics.

As δ → 0 the handles merge, one pencil becomes the identity on Y and the other the cube map
u ↦ u³. Then J₀ → 1, although the cube map alone gives only 1/3.

## 6. Where Strategy C stands

Near this boundary a pencil can only be sharp if it becomes the *identity* on Y. A limit linear
series of degree d does that with a base point at each of the 2g torus tails, which needs
d ≥ 2g + 1. That is exactly the Riemann–Roch degree of 1.2. So the pencils of least degree are the
wrong ones; degree 2g + 1 is the first that is not excluded, and is 5 in genus 2.

> **Remaining target.** *For every ovalless real X of genus 2g, the antipodal maps of degree 2g + 1,
> used jointly, have joint bound ≥ 1.*

This is unproved. The heuristic above gives only the limit 1 at the boundary, not the side from
which it is approached. Next steps:

1. build the degree-5 pencils on X_t explicitly and compute their joint bound;
2. expand to second order in the handle size, to see whether 1 is approached from above;
3. the signature (3,1) classes, where degree 5 is already the least degree.

## Reproduce
```
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/brill_noether_monodromy.py  # ~90 s
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/brill_noether_two_pencils.py survey  # ~40 s
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/brill_noether_two_pencils.py joint --steps 50  # ~4 min
python3 scripts/brill_noether_degeneration.py dual  # ~80 s
python3 scripts/brill_noether_degeneration.py smooth  # ~45 s
python3 scripts/brill_noether_viz.py
python3 -m pytest tests/test_brill_noether*.py
```
