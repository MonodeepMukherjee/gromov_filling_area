# Arithmetic tensors: cyclic-invariant polynomial 2-forms

**Outcome: no new best bound.** The best value verified here is 5.374 (85.5% of 2π), below the
6.0289 this repository already has. What is new here is how much a polynomial form gains over a
constant one: four anchor pairs already beat what constant coefficients reach with any number.

## Setup

For anchors s_j = πj/n let f_j(x) = (d(x, s_j) − d(x, s_j + π))/2. Each f_j is 1-Lipschitz, and
f = (f_1, …, f_n) maps the filling into a polytope K. Take a polynomial 1-form L = Σ P_j(f) df_j
of degree d. Modulo exact forms it is a tensor in the Schur module S_(d,1)(Qⁿ). By Stokes, for
every **oriented** compact Riemannian filling of any genus,

> Area ≥ (integral of L over the rim) / comass(dL).

Averaging over the symmetries of the anchors (order 4n) never hurts, so only invariant tensors
matter. Unlike the Petrie cell weights, a coefficient here may depend on all f_k, not just two.

## Degree 1: exact and cyclotomic

The comass is the largest eigenvalue over the odd characters, attained by the maps that wind k
times. The best constant-coefficient bound with n equally spaced pairs is

> B_n = (2π²/n³) Σ_{k odd < n} cot(πk/2n) / sin²(πk/2n), and B_n → 14ζ(3)/π ≈ 5.3568.

By averaging over rotations, no finite set of anchors, equally spaced or not, exceeds 14ζ(3)/π with
constant coefficients. The limit was already known in this repository; the finite formula is exact.

B_n/π² lies in Q(ζ_4n). The Galois group only changes the signs of the terms, so B_n/π² is the
largest of its conjugates: 1/2 for n = 2, √(64/243) for n = 3, √(9/32) for n = 4, 29/54 for n = 6.
Minimal polynomials for n ≤ 24 were rebuilt from 120-digit conjugates and are irreducible.
An independent linear program gives the same B_n to at least 13 digits.

![Conjugates](02_galois_conjugates.png)

## Degrees 3 and 5

| n | degree | invariants | found (numerical) | verified | linear program value |
| :-: | :-: | :-: | :-: | :-: | :-: |
| 3 | 1 | 1 | 5.0651 | exact | 5.0651 |
| 3 | 3 | 4 | 5.2874 | 5.2716 | 5.2881 |
| 3 | 5 | 10 | 5.3574 | 5.3414 | 5.3587 |
| 4 | 1 | 2 | 5.2341 | exact | 5.2341 |
| 4 | 3 | 9 | 5.4815 | **5.3740** | 5.4924 |
| 4 | 5 | 29 | 5.4929 | – | 5.5791 |
| 5 | 3 | 14 | 5.5684 | – | 5.6044 |
| 6 | 3 | 23 | 5.6666 | – | 5.6812 |
| 5 | 5 | 58 | not converged | – | 5.7112 |

* **found**: rim integral over the largest comass a multistart search found. A search can miss the
  maximum, so these are estimates, not bounds. An earlier single-start version did miss some.
* **verified**: the comass is bounded above on all of K by branch and bound (Bernstein
  coefficients, convexity of the comass, and a dual or phase-grid bound at each point). This is
  floating point without interval arithmetic, and nothing here is in Lean.
* **linear program value**: with finitely many constraints, a ceiling for that n and degree, up
  to solver tolerance. All are below 6.0289.

For comparison, the Petrie cell search gives 5.2341, 5.4778, 5.5905 and 5.6843 at n = 3 to 6.

![Bounds](01_bounds.png)

Near the rim, between neighbouring anchors, every form loses area. Higher degree sharpens the
interior but barely touches those gaps; more anchors shrink them. So the number of anchors, not
the degree, looks like the bottleneck in these runs.

![Density](03_hemisphere_density.png)

## Reproduce

```bash
python3 scripts/memguard.py --max-gb 1.5 -- .venv/bin/python3 experiments/arithmetic_tensor_attack.py cyclotomic
python3 scripts/memguard.py --max-gb 1.5 -- .venv/bin/python3 experiments/arithmetic_tensor_attack.py schur 4 3 --budget 35 --cert 200
.venv/bin/python3 experiments/render_arithmetic_tensor.py
```

Budgets are wall-clock seconds, so the last digits can vary. For every form, the integral over the
round hemisphere equals the rim integral to about 2·10⁻⁶, which checks the signs and normalisation.
