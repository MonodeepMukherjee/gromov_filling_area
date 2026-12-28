# The Bolza surface attacks the filling bound: a round hole at its Weierstrass centre

**Outcome.** No counterexample. Gromov's conjecture stays open. The Bolza surface (genus 2) is
the first genus where the handle term of the [punctured Klein quartic study](../klein_quartic/README.md)
can be checked in a second, very different surface. Here the centre of the octagon is a
**Weierstrass point**, so the first handle mode has an exact constant. The result is a bracket:

| Hole at the Bolza centre | Lower bound (first-mode handle inequality) | Upper bound (exact round-hole metric) |
| :-- | :-: | :-: |
| r ≥ 0.3954 | **above 1 (hemisphere)**, so no filling below 2π | — |
| r = 0.40 | 1.004 | 11.37 |
| r = 0.60 | 1.23 | **5.20** |
| r = 1.00 | 2.27 | 12.87 |

Costs are in hemisphere units: area ÷ 2π, so the hemisphere costs 1 and a counterexample would cost below 1.

![Bound ladder](01_bound_ladder.png)

## What was computed

1. **The model.** The regular hyperbolic octagon (interior angle π/4, area 4π) with side *s*
   glued to side *s + 4* by hyperbolic isometries. Its genus is 2, and its systole
   2 arccosh(1 + √2) = 3.05714 matches the known value of the Bolza surface.
   The same polygon with other gluings gives the sphere (genus 0) and the torus (genus 1);
   the four one-vertex genus-2 gluings were enumerated up to dihedral symmetry.
2. **The conformal map.** The hyperbolic wedge, with corners 0, A, B, is conformal to the flat
   regular octagon (circumradius 1). The map is checked by the Cauchy–Riemann defect (2·10⁻⁹),
   and it sends hyperbolic sides to straight segments to 10⁻¹⁵.
3. **The centre is a Weierstrass point.** Rotation by one side is an automorphism of order 8 of
   the gluing, and it fixes the centre. Only the holomorphic form dz/√A is non-zero there at first
   order. Here A = 2√2 is the flat area, and dz = (flat coordinate) is holomorphic because the side
   pairings are translations. The second form vanishes to second order (eigenvalue ζ³), so it
   enters only the third mode.
4. **The constant.** With flat coordinate z, λ = dz/dw(0) = 1.403669 for the hyperbolic-disc
   coordinate w, so B = λ²/A = 0.696602. This agrees to 10⁻⁶ with the closed form
   4/(N κ²) = 0.6966019648 from the Bolza curve y² = x⁵ − x, computed independently.
5. **Lower bound (first mode).** Using the inequality of
   [`handle_cost.py`](../../scripts/klein_quartic/handle_cost.py),
   Area ≥ 14ζ(3)/π + (32/π) x₁/(1 − x₁), with x₁ = π B tanh²(r/2) = 2.18844 tanh²(r/2). The
   higher modes are non-negative and dropped. A sub-2π filling needs x₁ < 0.0834, so every hole with
   **r ≥ 0.3954 is excluded**.
6. **Upper bound (exact metric).** The hyperbolic octagon with a round hole of radius r at a point p,
   rescaled so that no shortcut joins two rim points. Its cost is (3 − cosh r)/λ², using the exact
   shortcut formula of [`round_hole.py`](../../scripts/klein_quartic/round_hole.py) with the octagon
   deck group.
7. **Position scan.** Best round hole at 401 points of one eighth of the octagon.

![Cost over positions](02_cost_over_positions.png)

![The Bolza octagon](03_bolza_octagon.png)

## Results

- The cheapest round-hole metric found anywhere in the scan costs **4.32** hemispheres, at a point
  0.42 from the centre with hole radius 0.61. The centre itself costs 4.96.
- So every round-hole metric on the Bolza surface that we tried costs more than four times the
  hemisphere. The sphere and torus gluings of the same polygon are controls, not test cases.
- The handle bound alone cannot exclude small holes (r < 0.395), where its value is 0.86–1.0.
  A small hole at the centre costs a lot in the upper bound, so the gap there is open.

## Status of each claim

| Claim | Status |
| :-- | :-- |
| Gluings, genus, Bolza systole | computed; systole matches 2 arccosh(1 + √2) to 10⁻⁹ |
| Wedge map, Cauchy–Riemann check | numerical, 10⁻⁹ |
| Weierstrass centre, B = 0.696602 | two independent routes agree to 10⁻⁶ |
| Lower bound r ≥ 0.3954 excluded | **proof on paper**, the Klein section's handle inequality; not in Lean |
| Upper bound 4.32 | exact formula, one explicit metric each. Shortcuts from the exact graph of the orbit, not from a finer mesh |
| Holes at other positions, lower bounds | not computed: needs the second form's coefficient c₂ at each point, which is outside this study |
| Full Klein-style optimisation (cutting planes) on the octagon | not done |

Not covered: non-round holes, the uneven rim (the marking study in the Klein section was for
14-gons), and metrics outside the hyperbolic class. Every handle bound uses the same hypothesis as
the Klein section: the rim is a uniform isometric circle and shortest paths exist.

## Reproduce

```bash
.venv/bin/python3 scripts/bolza/octagon.py          # gluings, conformal map checks
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/bolza/bolza_attack.py
.venv/bin/python3 scripts/bolza/fig_bolza.py        # figures
.venv/bin/python3 -m pytest tests/test_bolza.py     # 4 fast checks
```

Data: [`results/bolza/bolza_attack.json`](../../results/bolza/bolza_attack.json).
Scripts: [`scripts/bolza`](../../scripts/bolza). Depends on [`scripts/klein_quartic`](../../scripts/klein_quartic).
