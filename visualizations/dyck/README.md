# Dyck's genus 3 surface: round holes at the order-8 point

**Outcome.** No counterexample. Gromov's conjecture stays open. The attack gives an **upper
bound** only: the cheapest round-hole metric found costs **3.60 hemispheres** (hemisphere = 1, so a
counterexample would cost below 1). The lower bound is not computed; the reason is below.

![Cost by radius](01_dyck_cost_by_radius.png)

## The surface

Dyck's surface is the Fermat quartic X⁴ + Y⁴ + Z⁴ = 0, genus 3, area 8π in the hyperbolic metric.
It is H²/Γ where Γ is the kernel of a surjection Δ(2,3,8) → G, with |G| = 96 the projective
automorphism group of the Fermat quartic (diagonal matrices diag(i^a, i^b, 1) extended by the
permutations of the coordinates).

- The generators x, y, z of orders 2, 3, 8 with xyz = 1 map to elements of G of the same orders
  that generate all of G. Every elliptic element of Δ is conjugate to a power of x, y or z, so
  Γ is torsion-free. The Riemann–Hurwitz count gives genus 3.
- The Fermat quartic is the unique genus 3 curve with 96 automorphisms, so this Γ is Dyck's.
- The deck group is enumerated by breadth-first search over Δ-words within hyperbolic radius 7.6.
  Checks: the torsion-free test (every non-trivial element has |trace| ≥ 6.83 > 2), and the count
  of Γ-points within radius 6 is 56 against the area prediction (cosh 6 − 1)/4 ≈ 50.
- Shortest closed geodesic found: length 3.7978.

## What was computed

1. **Upper bound, centre.** A round hole of hyperbolic radius r at the order-8 point (the origin,
   fixed by z), rescaled so no shortcut joins two rim points. Cost (2g − 1 − cosh r)/λ² with g = 3,
   using the exact shortcut formula of [`round_hole.py`](../../scripts/klein_quartic/round_hole.py)
   with the Dyck deck group. Minimum over r ≈ 3.67 on a coarse grid, 3.599 at r = 0.880.
2. **Position scan.** The best hole over 301 points in the hyperbolic disc of radius 0.6 around the
   order-8 point. Its minimum is at the centre itself, at cost 3.599. **This scan does not cover the
   whole surface**; it only samples a neighbourhood of one point.

## Why there is no lower bound yet

The first-mode handle inequality (the Klein section, `handle_cost.py`) needs
x₁ = π B s², where B is the Bergman density at the centre in the hyperbolic disc coordinate.
Bolza's B came from an explicit form dz on a flat octagon. Dyck's surface has no translation
structure, so B needs the uniformising map of the Fermat quartic, which I have not built. Without
it the bracket is one-sided: 3.6 ≥ cost ≥ (unknown).

## Status

| Claim | Status |
| :-- | :-- |
| Group |G| = 96, generators of orders 2, 3, 8, xyz = 1 | computed, tested |
| Γ torsion-free, genus 3, Weyl count | computed, tested |
| Round-hole cost 3.60 at the order-8 point | exact formula, one metric per radius |
| Best position is the order-8 point (within the scanned disc) | numerical, sampled |
| Lower bound / exclusion radius | **not computed** (needs the Fermat uniformisation) |
| Full surface position scan | not done: only the disc of radius 0.6 |

## Reproduce

```bash
.venv/bin/python3 scripts/dyck/dyck_group.py       # group and generators
.venv/bin/python3 scripts/dyck/dyck_deck.py 4      # deck group and checks
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/dyck/dyck_attack.py
.venv/bin/python3 scripts/dyck/fig_dyck.py
.venv/bin/python3 -m pytest tests/test_dyck.py     # 4 checks
```

Data: [`results/dyck/dyck_attack.json`](../../results/dyck/dyck_attack.json).
