"""The arithmetic model case and the two-adic obstruction -> results/tate_shafarevich/arithmetic.json.

1. Selmer's cubic 3x^3 + 4y^3 + 5z^3 = 0: a Hensel certificate for a p-adic point for every
   p < 200, and a search for integer points.  (For p > 5 local points exist by Hasse-Weil; that
   there is no rational point is Selmer's theorem of 1951, not this search.)
2. In which Heisenberg groups over Z/n is the commutator of the generators a square?
"""
import json
import os

import numpy as np


def primes(n):
    return [p for p in range(2, n) if all(p % q for q in range(2, int(p ** .5) + 1))]


def valuation(n, p):
    v = 0
    while n % p == 0:
        n //= p; v += 1
    return v


def local_point(p, e=3):
    """(x, y, z) with v(F) > 2 v(dF/dt) in one variable t, others fixed: lifts to Z_p."""
    c = (3, 4, 5)
    q = p ** e if p < 7 else p
    for x, y, z in ((x, y, z) for x in range(q) for y in range(q) for z in (1, 0)):
        F = 3 * x ** 3 + 4 * y ** 3 + 5 * z ** 3
        if F % p or not (x % p or y % p or z % p):
            continue
        for t, w in zip(c, (x, y, z)):
            d = 3 * t * w * w
            if d and (F == 0 or valuation(F, p) > 2 * valuation(d, p)):
                return [x, y, z]
    return None


def projective_points(p):
    x = np.arange(p, dtype=np.int64)
    cube = x ** 3 % p
    A = (3 * cube[:, None] + 4 * cube[None]) % p
    n = 0
    for z in range(p):
        n += int((A == (-5 * int(cube[z])) % p).sum())
    return (n - 1) // (p - 1)


def integer_search(B):
    """All primitive solutions with |x|, |y| <= B, using exact integer cube roots."""
    r = np.arange(-B, B + 1, dtype=np.int64)
    V = -(3 * r[:, None] ** 3 + 4 * r[None] ** 3)
    Z = np.rint(np.cbrt(V / 5)).astype(np.int64)
    hit = np.argwhere(5 * Z ** 3 == V)
    return [[int(r[i]), int(r[j]), int(Z[i, j])] for i, j in hit if r[i] or r[j]]


def heisenberg_is_square(n):
    """Is (0, 0, 1) = (x, y, z)^2 = (2x, 2y, 2z + xy) in the Heisenberg group over Z/n?"""
    x = np.arange(n)
    h = x[2 * x % n == 0]
    return bool(any((2 * x + a * b - 1).__mod__(n).min() == 0 for a in h for b in h))


if __name__ == "__main__":
    ps = primes(200)
    loc = {p: local_point(p) for p in ps}
    assert all(loc.values())
    out = dict(primes=ps, local_points=[loc[p] for p in ps],
               counts=[projective_points(p) for p in ps], search_bound=2000,
               integer_solutions=integer_search(2000),
               heisenberg={n: heisenberg_is_square(n) for n in range(2, 65)})
    assert all(sq == (n % 4 != 0) for n, sq in out["heisenberg"].items())
    os.makedirs("results/tate_shafarevich", exist_ok=True)
    json.dump(out, open("results/tate_shafarevich/arithmetic.json", "w"))
    print({p: loc[p] for p in ps[:8]}, out["counts"][:12], out["integer_solutions"])
