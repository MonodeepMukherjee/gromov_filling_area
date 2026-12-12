"""Cyclic symmetry reduction for genus-g fillings, g = 0..10.

A filling M of genus g with one boundary circle (length 2 pi) carrying an isometric Z_n action
that rotates the boundary freely has a quotient orbifold Q = M / Z_n of genus h with one
boundary circle of length 2 pi / n and r cone points of orders m_i | n. Riemann-Hurwitz:

    2g - 1 = n (2h - 1 + r) - sum_i n / m_i.

Realizability (Z_n abelian): there must be c_i in Z_n of exact order m_i whose sum d (the
boundary monodromy, up to sign) has order n, so the boundary lifts to ONE circle.

For each g this enumerates every admissible signature (n; h; m_1..m_r), the largest n, and the
symmetric lower bound Area(M) >= n * (2 pi / n)^2 / (2 pi) = 2 pi / n that one obtains IF the
quotient obeys the genus-0 bound L^2 / (2 pi) (an assumption: it is not known for orbifolds
with cone points). The point of the table: the reduction loses a factor n, so symmetry alone
can never certify 2 pi for n >= 2. This is a closed-form enumeration, a few MB of RAM.

Usage: python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
           scripts/cyclic_symmetric_fillings.py
"""

from __future__ import annotations

import itertools
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "benchmarks" / "cyclic_symmetric_fillings.json"
G_MAX = 10


def divisors(n: int) -> list[int]:
    return [d for d in range(2, n + 1) if n % d == 0]


def realizable(n: int, ms: tuple[int, ...]) -> bool:
    """Exist c_i of exact order m_i in Z_n with gcd(sum c_i, n) = 1."""
    choices = []
    for m in ms:
        step = n // m
        choices.append([step * u for u in range(1, m) if math.gcd(u, m) == 1])
    if not ms:
        return n == 1
    reach = {0}
    for ch in choices:  # reachable sums mod n, so r large stays cheap
        reach = {(x + c) % n for x in reach for c in ch}
    return any(math.gcd(x, n) == 1 for x in reach)


def signatures(g: int) -> list[dict]:
    out = []
    # n (2h-1+r) - sum n/m_i = 2g-1 forces n <= 4g+2 (Wiman-type bound, checked below).
    for n in range(2, max(4 * g + 4, 13)):  # genus 0: every n, shown to 12
        for h in range(0, g + 1):
            for r in range(0, 2 * g + 3):
                for ms in itertools.combinations_with_replacement(divisors(n), r):
                    if n * (2 * h - 1 + r) - sum(n // m for m in ms) != 2 * g - 1:
                        continue
                    if not realizable(n, ms):
                        continue
                    out.append({"n": n, "h": h, "cones": list(ms),
                                "lift_bound_over_2pi": 1.0 / n})
    return out


def main() -> None:
    rows = []
    for g in range(G_MAX + 1):
        sig = signatures(g)
        nmax = max((s["n"] for s in sig), default=1)
        assert nmax <= 4 * g + 2 or g == 0, (g, nmax)
        rows.append({"g": g, "num_signatures": len(sig), "n_max": nmax,
                     "hyperelliptic": any(s["n"] == 2 and s["h"] == 0 for s in sig),
                     "best_lift_bound_over_2pi": max((s["lift_bound_over_2pi"]
                                                      for s in sig), default=None),
                     "signatures": sig})
        print(f"g={g:2d}  signatures={len(sig):4d}  n_max={nmax:3d}  "
              f"(4g+2={4 * g + 2})  best symmetric lift bound = 2pi * "
              f"{rows[-1]['best_lift_bound_over_2pi']}")
    OUT.write_text(json.dumps(rows, indent=1))
    print(f"wrote {OUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
