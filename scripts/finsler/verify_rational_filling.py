"""Independent exact check of the certificates written by ``rational_filling.py``.

Shares no code with the solver. Vertices are rebuilt as integer height functions, adjacency is
tested from the definition, the dihedral group acts on height functions, and all arithmetic is in
integers.

    .venv/bin/python3 scripts/finsler/verify_rational_filling.py 2 10
"""

from __future__ import annotations

import json
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path

RES = Path(__file__).resolve().parents[2] / "results" / "finsler"


def height(n, code):
    s = [1 if (code >> i) & 1 else -1 for i in range(n)]
    f = [(n - sum(s)) // 2]
    for t in s[:-1]:
        f.append(f[-1] + t)
    return tuple(f)


def turn(n, f):
    """Rotate the cycle by one step: g(p) = f(p + 1)."""
    return f[1:] + (n - f[0],)


def flip(n, f):
    """Reflect the cycle: g(p) = f(-p)."""
    return (f[0],) + tuple(n - f[n - p] for p in range(1, n))


def adjacent(f, g):
    return all(abs(a - b) == 1 for a, b in zip(f, g))


def cycle(n):
    d = lambda k, p: min((k - p) % (2 * n), (p - k) % (2 * n))  # noqa: E731
    return [tuple(d(k, p) for p in range(n)) for k in range(2 * n)]


def group(n, f, g):
    """The 4n images of the directed edge (f, g), with the orientation character."""
    for chi in (1, -1):
        for _ in range(2 * n):
            yield f, g, chi
            f, g = turn(n, f), turn(n, g)
        f, g = flip(n, f), flip(n, g)


def check_dual(n, dual):
    """Exact flux bound: an equivariant antisymmetric edge function, flux <= 1 on every square."""
    vals = [Fraction(v) for _, _, v in dual]
    den = lcm(1, *(v.denominator for v in vals))
    al = {}
    for (u, v, _), x in zip(dual, vals):
        f, g = height(n, u), height(n, v)
        assert adjacent(f, g)
        for a, b, chi in group(n, f, g):
            for key, w in (((a, b), chi * int(x * den)), ((b, a), -chi * int(x * den))):
                assert al.setdefault(key, w) == w, "not equivariant"
    nb = defaultdict(list)
    for (a, b), w in al.items():
        nb[a].append((b, w))
    # edges with value 0 are omitted from the certificate, but they are sides of squares too
    verts = [height(n, c) for c in range(1 << n)]
    full = {}
    for f in verts:
        full[f] = [(g, al.get((f, g), 0)) for g in neighbours(n, f)]
    assert sum(map(len, full.values())) == 3**n - 1
    worst, seen = 0, set()
    for f in verts:
        if f in seen:
            continue
        g = f
        for _ in range(2):
            for _ in range(2 * n):
                seen.add(g)
                g = turn(n, g)
            g = flip(n, g)
        hi, lo = {}, {}
        for m, a in full[f]:
            for v, b in full[m]:
                q = a + b
                if q > hi.get(v, -1 << 60):
                    hi[v] = q
                if q < lo.get(v, 1 << 60):
                    lo[v] = q
        worst = max(worst, max(hi[v] - lo[v] for v in hi))
    assert worst <= den, f"flux {Fraction(worst, den)} > 1"
    B = cycle(n)
    return Fraction(sum(al.get((a, b), 0) for a, b in zip(B, B[1:] + B[:1])), den)


def neighbours(n, f):
    """All vertices differing from f by exactly 1 everywhere."""
    s = [b - a for a, b in zip(f, f[1:] + (n - f[0],))]
    out = []
    # e = (g - f)(p) = +-1 for all p; g has unit steps iff e changes only where s allows it
    for e0 in (1, -1):
        stack = [(e0, (f[0] + e0,))]
        for p in range(n):
            nxt = []
            for e, g in stack:
                for e2 in (e, -e):
                    step = s[p] + e2 - e
                    if abs(step) != 1:
                        continue
                    if p < n - 1:
                        nxt.append((e2, g + (f[p + 1] + e2,)))
                    elif e2 == -e0:  # g(n) = n - g(0) forces e(n) = -e(0)
                        nxt.append((e2, g))
            stack = nxt
        out += [g for _, g in stack]
    return out


def check_primal(n, primal):
    """Exact chain: weights >= 0 on genuine squares, boundary equal to the cycle."""
    tot, bd = Fraction(0), defaultdict(Fraction)
    for w, *codes in primal:
        w, q = Fraction(w), [height(n, c) for c in codes]
        assert w > 0 and all(adjacent(q[i], q[(i + 1) % 4]) for i in range(4))
        tot += w
        # symmetrise: average of the 4n images, each with its orientation character
        for i in range(4):
            for a, b, chi in group(n, q[i], q[(i + 1) % 4]):
                bd[(a, b)] += w * chi
                bd[(b, a)] -= w * chi
    B = cycle(n)
    for a, b in zip(B, B[1:] + B[:1]):
        bd[(a, b)] -= 4 * n
        bd[(b, a)] += 4 * n
    assert not any(bd.values()), "boundary is not the cycle"
    return tot


def main():
    stored = sorted(int(p.stem.rsplit("_n", 1)[1]) for p in RES.glob("rational_filling_n*.json"))
    lo, hi = (int(sys.argv[1]), int(sys.argv[-1])) if sys.argv[1:] else (stored[0], stored[-1])
    for n in range(lo, hi + 1):
        path = RES / f"rational_filling_n{n}.json"
        rec = json.loads(path.read_text())
        lower = check_dual(n, rec["dual"]) if rec["dual"] is not None else None
        upper = check_primal(n, rec["primal"]) if rec["primal"] is not None else None
        assert str(lower) == str(rec["exact_lower"]) and str(upper) == str(rec["exact_upper"])
        ok = lower is not None and lower == upper
        print(f"n={n:2d}  {'f_Q = ' + str(lower) if ok else f'{lower} <= f_Q <= {upper}'}"
              f"  (n(n-1)/2 = {n*(n-1)//2})  exact certificates OK", flush=True)


if __name__ == "__main__":
    main()
