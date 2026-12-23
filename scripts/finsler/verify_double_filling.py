"""Independent exact check of the 41-square surface that fills C_14 twice.

Checks, in integers and without the solver's code, that the 41 squares of
``results/finsler/double_filling_n7.json``

* have genuine hull edges as sides (heights differ by exactly 1 at all 14 points),
* have total boundary equal to twice the cycle C_14,
* glue to a topological disk with a single rim of length 28,

so that f_Q(7) <= 41/2 < 21. Vertices of the hull are at distance max |f - g| or more from each
other, and C_14 sits in it isometrically: the surface has no shortcuts.

    python3 scripts/finsler/verify_double_filling.py
"""

from __future__ import annotations

import json
from collections import Counter, defaultdict
from pathlib import Path

RES = Path(__file__).resolve().parents[2] / "results" / "finsler"


def heights(n, code):
    s = [1 if (code >> i) & 1 else -1 for i in range(n)]
    f = [(n - sum(s)) // 2]
    for t in s:
        f.append(f[-1] + t)
    assert f[n] == n - f[0]
    return tuple(f[:n] + [n - x for x in f[:n]])


def check(n, wraps, squares):
    dist = lambda a, b: min((a - b) % (2 * n), (b - a) % (2 * n))  # noqa: E731
    F = [[heights(n, c) for c in q] for q in squares]
    for q in F:
        assert all(abs(x - y) == 1 for i in range(4) for x, y in zip(q[i], q[(i + 1) % 4]))
        assert all(v[a] + v[b] >= dist(a, b) for v in q for a in range(2*n) for b in range(2*n))
    cyc = [tuple(dist(k, p) for p in range(2 * n)) for k in range(2 * n)]
    bd = Counter()
    for q in F:
        for a, b in zip(q, q[1:] + q[:1]):
            bd[a, b] += 1
            bd[b, a] -= 1
    bd = {e: c for e, c in bd.items() if c}
    want = {}
    for a, b in zip(cyc, cyc[1:] + cyc[:1]):
        want[a, b], want[b, a] = wraps, -wraps
    assert bd in (want, {e: -c for e, c in want.items()}), "boundary is not a multiple of the cycle"
    # glue cancelling sides and compute the topology
    side, par = defaultdict(list), {(i, j): (i, j) for i in range(len(F)) for j in range(4)}

    def find(x):
        while par[x] != x:
            x = par[x]
        return x

    for i, q in enumerate(F):
        for j in range(4):
            side[frozenset((q[j], q[(j + 1) % 4]))].append((i, j))
    free, glued, face = [], 0, list(range(len(F)))

    def comp(i):
        while face[i] != i:
            i = face[i]
        return i

    for ends in side.values():
        assert len(ends) == 2, "an edge of this surface lies on two squares"
        (i, j), (k, m) = ends
        if F[i][j] == F[k][(m + 1) % 4]:
            glued += 1
            par[find((i, j))] = find((k, (m + 1) % 4))
            par[find((i, (j + 1) % 4))] = find((k, m))
            face[comp(i)] = comp(k)
        else:
            free += ends
    V, E = len({find(x) for x in par}), glued + len(free)
    nxt = {find((i, j)): find((i, (j + 1) % 4)) for i, j in free}
    assert len(nxt) == len(free)
    rims, left = [], set(nxt)
    while left:
        a, length = next(iter(left)), 0
        while a in left:
            left.remove(a)
            a, length = nxt[a], length + 1
        rims.append(length)
    pieces = len({comp(i) for i in range(len(F))})
    return {"squares": len(F), "wraps": wraps, "euler_characteristic": V - E + len(F),
            "rims": rims, "components": pieces}


def main():
    rec = json.loads((RES / "double_filling_n7.json").read_text())
    out = check(rec["n"], rec["wraps"], rec["squares"])
    assert out["squares"] == 41 and out["rims"] == [28] and out["components"] == 1
    assert out["euler_characteristic"] == 1
    print("41 squares, a topological disk, boundary = 2 x C_14, no shortcuts: OK")
    print(f"f_Q(7) <= 41/2 = {41/2} < 21 = 7*6/2")


if __name__ == "__main__":
    main()
