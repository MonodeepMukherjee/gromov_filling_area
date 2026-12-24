#!/usr/bin/env python3
"""Exact check of the stored solutions of Züst's program.

1. Round the weights down to multiples of 2^-40 and work with integers from here on.
2. Find the largest box sum S.  Up to --full boxes this is a plain enumeration of every box from its
   definition: no symmetry, no pruning, no code shared with program.py.  Beyond that, the branch
   and bound search of program.py runs on the integers.
3. The weights divided by S are feasible, so  A_n >= objective / S  is an exact rational number, and
   Area >= (pi/n)^2 A_n.  The printed decimal is rounded down.

    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/zust_lp/verify.py
"""
from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction

import numba as nb
import numpy as np

import program as P

BITS = 40
PI_LOW = Fraction(31415926535897932, 10 ** 16)


@nb.njit(cache=True, parallel=True)
def enumerate_all(F, n, m):
    """Largest sum and number of boxes, over all cell sequences with cyclic steps of at most m."""
    N = n * m
    best, count = np.zeros(N, np.int64), np.zeros(N, np.int64)
    for c0 in nb.prange(N):
        c = np.zeros(n, np.int64)
        c[0] = c0
        d = 1
        c[1] = max(0, c0 - m) - 1
        while d >= 1:
            c[d] += 1
            if c[d] >= N or c[d] > c[d - 1] + m:
                d -= 1
                continue
            if d < n - 1:
                d += 1
                c[d] = max(0, c[d - 1] - m) - 1
                continue
            if abs(N - 1 - c0 - c[d]) > m:
                continue
            s = 0
            for i in range(n):
                for j in range(i + 1, n):
                    s += F[j - i, c[i], c[j]]
            count[c0] += 1
            if s > best[c0]:
                best[c0] = s
    return best.max(), count.sum()


def check(n, m, full):
    var, w4 = P.orbits(n, m)
    x = np.load(P.path(n, m).with_suffix(".npz"))["x"]
    X = np.floor(np.clip(x, 0, None) * 2 ** BITS).astype(np.int64)
    F = np.where(var >= 0, X[np.maximum(var, 0)], 0)
    boxes = ((2 * m + 1) ** n - 1) // 2
    if boxes <= full:
        S, count = enumerate_all(F, n, m)
        assert count == boxes, (count, boxes)
        how = "every box"
    else:
        S = P.scan(F, F.max((1, 2)), n, m, P.prefixes(n, m), np.int64(0.9 * 2 ** BITS))[0].max()
        how = "branch and bound"
    A = Fraction(sum(int(a) * int(b) for a, b in zip(w4, X)), 4 * m * m * int(S))
    v = (PI_LOW / n) ** 2 * A
    return dict(n=n, m=m, method=how, boxes=boxes, A=float(A), A_over_n2=float(A) / n ** 2,
                bound=math.floor(v * 10 ** 6) / 10 ** 6, share=float(v) / (2 * math.pi),
                slack=float(1 - Fraction(int(S), 2 ** BITS)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--full", type=float, default=1.5e8)
    ap.add_argument("--only", nargs=2, type=int)
    a = ap.parse_args()
    nb.set_num_threads(2)
    f = P.OUT / "verified.json"
    rows = {(r["n"], r["m"]): r for r in (json.loads(f.read_text()) if f.exists() else [])}
    for p in sorted(P.OUT.glob("n*_m*.json")):
        d = json.loads(p.read_text())
        k = d["n"], d["m"]
        if k in rows or (a.only and list(k) != a.only):
            continue
        rows[k] = check(*k, a.full)
        print(rows[k], flush=True)
        f.write_text(json.dumps([rows[q] for q in sorted(rows)], indent=1) + "\n")


if __name__ == "__main__":
    main()
