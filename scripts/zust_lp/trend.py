#!/usr/bin/env python3
"""Tables and extrapolation for Züst's program from results/zust_lp/verified.json.

For a fixed mesh 1/m the bound behaves like L - b/n.  One physical limit L must serve all meshes,
because the grid step pi/(n m) tends to 0 as n grows for every m.  Fits per mesh and several
windows give the spread quoted in the README; it is an estimate, not a proved error bar.
"""
from __future__ import annotations

import json
import math

import numpy as np

from program import OUT


def rows():
    return {(r["n"], r["m"]): r for r in json.loads((OUT / "verified.json").read_text())}


def series(R, m, odd=False):
    p = sorted((n, r["bound"]) for (n, k), r in R.items() if k == m and n % 2 == odd)
    return np.array([a for a, _ in p]), np.array([b for _, b in p])


def limits(R):
    """Limit estimates: straight lines in 1/n through the last points, per mesh, even n only."""
    out = []
    for m in (1, 2, 3, 4):
        n, v = series(R, m)
        for k in (3, 4):
            if len(n) >= k and n[-1] * m >= 24:
                b, a = np.polyfit(1 / n[-k:], v[-k:], 1)
                out.append(dict(mesh=m, points=n[-k:].tolist(), limit=float(a), slope=float(-b),
                                worst=float(np.abs(np.polyval([b, a], 1 / n[-k:]) - v[-k:]).max())))
    return out


def fine(R, n):
    """Best verified value for this n and the finest mesh used."""
    q = [r for (k, _), r in R.items() if k == n]
    return max(q, key=lambda r: r["bound"]), max(r["m"] for r in q)


if __name__ == "__main__":
    R = rows()
    D = json.loads((OUT / "discs.json").read_text())
    print("| n | best bound | mesh | share of 2pi | cheapest disc | hemisphere mass |")
    for n in sorted({k for k, _ in R}):
        b, _ = fine(R, n)
        d = D.get("disc", {}).get(str(n))
        print(f"| {n} | {b['bound']:.5f} | 1/{b['m']} | {100*b['share']:.2f}% | "
              f"{'%.4f' % d['mass'] if d else '-'} | {D['hemisphere'][str(n)]:.4f} |")
    L = limits(R)
    for r in L:
        print(r)
    v = [r["limit"] for r in L]
    print(f"limit estimates {min(v):.3f} to {max(v):.3f};  2 pi = {2*math.pi:.3f}")
    (OUT / "trend.json").write_text(json.dumps(L, indent=1) + "\n")
