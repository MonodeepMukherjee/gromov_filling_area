#!/usr/bin/env python3
"""Worst collar for cut-and-cap surgery, by linear programming, against the exact constant.

A collar of modulus m is [-X, X] x (circle of length 2 pi) with X = pi m. If f(t) is the squared
length of the level circle at t, the cut (a, b) costs f(a) + f(b) - int_a^b f (units 1/(2 pi)).
Minimise int f subject to every cut costing at least 1. Theory: exp(X) - 1 (handle),
and exp(2X) - 1 for a throat, where only one side is capped.
"""
import json
import pathlib

import numpy as np
from scipy.optimize import linprog

OUT = pathlib.Path(__file__).resolve().parents[2] / "results/throats/collar_profile.json"


def cells(n, h):
    """Exact integrals of piecewise-linear f: C[k] is the row for int from node 0 to node k."""
    C = np.zeros((n + 1, n + 1))
    for k in range(n):
        C[k + 1] = C[k]
        C[k + 1, k] += h / 2
        C[k + 1, k + 1] += h / 2
    return C


def solve(X, one_sided, n=100):
    """Return the minimal integral and the optimal nodal values."""
    length = 2 * X
    C = cells(n, length / n)
    eye = np.eye(n + 1)
    if one_sided:
        rows = [C[b] - eye[b] for b in range(n + 1)]
    else:
        rows = [C[b] - C[a] - eye[a] - eye[b] for a in range(n + 1) for b in range(a, n + 1)]
    res = linprog(C[n], A_ub=np.array(rows), b_ub=-np.ones(len(rows)), method="highs")
    assert res.status == 0, res.message
    return res.fun, res.x


def main():
    out = []
    for m in (0.1, 0.2, 0.4, 0.6, 0.8, 1.0):
        X = np.pi * m
        two, f = solve(X, False)
        one, _ = solve(X, True)
        out.append(dict(modulus=m, handle_lp=two, handle_exact=float(np.expm1(X)),
                        throat_lp=one, throat_exact=float(np.expm1(2 * X)),
                        profile=[float(v) for v in f]))
        print(f"m={m:.1f} handle {two:.5f} vs {np.expm1(X):.5f} | "
              f"throat {one:.4f} vs {np.expm1(2 * X):.4f}")
    OUT.write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
