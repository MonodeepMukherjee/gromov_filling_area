"""Constant calibrations: the best closed 2-form with constant coefficients on n anchors.

For the coordinates g_0, ..., g_{n-1} of ``whitney_calibration.py`` and an antisymmetric matrix K,

    sum_{i<j} K_ij dg_i ^ dg_j    has boundary flux  (pi/n)^2 * 2 d (n - d)  per unit K_ij, d = j-i,

and Holmes-Thompson comass (pi/4) max_{p,r in {-1,1}^n} p^T K r. By symmetry K_ij = kappa(j - i)
with kappa(d) = kappa(n - d), so the best bound is a linear program in floor(n/2) variables. Its
value c_n gives HT >= 4 pi c_n / n^2; n = 4 gives c_4 = 6, that is HT >= 3 pi / 2.

    .venv/bin/python3 scripts/finsler/constant_calibration.py 2 14
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from math import lcm, pi
from pathlib import Path

import highspy
import numba as nb
import numpy as np

OUT = Path(__file__).resolve().parents[2] / "results" / "finsler"


@nb.njit(cache=True, parallel=True)
def worst(K):
    """max_r ||K r||_1 over r in {-1, 1}^n with r_0 = 1: the best value and r of each block."""
    n, T = K.shape[0], 64
    top = 1 << (n - 1)
    chunk = (top + T - 1) // T
    val, arg = np.zeros(T, K.dtype), np.zeros(T, np.int64)
    for t in nb.prange(T):
        lo, hi = t * chunk, min(top, (t + 1) * chunk)
        if lo >= hi:
            continue
        r, y = np.ones(n, K.dtype), np.zeros(n, K.dtype)
        g = lo ^ (lo >> 1)
        for i in range(1, n):
            if (g >> (i - 1)) & 1:
                r[i] = -r[i]
        for i in range(n):
            for j in range(n):
                y[i] += K[i, j] * r[j]
        for c in range(lo, hi):
            if c > lo:
                b, q = 1, c
                while not q & 1:
                    q >>= 1
                    b += 1
                r[b] = -r[b]
                for i in range(n):
                    y[i] += 2 * r[b] * K[i, b]
            s = y[0] * 0
            for i in range(n):
                s += abs(y[i])
            if s > val[t]:
                val[t], arg[t] = s, ((c ^ (c >> 1)) << 1) | 1
    return val, arg


def matrix(n, x):
    K = np.zeros((n, n), x.dtype)
    for i in range(n):
        for j in range(i + 1, n):
            K[i, j] = x[min(j - i, n - j + i) - 1]
            K[j, i] = -K[i, j]
    return K


def flux(n):
    """Boundary flux of the unit kernel in each class, in units of (pi/n)^2."""
    o = np.zeros(n // 2, np.int64)
    for d in range(1, n):
        o[min(d, n - d) - 1] += (n - d) * 2 * d * (n - d)
    return o


def best_constant(n, tol=1e-9):
    """(c_n, K) with K scaled to max p^T K r = 1."""
    D, o = n // 2, flux(n)
    x = np.zeros(D)
    x[0] = 1 / n
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.addVars(D, np.full(D, -1.0), np.full(D, 1.0))
    h.changeColsCost(D, np.arange(D, dtype=np.int32), -o.astype(float))
    seen = set()
    for it in range(400):
        K = matrix(n, x)
        val, arg = worst(K)
        m, new = val.max(), 0
        if it and m <= 1 + tol:
            break
        for v, code in zip(val, arg):
            if v <= 1 + tol:
                continue
            r = np.array([1 if (int(code) >> i) & 1 else -1 for i in range(n)])
            p = np.where(K @ r >= 0, 1, -1)
            row = np.zeros(D)
            for i in range(n):
                for j in range(i + 1, n):
                    row[min(j - i, n - j + i) - 1] += p[i] * r[j] - p[j] * r[i]
            if tuple(row) not in seen:
                seen.add(tuple(row))
                h.addRow(-highspy.kHighsInf, 1.0, D, np.arange(D, dtype=np.int32), row)
                new += 1
        if not new:
            break
        h.run()
        x = np.array(h.getSolution().col_value)
    return float(o @ x) / m, matrix(n, x) / m


def certified(n):
    """(lower bound for c_n as an exact fraction, kernel): the bound uses integer arithmetic."""
    c, K = best_constant(n)
    x = [Fraction(float(K[0, d])).limit_denominator(400) for d in range(1, n // 2 + 1)]
    den = lcm(*(f.denominator for f in x))
    Ki = matrix(n, np.array([int(f * den) for f in x], np.int64))
    top = int(worst(Ki)[0].max())
    exact = Fraction(int(flux(n) @ Ki[0, 1:n // 2 + 1]), top)
    return c, exact, [str(f * den / top) for f in x]


def main():
    rows = []
    for n in range(int(sys.argv[1]), int(sys.argv[-1]) + 1):
        c, exact, kap = certified(n)
        rows.append({"n": n, "lp_value": c, "certified": str(exact), "kernel": kap,
                     "fraction_of_2pi": float(2 * exact / n**2)})
        print(f"n={n:2d}  c_n = {c:.9f}  certified {str(exact):>10s}  HT >= {4*pi*exact/n**2:.6f}"
              f" = {float(2*exact/n**2):.6f} * 2 pi", flush=True)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "constant_calibrations.json").write_text(json.dumps(rows, indent=1) + "\n")


if __name__ == "__main__":
    main()
