"""How much of the round hemisphere does a calibration see?

At a point x of the unit hemisphere the calibration ``omega = d(alpha)`` gives

    efficiency(x) = (G^* omega)(x) / (largest comass)  in [-1, 1],

where ``G = (d(x, x_0), ..., d(x, x_{n-1}))`` and the comass bound is (pi/4) max ||K_t||. By Stokes
the average over the hemisphere is exactly 2 L / n^2, the fraction of 2 pi that the certificate
proves. Computing the average pointwise is therefore an end-to-end test of the certificate, of the
triangulation and of the formula for d(alpha).

    .venv/bin/python3 scripts/finsler/hemisphere.py results/finsler/whitney_n7_k1.txt.gz
"""

from __future__ import annotations

import sys
from pathlib import Path

import numba as nb
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_whitney import Certificate, largest_cut_norm  # noqa: E402


@nb.njit(parallel=True, cache=True)
def _density(X, anchors, start, sign, order, nbr, val):
    M, n = order.shape
    out = np.zeros(M)
    pw = np.ones(n, np.int64)
    for i in range(1, n):
        pw[i] = 3 * pw[i - 1]
    for q in nb.prange(M):
        dig, v = np.zeros(n + 1, np.int64), np.zeros(n + 1, np.int64)
        v[0] = start[q]
        bad = v[0] < 0
        for i in range(n):
            if bad:
                break
            p = order[q, i]
            dig[i + 1] = dig[i] + (1 if sign[q, p] > 0 else 2) * pw[p]
            v[i + 1] = nbr[v[0], dig[i + 1]]
            bad = v[i + 1] < 0
        if bad:  # rounding on the boundary of the polytope
            out[q] = np.nan
            continue
        a = np.zeros((n + 1, n + 1))
        for i in range(n + 1):
            for j in range(i + 1, n + 1):
                a[i, j] = val[v[i], dig[j] - dig[i]]
        g = np.zeros((n, 3))
        for p in range(n):
            c = X[q, 0] * anchors[p, 0] + X[q, 1] * anchors[p, 1] + X[q, 2] * anchors[p, 2]
            s = np.sqrt(max(1 - c * c, 1e-30))
            for t in range(3):
                g[p, t] = -(anchors[p, t] - c * X[q, t]) / s
        tot = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                mid = a[i + 1, j] if i + 1 < j else 0.0
                w = 2 * (a[i + 1, j + 1] - a[i, j + 1] - mid + a[i, j])
                e, f = order[q, i], order[q, j]
                w *= sign[q, e] * sign[q, f]
                A, B = g[e], g[f]
                tot += w * (X[q, 0] * (A[1] * B[2] - A[2] * B[1])
                            + X[q, 1] * (A[2] * B[0] - A[0] * B[2])
                            + X[q, 2] * (A[0] * B[1] - A[1] * B[0]))
        out[q] = tot
    return out


def efficiency(cert, X):
    """Efficiency at the unit vectors X (rows, z >= 0). NaN where rounding leaves the polytope."""
    n, k = cert.n, cert.k
    th = np.pi * np.arange(n) / n
    anchors = np.column_stack([np.cos(th), np.sin(th), 0 * th])
    F = np.arccos(np.clip(X @ anchors.T, -1, 1)) * n * k / np.pi
    par = (k * np.arange(n)) % 2
    v0 = 2 * np.round((F - par) / 2).astype(np.int64) + par
    t = F - v0
    sign = np.where(t >= 0, 1, -1)
    order = np.argsort(-np.abs(t), axis=1)
    if not hasattr(cert, "top"):
        cert.top = int(largest_cut_norm(cert.starts(), cert.nbr, cert.val, n)[0])
    out = _density(X, anchors, cert.idx(v0), sign, order, cert.nbr, cert.val)
    return out / (np.pi / 4 * cert.top)


def sphere_grid(m):
    """Points of the hemisphere with equal area weights: midpoints in height and in angle."""
    z = (np.arange(m) + 0.5) / m
    ph = 2 * np.pi * (np.arange(4 * m) + 0.5) / (4 * m) + 1e-4
    Z, P = np.meshgrid(z, ph, indexing="ij")
    r = np.sqrt(1 - Z**2)
    return np.stack([r * np.cos(P), r * np.sin(P), Z], -1).reshape(-1, 3)


def main():
    for f in sys.argv[1:]:
        cert = Certificate(Path(f))
        e = efficiency(cert, sphere_grid(500))
        L = cert.flux() / (cert.k**2 * cert.top)
        print(f"n={cert.n} k={cert.k}: mean efficiency {np.nanmean(e):+.5f}, certificate 2L/n^2 = "
              f"{2*L/cert.n**2:.5f}, range [{np.nanmin(e):.3f}, {np.nanmax(e):.3f}], "
              f"skipped {np.isnan(e).mean():.1e}", flush=True)


if __name__ == "__main__":
    main()
