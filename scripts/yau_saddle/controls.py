"""Controls: minimal tori that are immersed but not embedded. The bound fails for them, and the
same code has to find every violation.

Lawson's tau(m, k), m and k odd: (cos mx cos y, sin mx cos y, cos kx sin y, sin kx sin y). Its
metric is rho^2 dx^2 + dy^2 with rho^2 = m^2 cos^2 y + k^2 sin^2 y. Penskoi computed the number of
eigenvalues below 2 (arXiv:1009.0285, as quoted in later papers): 2 [sqrt(m^2 + k^2) / 2] + m + k - 1.
"""
from __future__ import annotations

import math

import numpy as np

from s3 import crossings, flat_areas, genus, laplace

PI = math.pi


def torus(m, k, n=72):
    """Triangle mesh of tau(m, k): the parameters live on R^2 / <(2 pi, 0), (pi, pi)>."""
    ny = n + n % 2
    nx = 2 * int(round(ny * math.sqrt((m * m + k * k) / 2)))
    x, y = 2 * PI * np.arange(nx) / nx, PI * np.arange(ny) / ny
    x, y = np.meshgrid(x, y, indexing='ij')
    X = np.stack([np.cos(m * x) * np.cos(y), np.sin(m * x) * np.cos(y), np.cos(k * x) * np.sin(y),
                  np.sin(k * x) * np.sin(y)], -1).reshape(-1, 4)

    def at(i, j):                                          # (x, y + pi) is the point (x + pi, y)
        return ((i + (j // ny) * (nx // 2)) % nx) * ny + j % ny
    i, j = (t.ravel() for t in np.meshgrid(np.arange(nx), np.arange(ny), indexing='ij'))
    a, b, c, d = at(i, j), at(i + 1, j), at(i + 1, j + 1), at(i, j + 1)
    e = (i + j) % 2 == 0
    F = np.concatenate([np.c_[a, b, c][e], np.c_[a, c, d][e], np.c_[a, b, d][~e],
                        np.c_[b, c, d][~e]])
    return X, F


def penskoi(m, k):
    return 2 * int(math.sqrt(m * m + k * k) / 2) + m + k - 1


def check(m, k, n=72):
    X, F = torus(m, k, n)
    s = laplace(X, F, max(14, penskoi(m, k) + 8))
    coord = s['coord'].mean()
    lam = s['lam'] * 2 / coord
    return dict(m=m, k=k, genus=genus(F), vertices=len(X), area=float(flat_areas(X, F).sum()),
                coord=float(coord), perp=float(s['perp']), violations=s['violations'],
                below_two=1 + s['violations'], penskoi=penskoi(m, k),
                lowest=[float(v) for v in lam[1:7]], crossings=crossings(X, F)), X, F, s
