"""Lawson surfaces xi(m-1, k-1) for arbitrarily large m, and how close they come to Yau's bound.

As m grows, xi(m-1, k-1) looks like k great spheres through a common circle C, with a
Scherk-Karcher saddle tower of 2k wings along C. On the union of the spheres 2k - 1 eigenvalues are
exactly 2. Two of them stay at 2 (coordinate functions); the others move by O(1/m), and the
direction in which they move decides whether Yau's bound survives.

The disk in the fundamental tetrahedron starts from the Weierstrass data of the tower,
g = zeta^(k-1), dh = i zeta^(k-1) / (zeta^2k - 1) d zeta, on a grid that is conformal near C.
"""
from __future__ import annotations

import math

import numpy as np
from scipy.sparse.linalg import eigsh

from coxeter import Disk, lattice, tetrahedron
from levelset import merge
from s3 import mass, stiffness, unit

PI = math.pi


def tower(k, omega):
    """Saddle tower with 2k wings and vertical half-period pi/2k: the piece around one wing, for
    omega in the half strip Re >= 0, |Im| <= pi/2."""
    z = np.tanh(omega / 2) ** (1 / k)
    w = np.exp(1j * PI * np.arange(2 * k) / k)
    # log(1 - zeta) without cancellation or underflow far out on the wing
    far = omega.real > 30
    e = np.exp(-np.where(far, 1, omega))
    near = np.log(-np.expm1((np.log1p(-e) - np.log1p(e)) / k))
    logs = [np.where(far, math.log(2 / k) - omega, near)] + [np.log(1 - z / v) for v in w[1:]]
    I = [sum(v ** (p + 1) * g for v, g in zip(w, logs)) / (2 * k) for p in (0, 2 * k - 2, k - 1)]
    return (.5j * (I[0] - I[1])).real, (-.5 * (I[0] + I[1])).real, (1j * I[2]).real


def fine_at_zero(s, p, s0=.9):
    """s -> s^p near 0, joined smoothly to a line of slope 1. The disk has a corner of angle pi/k
    where the half strip has a straight side, so its grid must be finer there."""
    return np.where(s < s0, s ** p / (p * s0 ** (p - 1)), s - s0 * (1 - 1 / p))


def rows(m, k, n):
    """Row positions u: spacing pi/n near C, growing until the step in the radius r = u/m is
    1.5/n."""
    s, h, end = [0.0], PI / n, m * PI / 2
    while s[-1] < end + 2:
        s.append(s[-1] + min(h * (1 + max(0.0, s[-1] - PI) / 3), 1.5 * m / n))
    u = fine_at_zero(np.array(s), min(k, 3))
    u = u[: np.searchsorted(u, end) + 1]
    return u * end / u[-1]


def lawson(m, k, n=16):
    """The disk of xi(m-1, k-1) in the tetrahedron of I_m x I_k."""
    n += n % 2
    name = f'I{m}x{k}'
    V = tetrahedron(name)[1]
    e1, f1 = V[0], V[2]
    e2, f2 = unit(V[1] - (V[1] @ e1) * e1), unit(V[3] - (V[3] @ f1) * f1)
    q = np.linspace(-PI / 2, PI / 2, n + 1)
    u, v = rows(m, k, n), np.sign(q) * fine_at_zero(abs(q), min(k, 3))
    v *= PI / 2 / v[-1]
    om = u[:, None] + 1j * v[None]
    om[0, n // 2] = 1e-14
    x, y, z = tower(k, om)
    # far out the wing is y = (u + const) / 2k; let r run from the tower to pi/2 at the last row
    r = np.hypot(x, y) * 2 * k / m
    r = r * PI / 2 / r[-1].mean()
    phi = PI / (2 * k) + np.arctan2(x, y)
    t = PI / (2 * m) + z * 2 * k / m
    phi[0, : n // 2], phi[0, n // 2:] = (0, PI / k) if x[0, 0] < 0 else (PI / k, 0)
    lo, hi = (0, PI / m) if z[-1, 0] < 0 else (PI / m, 0)
    t[:, 0], t[:, -1] = lo, hi
    r[0, n // 2] = 0
    X = (np.cos(r) * np.cos(t))[..., None] * e1 + (np.cos(r) * np.sin(t))[..., None] * e2 \
        + (np.sin(r) * np.cos(phi))[..., None] * f1 + (np.sin(r) * np.sin(phi))[..., None] * f2
    X = X[:-1].reshape(-1, 4)
    X = np.r_[X, [math.cos(PI / 2 / k) * f1 + math.sin(PI / 2 / k) * f2]]
    F = np.minimum(lattice(len(u) - 1, n), len(X) - 1)     # the last row is one point, on C'
    F = F[(F[:, 0] != F[:, 1]) & (F[:, 1] != F[:, 2]) & (F[:, 2] != F[:, 0])]
    return Disk(name, X, F, np.abs(X @ tetrahedron(name)[0].T) < 1e-12)


def ring(d, k):
    """The images of the disk under the 2k elements that fix C, glued: vertices, faces."""
    R = d.R
    S = [np.eye(4) - 2 * np.outer(R[i], R[i]) for i in (2, 3)]
    G = [np.eye(4)]
    for i in range(2 * k - 1):
        G.append(G[-1] @ S[i % 2])
    n = len(d.X)
    Y = np.concatenate([d.X @ g.T for g in G])
    F = np.concatenate([(d.F if i % 2 == 0 else d.F[:, ::-1]) + i * n for i in range(2 * k)])
    side = d.walls[:, 2] | d.walls[:, 3]
    return merge(Y, F, np.flatnonzero(np.tile(side, 2 * k)), 1e-9)


def margin(m, k, n=16):
    """Lowest eigenvalue on functions orthogonal to 1 and the coordinates, among those invariant
    under the group I_m, rescaled so that the coordinates have eigenvalue exactly 2."""
    d = lawson(m, k, n)
    d.solve(iters=200)
    if k == 2:                                             # split by parity in the two mirrors
        L, M = stiffness(d.X, d.F), mass(d.X, d.F)

        def low(zero):
            I = np.flatnonzero(~zero)
            return eigsh(L[I][:, I].tocsc(), 1, M[I][:, I].tocsc(), sigma=.5, tol=1e-12)[0][0]
        coord = .5 * (low(d.walls[:, 2]) + low(d.walls[:, 3]))
        return 2 * low(d.walls[:, 2] | d.walls[:, 3]) / coord, coord, d
    Y, F = ring(d, k)
    L, M = stiffness(Y, F), mass(Y, F)
    lam = np.sort(eigsh(L, 6, M, sigma=1.5, tol=1e-12)[0])
    lam = lam[lam > 1]
    coord = lam[:2].mean()
    return 2 * lam[2] / coord, coord, d


def predicted_margin(m, k):
    """My matched-asymptotics formula: 2 + 3 (S_2 - S_1) / m, where
    S_j = sum over d = 1 .. 2k-1 of cos(pi j d / k) log(2 sin(pi d / 2k)). For k = 2 it is
    2 + 3 log(2) / m."""
    d = np.arange(1, 2 * k)
    S = [(np.cos(PI * j * d / k) * np.log(2 * np.sin(PI * d / (2 * k)))).sum() for j in (1, 2)]
    return 2 + 3 * (S[1] - S[0]) / m
