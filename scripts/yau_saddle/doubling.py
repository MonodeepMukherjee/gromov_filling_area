"""Two copies of a great sphere joined by catenoidal necks, and how close to minimal a surface can
be while violating Yau's bound.

The necks sit on a vertex orbit of a polyhedral group acting on the equator x4 = 0. Fixing the neck
radius tau and minimising area in the remaining directions gives a one-parameter family; the
minimal surface is the member whose waists need no force. The function x4 is odd in the reflection
x4 -> -x4 and has eigenvalue 2 on the minimal surface. Thinner necks push that eigenvalue below 2.
"""
from __future__ import annotations

import math

import numpy as np
from scipy.sparse.linalg import eigsh, splu

from coxeter import Disk, diagram, group, lattice, tetrahedron, walls
from s3 import _edges, area_gradient, lumped, mass, second_variation, stiffness, unit

PI = math.pi


def legendre_q1(t):
    return t * np.arctanh(np.clip(t, -1 + 1e-15, 1 - 1e-15)) - 1


def sites(name, j):
    """The orbit of vertex j on the sphere x4 = 0."""
    P = np.einsum('gij,j->gi', group(name), tetrahedron(name)[1][j])
    return P[np.unique(np.round(P @ [1, .37, .0713, .5], 6), return_index=True)[1]]


def _constant(P, v):
    """Constant term at v of the solution h of (Laplacian + 2) h = 0 on S^2 that behaves like
    -log(distance) at the points P, a set symmetric under the antipodal map."""
    c = P @ v
    return 1 - math.log(2) - legendre_q1(c[np.abs(c) < 1 - 1e-9]).sum() / 2


def predicted_neck(P, v):
    """Neck radius from matching catenoids to h: log(2 / tau) + constant = 0."""
    return 2 * math.exp(-_constant(P, v))


def start(name, j, tau, n=12):
    """The doubled sphere with catenoidal necks of radius tau, on polar grids around the necks."""
    M, V = diagram(name), tetrahedron(name)[1]
    k, l = [i for i in range(3) if i != j]
    P, A, B, C = sites(name, j), V[j], V[k], V[l]
    c = _constant(P, A)
    alpha = PI / M[k, l]
    e1 = unit(B - (B @ A) * A)
    e2 = unit(C - (C @ A) * A - (C @ e1) * e1)
    a = alpha * np.linspace(0, 1, n + 1)
    U = np.cos(a)[:, None] * e1 + np.sin(a)[:, None] * e2
    nu = unit(np.linalg.svd(np.stack([B, C, V[3]]))[2][3])
    nu = nu * np.sign(nu @ A)
    far = np.arctan2(nu @ A, -(U @ nu))                    # distance to the side BC
    top = np.arccosh(far / tau)
    m = max(8, int(round(top.mean() / (alpha / n))))
    d = tau * np.cosh(np.linspace(0, 1, m + 1)[:, None] * top)
    y = np.cos(d)[..., None] * A + np.sin(d)[..., None] * U
    reg = -legendre_q1(np.abs(y @ P.T)).sum(-1) / 2 - np.log(d) - c
    h = tau * (np.arccosh(np.maximum(d / tau, 1)) + reg * np.minimum((d / tau - 1) / 3, 1))
    X = np.cos(h)[..., None] * y + np.sin(h)[..., None] * V[3]
    X, shape = X[::-1].reshape(-1, 4), (m + 1, n + 1)      # the last row is the waist
    return Disk(name, X, lattice(m, n), walls((3, j), shape)), shape


def waist(disk, shape, j):
    """Mean radius of the neck."""
    return float(np.arccos(np.clip(disk.X[-shape[1]:] @ disk.V[j], -1, 1)).mean())


def fixed_neck(name, j, tau, n=12, disk=None):
    """Critical for area among surfaces with waist radius tau: (disk, shape, force)."""
    disk, shape = disk or start(name, j, tau, n)
    k = shape[1]

    def constraint(X, D):
        r = np.arccos(np.clip(X[-k:] @ disk.V[j], -1, 1))
        c = np.zeros(len(X))
        c[-k:] = -(D[-k:] @ disk.V[j]) / np.sin(r) / k
        return tau - r.mean(), c

    return disk, shape, disk.solve(constraint)[1]


def double(name, j, n=12):
    """The minimal surface in the family, by the secant method on the force: (disk, shape)."""
    v = tetrahedron(name)[1][j]
    x, step = math.log(predicted_neck(sites(name, j), v)), .05
    f = fixed_neck(name, j, math.exp(x), n)[2]
    for _ in range(15):
        disk, shape, g = fixed_neck(name, j, math.exp(x + step), n)
        x += step
        if abs(step) < 1e-5:
            disk.solve()
            return disk, shape
        step, f = float(np.clip(-g * step / (g - f), -.3, .3)), g
    raise FloatingPointError('no doubling found')


# ---------------------------------------------------------------- violating Yau's bound cheaply

def odd_mode(disk, shape):
    """Lowest eigenvalue on functions that are odd in x4, with its normalised eigenfunction."""
    n = shape[1]
    X, F = disk.X, disk.F
    L, M = stiffness(X, F)[:-n][:, :-n].tocsc(), mass(X, F)[:-n][:, :-n].tocsc()
    lam, u = eigsh(L, 1, M, sigma=0, which='LM', tol=1e-12, v0=np.ones(L.shape[0]))
    u = np.r_[u[:, 0], np.zeros(n)]
    return float(lam[0]), u * np.sign(u.sum())


def eigenvalue_gradient(X, F, lam, u):
    """Derivative of a simple Laplace eigenvalue with respect to the vertices, in R^4."""
    eu, ev, uu, vv, uv, A = _edges(X, F)
    p, q, s = u[F].T
    a, b = q - p, s - p
    E = (a * a * vv - 2 * a * b * uv + b * b * uu) / (4 * A)
    m = (p * p + q * q + s * s) / 4 + (p * q + q * s + s * p) / 12
    w = (-E / A - lam * m) / (4 * A)
    gu = ((2 * b * b / (4 * A) + w * vv)[:, None] * eu - (2 * a * b / (4 * A) + w * uv)[:, None]
          * ev)
    gv = ((2 * a * a / (4 * A) + w * uu)[:, None] * ev - (2 * a * b / (4 * A) + w * uv)[:, None]
          * eu)
    G = np.zeros_like(X)
    for k in range(4):
        G[:, k] = np.bincount(F.T.ravel(), np.concatenate([-gu[:, k] - gv[:, k], gu[:, k],
                                                           gv[:, k]]), len(X))
    return G


def weighted_area_gradient(X, F, w):
    eu, ev, uu, vv, uv, A = _edges(X, F)
    c = w / (4 * A)
    gu, gv = c[:, None] * (vv[:, None] * eu - uv[:, None] * ev), \
        c[:, None] * (uu[:, None] * ev - uv[:, None] * eu)
    G = np.zeros_like(X)
    for k in range(4):
        G[:, k] = np.bincount(F.T.ravel(), np.concatenate([-gu[:, k] - gv[:, k], gu[:, k],
                                                           gv[:, k]]), len(X))
    return G


def cheapest(disk, shape, target, order, iters=40, tol=1e-9):
    """Least |2H| in L^2 among symmetric surfaces whose odd eigenvalue equals target, by
    sequential quadratic programming from the given disk. Returns (|2H|, eigenvalue)."""
    last = math.inf
    for _ in range(iters):
        X, F = disk.X, disk.F
        D = disk.directions(X)
        G = area_gradient(X, F)[1]
        r, m = (G * D).sum(1), lumped(X, F)
        lam, u = odd_mode(disk, shape)
        g = (eigenvalue_gradient(X, F, lam, u) * D).sum(1)
        t = (weighted_area_gradient(X, F, ((r / m) ** 2)[F].mean(1)) * D).sum(1)
        S = splu(second_variation(X, F, D, G))
        p, q = S.solve(t / 2), S.solve(g)
        b = m * p - r
        mu = (q @ b - (target - lam)) / (q @ (m * q))
        d = S.solve(b - mu * m * q)
        size = (abs(d) / np.sqrt(m)).max()
        cost = math.sqrt(order * (r * r / m).sum())
        if size < tol or (size < 1e-5 and size > .3 * last):
            return cost, lam
        last = size
        disk.X = unit(X + min(1.0, .5 / size) * d[:, None] * D)
        if not np.isfinite(disk.X).all():
            break
    raise FloatingPointError(f'the search did not converge (step {size:.1e})')


def expected_price(P, v, target):
    """Matched asymptotics: |2H| = 2 sqrt(8 pi) tau* x exp(-x) with x = N (2 - L) / (4 L)."""
    x = len(P) * (2 - target) / (4 * target)
    return 2 * math.sqrt(8 * PI) * predicted_neck(P, v) * x * math.exp(-x)
