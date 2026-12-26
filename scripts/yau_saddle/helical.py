"""Helical towers: minimal surfaces isotopic to {Re w(w^(k-1) - R z^p) = 0} for odd k and any p.

For large p such a surface looks like k great spheres through the circle w = 0, joined there by a
singly periodic tower with p periods. Lawson's surfaces {Re(w^k - R z^m) = 0} have the same limit,
but here a helicoid runs along the axis, the genus is kp - k + 1, and there is no mirror symmetry.

The circle w = 0 lies in the surface, and so do 2kp quarter circles that start on it. They cut the
surface into 2kp minimal disks. With a(t) = (e^{it/p}, 0), P = (0, i), Q = (0, i e^{-id}), d = pi/k,
one of them spans the geodesic hexagon P, a(0), a(d), Q, a(pi + d), a(pi). It is found by Plateau
iteration and Newton's method; half-turns about the sides of the hexagon generate the rest.
"""
from __future__ import annotations

import math

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu
from scipy.spatial import cKDTree

from coxeter import closure
from hopf import half_turn
from levelset import merge
from s3 import (area_gradient, flat_areas, lumped, mass, normals, second_variation, stiffness,
                unit)

PI = math.pi


def place(w, t, p):
    """Tower coordinates (w in C, height t with period 2 pi) to S^3; lengths shrink by 1/p."""
    r = np.abs(w) / p
    z, w = np.cos(r) * np.exp(1j * t / p), np.sin(r) * np.exp(1j * np.angle(w))
    return np.stack([z.real, z.imag, w.real, w.imag], -1)


def ribbon(a, b):
    """Triangles between two rows of vertices; b has as many edges as a, or half as many. All
    diagonals run the same way: with alternating ones the vertex normals oscillate."""
    if len(a) == len(b):
        return np.concatenate([np.stack([a[:-1], a[1:], b[:-1]], 1),
                               np.stack([a[1:], b[1:], b[:-1]], 1)])
    return np.concatenate([np.stack([a[:-1:2], a[1::2], b[:-1]], 1),
                           np.stack([a[1::2], b[1:], b[:-1]], 1),
                           np.stack([a[1::2], a[2::2], b[1:]], 1)])


def patch(k, p, n=16, width=2.1):
    """Mesh of the hexagon, made of one half and its image under the half-turn that swaps P and Q.
    Returns the vertices, the faces and which vertices are free."""
    d, L, s = PI / k, p * PI / 2, PI / n
    na = max(1, round(n / (2 * k + 2)))                    # edges on half a short side
    u, side = np.linspace(0, 1, n - 2 * na + 1), np.linspace(0, d / 2, na + 1)
    # the first row runs up the axis, across the opening of the helicoid, and up the axis again
    dist = np.r_[0 * side, min(width, .7 * L) * np.sin(PI * u[1:-1]), 0 * side]
    t = np.r_[side, d / 2 + PI * u[1:-1], PI + side[::-1]]
    turn = np.r_[side, np.full(n - 2 * na - 1, d / 2), side[::-1]]
    rows, r, far = [np.arange(n + 1)], 2.5, min(3.0, .8 * L)
    X, fixed, F = [place(1j * dist * np.exp(-1j * turn), t, p)], [dist == 0], []
    steps = max(4, int(round(r / s * math.asinh(L / r))))
    count, m = n + 1, n
    for rho in r * np.sinh(np.linspace(0, math.asinh(L / r), steps + 1)[1:-1]):
        step = s * math.sqrt(1 + (rho / r) ** 2)
        if rho > 8 and m % 2 == 0 and m > 4 and step > 3 * PI * math.cos(rho / p) / m:
            m //= 2                                        # the wing is flat: fewer columns
        j, b = np.linspace(0, n, m + 1).round().astype(int), min(1, rho / far)
        R = np.hypot(rho, dist[j] * (1 - rho / L))
        X.append(place(1j * R * np.exp(-1j * turn[j] * (1 - b)), (1 - b) * t[j] + b * PI * j / n, p))
        fixed.append((j == 0) | (j == n))
        rows.append(count + np.arange(m + 1))
        F.append(ribbon(rows[-2], rows[-1]))
        count += m + 1
    X.append([[0, 0, 0, 1.0]])
    fixed.append([True])
    F.append(np.stack([rows[-1][:-1], rows[-1][1:], np.full(m, count)], 1))
    X, F, fixed = np.concatenate(X), np.concatenate(F), np.concatenate(fixed)
    for q in (0, 1):                                       # the ends of a row lie on two sides
        ends = np.array([r[-q] for r in rows[1:]])
        X[ends] = place(1j * r_of(X[ends], p), q * PI, p)
    B, N = swap(k, p), len(X)
    Y, F = merge(np.concatenate([X, X @ B.T]), np.concatenate([F, F + N]),
                 np.r_[np.arange(n + 1), N + np.arange(n + 1)], 1e-9)
    free = np.ones(len(Y), bool)
    free[cKDTree(Y).query(np.concatenate([X[fixed], X[fixed] @ B.T]))[1]] = False
    return Y, F, free


def r_of(X, p):
    return p * np.arctan2(np.hypot(X[:, 2], X[:, 3]), np.hypot(X[:, 0], X[:, 1]))


def swap(k, p):
    """The half-turn (z, w) -> (e^{i(pi + d)/p} conj z, e^{i(pi - d)} conj w), d = pi/k."""
    out = np.zeros((4, 4))
    for i, a in ((0, (PI + PI / k) / p), (2, PI - PI / k)):
        c, s = math.cos(a), math.sin(a)
        out[i:i + 2, i:i + 2] = [[c, s], [s, -c]]
    return out


def plateau(X, F, free, sweeps=200, tol=1e-12):
    """The minimal disk with the given boundary: repeated solution of L X = 2 M X until the mean
    curvature is small, then Newton's method, which moves vertices only along the normal."""
    I, B = np.flatnonzero(free), np.flatnonzero(~free)

    def curvature(X):
        D = normals(X, F)
        G = area_gradient(X, F)[1]
        r, w = (G * D).sum(1)[I], lumped(X, F)[I]
        return math.sqrt((r * r / w).sum()), r, w, D, G

    for _ in range(sweeps):
        if curvature(X)[0] < .02:
            break
        L, M = stiffness(X, F).tocsr(), mass(X, F).tocsr()
        X = X.copy()
        X[I] = unit(splu(L[I][:, I].tocsc()).solve((2 * M @ X)[I] - L[I][:, B] @ X[B]))
    E = np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]])
    A = coo_matrix((np.ones(2 * len(E)), (np.r_[E[:, 0], E[:, 1]], np.r_[E[:, 1], E[:, 0]])),
                   shape=(len(X),) * 2).tocsr().sign()
    A = A.multiply(1 / A.sum(1)).tocsr()
    for even in range(7):                                  # even out the mesh between the solutions
        res = math.inf
        for _ in range(30):
            old, (res, r, w, D, G) = res, curvature(X)
            if res < (tol if even == 6 else 1e-4) or (res < 1e-7 and res > .3 * old):
                break
            d = -splu(second_variation(X, F, D, G)[I][:, I].tocsc()).solve(r)
            X = X.copy()
            X[I] = unit(X[I] + min(1, .2 * math.sqrt(w.max()) / abs(d).max()) * d[:, None] * D[I])
        for _ in range(0 if even == 6 else 40):
            D, v = normals(X, F), A @ X - X
            v -= (v * D).sum(1)[:, None] * D
            X = X.copy()
            X[I] = unit(X[I] + .6 * v[I])
    if res > 1e-7:
        raise ArithmeticError(f'the disk did not converge ({res:.1e})')
    return X, res


def assemble(X, F, k, p):
    """All 2kp images of the disk, welded into the closed surface."""
    d = PI / k
    a = lambda t: place(np.zeros(1), np.array([t]), p)[0]
    P, Q = np.array([0, 0, 0, 1.0]), np.array([0, 0, math.sin(d), math.cos(d)])
    S = np.zeros((5, 5, 5))
    S[:, 4, 4] = -1                                        # a half-turn about a side swaps the sides
    for i, (x, y) in enumerate(((P, a(0)), (P, a(PI)), (Q, a(d)), (Q, a(PI + d)), (a(0), a(d)))):
        S[i, :4, :4] = half_turn(np.array([x, y]))
    G = closure(S)
    c = X[len(X) // 3] + .37 * X[len(X) // 5]              # a point that only the identity and the
    c = c + swap(k, p) @ c                                 # swap of the hexagon leave in place
    first = np.unique(np.round((G[:, :4, :4] @ c) @ [1, .377, .0713, .5931], 9),
                      return_index=True)[1]
    G = G[first]
    assert len(G) == 2 * k * p, f'{len(G)} pieces instead of {2 * k * p}'
    n = len(X)
    Y = np.einsum('gij,vj->gvi', G[:, :4, :4], X).reshape(-1, 4)
    T = np.repeat(F[None], len(G), 0) + n * np.arange(len(G))[:, None, None]
    flip = G[:, 4, 4] < 0
    T[flip] = T[flip][:, :, ::-1]
    E = np.sort(np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]), 1)
    E, m = np.unique(E, axis=0, return_counts=True)
    rim = np.unique(E[m == 1])
    return merge(Y, T.reshape(-1, 3), (rim + n * np.arange(len(G))[:, None]).ravel())


def surface(k, p, n=16):
    X, F, free = patch(k, p, n)
    X, res = plateau(X, F, free)
    Y, T = assemble(X, F, k, p)
    return Y, T, dict(k=k, p=p, pieces=2 * k * p, residual=res, waist=float(
        r_of(X[free], p)[np.abs(X[free] @ swap(k, p).T - X[free]).sum(1).argmin()]))
