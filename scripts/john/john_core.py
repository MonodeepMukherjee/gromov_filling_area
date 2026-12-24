#!/usr/bin/env python3
"""John's theorem for surfaces in l-infinity: the exact area density and independent checks.

A linear map R^2 -> l-infinity^N has rows a_1, ..., a_N in R^2 and pulls the unit cube back to
    B = {v : |<a_i, v>| <= 1 for all i}.
Its John area density (the Riemannian density of the largest metric ellipse inside B) is
    J(a) = pi / |E_max(B)|  =  max { sqrt det(sum_i c_i a_i a_i^T) : c >= 0, sum c_i = 2 }.
Theorem (proof in visualizations/john/README.md): with x_ij = |a_i ^ a_j|,
    J(a) = max over triples {i, j, k} of D(x_ij, x_jk, x_ki),
where D(x, y, z) is the diameter of the smallest disc containing a triangle with sides x, y, z,
and D = max(x, y, z) if no such triangle exists.  No ellipse has to be computed.
"""
from __future__ import annotations

import itertools
import math

import numba as nb
import numpy as np
from scipy.optimize import minimize


@nb.njit(cache=True, fastmath=False)
def disc_diameter(x, y, z):
    """Diameter of the smallest disc containing a triangle with sides x, y, z >= 0.

    Equals the longest side unless the triangle is acute."""
    p, q, r = x * x, y * y, z * z
    if p >= q + r or q >= p + r or r >= p + q:
        return math.sqrt(max(p, q, r))
    # 16 K^2 factored for accuracy; circumdiameter = 2xyz / 4K
    k16 = (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)
    return 2.0 * x * y * z / math.sqrt(k16)


@nb.njit(cache=True)
def john_density(A):
    """J(a) for rows a_i of A (N x 2).  Returns value, contact triple (k = -1 for two contacts)
    and the weights c of John's decomposition."""
    n = A.shape[0]
    best, bi, bj, bk = 0.0, 0, 1 if n > 1 else 0, -1
    X = np.empty((n, n))
    for i in range(n):
        for j in range(n):
            X[i, j] = abs(A[i, 0] * A[j, 1] - A[i, 1] * A[j, 0])
    for i in range(n):
        for j in range(i + 1, n):
            if X[i, j] > best:
                best, bi, bj, bk = X[i, j], i, j, -1
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                p, q, r = X[i, j] ** 2, X[j, k] ** 2, X[k, i] ** 2
                if p < q + r and q < p + r and r < p + q:
                    d = disc_diameter(X[i, j], X[j, k], X[k, i])
                    if d > best * (1 + 1e-13):
                        best, bi, bj, bk = d, i, j, k
    c = np.zeros(3)
    if bk < 0:
        c[0] = c[1] = 1.0
    else:
        p, q, r = X[bi, bj] ** 2, X[bj, bk] ** 2, X[bk, bi] ** 2
        s = 2 * (p * q + q * r + r * p) - p * p - q * q - r * r
        c[0] = 2 * q * (p + r - q) / s
        c[1] = 2 * r * (p + q - r) / s
        c[2] = 2 * p * (q + r - p) / s
    return best, bi, bj, bk, c


@nb.njit(cache=True)
def _wedge2(A, i, j):
    return (A[i, 0] * A[j, 1] - A[i, 1] * A[j, 0]) ** 2


@nb.njit(cache=True)
def john_fast(A, w):
    """Same value as john_density, by exchange: while some row leaves the ellipse, re-solve on
    the current contacts plus that row.  The value increases, so this ends.  Weights go to w."""
    n = A.shape[0]
    S = np.array([0, -1, -1])
    m = 0.0
    for i in range(n):
        v = A[i, 0] ** 2 + A[i, 1] ** 2
        if v > m:
            m, S[0] = v, i
    J2 = 0.0
    for i in range(n):
        v = _wedge2(A, S[0], i)
        if v > J2:
            J2, S[1] = v, i
    w[0], w[1], w[2] = 1.0, 1.0, 0.0
    if J2 <= 1e-24 * m * m:                               # collinear rows: a degenerate map
        return 0.0, 0, 0, -1
    for _ in range(200):
        g00 = g01 = g11 = 0.0
        for t in range(3):
            if S[t] >= 0:
                a, b = A[S[t], 0], A[S[t], 1]
                g00 += w[t] * a * a
                g01 += w[t] * a * b
                g11 += w[t] * b * b
        det = g00 * g11 - g01 * g01
        if det <= 0:
            break
        far, k = 1 + 1e-12, -1
        for i in range(n):
            a, b = A[i, 0], A[i, 1]
            v = (g11 * a * a - 2 * g01 * a * b + g00 * b * b) / det
            if v > far:
                far, k = v, i
        if k < 0:
            break
        best, b1, b2, c0, c1, c2 = J2, -1, -1, 0.0, 0.0, 0.0
        for t in range(3):
            if S[t] < 0:
                continue
            p = _wedge2(A, k, S[t])
            if p > best:
                best, b1, b2, c0, c1, c2 = p, S[t], -1, 1.0, 1.0, 0.0
            for u in range(t + 1, 3):
                if S[u] < 0:
                    continue
                q, r = _wedge2(A, S[t], S[u]), _wedge2(A, S[u], k)
                if p < q + r and q < p + r and r < p + q:
                    s = 2 * (p * q + q * r + r * p) - p * p - q * q - r * r
                    v = 4 * p * q * r / s if s > 0 else 0.0
                    if v > best:
                        best, b1, b2 = v, S[t], S[u]
                        c0, c1, c2 = (2 * q * (p + r - q) / s, 2 * r * (p + q - r) / s,
                                      2 * p * (q + r - p) / s)
        if b1 < 0:
            break
        J2 = best
        S[0], S[1], S[2] = k, b1, b2
        w[0], w[1], w[2] = c0, c1, c2
    return math.sqrt(J2), S[0], S[1], S[2]


def john_matrix(A):
    """The John metric G = sum c_i a_i a_i^T, so that the John ellipse is {v^T G v <= 1}."""
    _, i, j, k, c = john_density(A)
    idx = [i, j] + ([k] if k >= 0 else [])
    return sum(c[m] * np.outer(A[t], A[t]) for m, t in enumerate(idx))


# --- independent checks -----------------------------------------------------------------------
def john_by_ellipse(A, starts=6, seed=0):
    """Largest ellipse {v^T P^-1 v <= 1} in B, by SLSQP: max det P, a_i^T P a_i <= 1."""
    A = np.asarray(A, float)
    rng = np.random.default_rng(seed)
    F = np.stack([A[:, 0] ** 2, 2 * A[:, 0] * A[:, 1], A[:, 1] ** 2], 1)
    best = 0.0
    for _ in range(starts):
        L = np.eye(2) + 0.3 * rng.normal(size=(2, 2))
        P = L @ L.T
        P /= max(np.einsum("ij,jk,ik->i", A, P, A)) * 1.01
        z0 = np.array([P[0, 0], P[0, 1], P[1, 1]])
        s = np.abs(z0).max()
        r = minimize(lambda w: -math.log(max(w[0] * w[2] - w[1] ** 2, 1e-300)), z0 / s,
                     jac=lambda w: -np.array([w[2], -2 * w[1], w[0]])
                     / max(w[0] * w[2] - w[1] ** 2, 1e-300),
                     constraints=[{"type": "ineq", "fun": lambda w: 1 - s * F @ w,
                                   "jac": lambda w: -s * F}],
                     method="SLSQP", options={"maxiter": 500, "ftol": 1e-15})
        w = s * r.x
        w = w / max(1.0, (F @ w).max())
        best = max(best, w[0] * w[2] - w[1] ** 2)
    return 1 / math.sqrt(best)


def polygon_area(A):
    """Areas of B = {|a_i v| <= 1} and of its polar B0 = conv{+-a_i}."""
    from scipy.spatial import ConvexHull
    P = np.vstack([A, -A])
    h = ConvexHull(P)
    V = P[h.vertices]
    polar = h.volume
    m = len(V)
    W = np.array([np.linalg.solve(np.array([V[i], V[(i + 1) % m]]), np.ones(2))
                  for i in range(m)])
    x, y = W.T
    return 0.5 * abs(np.dot(x, np.roll(y, -1)) - np.dot(y, np.roll(x, -1))), polar, W


def densities(A):
    """John, Busemann-Hausdorff and Holmes-Thompson densities of the map with rows A."""
    b, polar, _ = polygon_area(A)
    return john_density(np.asarray(A, float))[0], math.pi / b, polar / math.pi


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    worst = 0.0
    kinds = {2: 0, 3: 0}
    for t in range(400):
        n = int(rng.integers(2, 9))
        A = rng.normal(size=(n, 2))
        v, i, j, k, c = john_density(A)
        idx = [i, j] + ([k] if k >= 0 else [])
        kinds[len(idx)] += 1
        G = sum(c[m] * np.outer(A[s], A[s]) for m, s in enumerate(idx))
        Q = np.einsum("ij,jk,ik->i", A, np.linalg.inv(G), A)
        assert abs(c.sum() - 2) < 1e-10 and c.min() >= -1e-12          # trace condition
        assert Q.max() < 1 + 1e-8 and np.allclose(Q[idx], 1, atol=1e-8)  # inside, with contact
        assert abs(math.sqrt(np.linalg.det(G)) - v) < 1e-9 * v
        w = np.empty(3)
        assert abs(john_fast(A, w)[0] / v - 1) < 1e-10 and abs(w.sum() - 2) < 1e-10
        worst = max(worst, abs(john_by_ellipse(A) / v - 1))
    print(f"400 random maps: contacts {kinds}, largest relative gap to the ellipse solver "
          f"{worst:.1e}")
    assert worst < 1e-5
