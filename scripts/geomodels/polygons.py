"""Closed surfaces from one constant-curvature regular 2k-gon with paired sides.

A side pairing is (i, j, rev).  Points of the glued boundary are nodes; inside the convex
polygon the distance between boundary points is the geodesic chord, so the graph metric is
exact up to the boundary sampling.  Every chord preserves the orientation sheet, passing to
the partner copy of a boundary point flips it iff rev.
"""
import math

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra

PI = math.pi


def pairings(k):
    """All side pairings of a 2k-gon up to dihedral symmetry, as sorted tuples."""
    seen, out = set(), []

    def rec(free, cur):
        if not free:
            yield tuple(cur)
            return
        i = free[0]
        for j in free[1:]:
            rest = [x for x in free if x not in (i, j)]
            for r in (False, True):
                yield from rec(rest, cur + [(i, j, r)])
    n = 2 * k
    for p in rec(list(range(n)), []):
        if p in seen:
            continue
        out.append(p)
        for s in range(n):
            for d in (1, -1):
                seen.add(tuple(sorted((*sorted(((d * i + s) % n, (d * j + s) % n)), r)
                                      for i, j, r in p)))
    return out


def corners(k, pairing):
    n = 2 * k
    par = list(range(n))

    def find(a):
        while par[a] != a:
            a = par[a]
        return a
    for i, j, rev in pairing:
        q = (j, (j + 1) % n) if rev else ((j + 1) % n, j)
        for a, b in zip((i, (i + 1) % n), q):
            par[find(a)] = find(b)
    return len({find(a) for a in range(n)})


def chi(k, pairing):
    return corners(k, pairing) - k + 1


def boundary(k, R, K, m):
    """m equally spaced points on every side, both corners included (cone points matter); returns pairwise distances, area.

    K in {0, 1, -1} is the curvature, R the circumradius (K = 1: R <= pi/2)."""
    n = 2 * k
    a = 2 * PI * np.arange(n) / n
    if K == 0:
        C = R * np.stack([np.cos(a), np.sin(a)], 1)
        t = np.linspace(0, 1, m)
        P = np.concatenate([C[i] + t[:, None] * (C[(i + 1) % n] - C[i]) for i in range(n)])
        D = np.linalg.norm(P[:, None] - P[None], axis=2)
        area = .5 * n * R * R * math.sin(2 * PI / n)
        return D, area, P
    s, c = (math.sin, math.cos) if K > 0 else (math.sinh, math.cosh)
    C = np.stack([s(R) * np.cos(a), s(R) * np.sin(a), np.full(n, c(R))], 1)
    J = np.array([K, K, 1.])
    acs = (lambda x: np.arccos(np.clip(x, -1, 1))) if K > 0 else \
        (lambda x: np.arccosh(np.maximum(x, 1)))
    ell = float(acs((C[0] * J) @ C[1]))
    t = np.linspace(0, 1, m) * ell
    P = np.concatenate([(C[i] * np.array([s(ell - u) for u in t])[:, None]
                         + C[(i + 1) % n] * np.array([s(u) for u in t])[:, None]) / s(ell)
                        for i in range(n)])
    D = acs((P * J) @ P.T)
    # Gauss-Bonnet through the interior angle
    half = math.atan2(1, c(R) * math.tan(PI / n))      # base angle of the central triangle
    ang = 2 * half
    area = K * (2 * PI - n * (PI - ang))
    return D, area, P


def rev_systole(k, pairing, D, m):
    """Shortest orientation-reversing loop through the glued boundary."""
    n = 2 * k * m
    q, flip = np.empty(n, int), np.zeros(n, bool)
    for i, j, rev in pairing:
        a = i * m + np.arange(m)
        b = j * m + (np.arange(m) if rev else m - 1 - np.arange(m))
        q[a], q[b] = b, a
        flip[a] = flip[b] = rev
    eps = 1e-9
    W = np.zeros((2 * n, 2 * n))
    W[:n, :n] = W[n:, n:] = D + eps * (1 - np.eye(n))
    x = np.arange(n)
    for s in (0, 1):
        W[x + s * n, q + np.where(flip, 1 - s, s) * n] = eps
    np.fill_diagonal(W, 0)
    src = np.unique(np.minimum(x, q))
    d = dijkstra(csr_matrix(W), indices=src)[np.arange(len(src)), src + n]
    return float(d.min()), int(src[np.argmin(d)])


def cover_graph(k, pairing, R, K, m, rings=5):
    """Orientation-cover graph including interior points; node x on sheet 1 is x + half."""
    n = 2 * k * m
    D, _, P = boundary(k, R, K, m)
    if K == 0:
        X = np.concatenate([P] + [P[::3] * f for f in np.linspace(.15, .85, rings)])
        D = np.linalg.norm(X[:, None] - X[None], axis=2)
    else:
        s = np.sqrt(P[:, 0] ** 2 + P[:, 1] ** 2)
        r = np.arctan2(s, P[:, 2]) if K > 0 else np.arcsinh(s)
        sn, cs = (np.sin, np.cos) if K > 0 else (np.sinh, np.cosh)
        X = [P]
        for f in np.linspace(.15, .85, rings):
            q = r[::3] * f
            X.append(np.stack([P[::3, 0] / s[::3] * sn(q), P[::3, 1] / s[::3] * sn(q), cs(q)], 1))
        X = np.concatenate(X)
        G = (X * np.array([K, K, 1.])) @ X.T
        D = np.arccos(np.clip(G, -1, 1)) if K > 0 else np.arccosh(np.maximum(G, 1))
    N = len(X)
    eps = 1e-9
    W = np.zeros((2 * N, 2 * N))
    W[:N, :N] = W[N:, N:] = D + eps * (1 - np.eye(N))
    for i, j, rev in pairing:
        a = i * m + np.arange(m)
        b = j * m + (np.arange(m) if rev else m - 1 - np.arange(m))
        for s in (0, 1):
            t = 1 - s if rev else s
            W[a + s * N, b + t * N] = W[b + t * N, a + s * N] = eps
    np.fill_diagonal(W, 0)
    return csr_matrix(W), N
