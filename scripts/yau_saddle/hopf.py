"""The seven polyhedral Hopf surfaces: minimal surfaces isotopic to {Re f = 0} for Klein's forms f.

f vanishes on the N Hopf circles over one vertex orbit of the (2,3,3), (2,3,4) or (2,3,5) triangle
group of S^2, N = 4, 6, 8, 12, 12, 20, 30. Over one triangle the surface is a graph with three
horizontal great circle arcs in its boundary; the fourth side runs along the Hopf circle over the
root. If the triangle group turns S^2 by pi around the root, the surface contains that circle. If
not (N = 4, 8, 20 and the icosahedral 12), the fourth side is free, and a half-turn about a
horizontal axis through its midpoint glues it to itself. Half-turns generate the whole surface, of
genus (N - 1)^2, and no symmetry reverses the orientation of S^3. These are the genera of the seven
surfaces of Bai, Wang and Wang (arXiv:1804.05421).
"""
from __future__ import annotations

import math

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu

from coxeter import closure, lattice, rim, tetrahedron
from levelset import merge
from s3 import area_gradient, flat_areas, lumped, normals, second_variation, unit
from vortex import homogeneous

PI = math.pi
NAMES = {('A3xA1', 0): 'tetrahedron', ('B3xA1', 2): 'octahedron', ('B3xA1', 0): 'cube',
         ('B3xA1', 1): 'cuboctahedron', ('H3xA1', 2): 'icosahedron',
         ('H3xA1', 0): 'dodecahedron', ('H3xA1', 1): 'icosidodecahedron'}


def triangle(name):
    """Vertices of the fundamental triangle on S^2 and the reflection group, as 3x3 matrices."""
    R, V = tetrahedron(name)
    B = np.linalg.svd(np.eye(4) - np.outer(V[3], V[3]))[0][:, :3]
    T, N = V[:3] @ B, R[:3] @ B
    S = np.eye(3) - 2 * N[:, :, None] * N[:, None, :]
    return T, closure(S)


def lift(y):
    """A point of S^3 over y in S^2 for the Hopf map (z, w) -> (2 conj(z) w, |z|^2 - |w|^2)."""
    a = np.sqrt((1 + y[..., 2]) / 2)
    return a + 0j, (y[..., 0] + 1j * y[..., 1]) / (2 * a)


def rotate(z, w, t):
    e = np.exp(1j * t)
    return np.stack([(e * z).real, (e * z).imag, (e * w).real, (e * w).imag], -1)


def half_turn(P):
    """Rotation by pi about the great circle through the points P."""
    u = np.linalg.svd(P, full_matrices=False)[2][:2]
    return 2 * u.T @ u - np.eye(4)


def patch(name, j, n=10):
    """Starting patch over one triangle, from the level set, with its four half-turns."""
    T, W = triangle(name)
    q = np.linalg.qr(np.random.default_rng(5).normal(size=(3, 3)))[0]
    q[0] *= np.sign(np.linalg.det(q))
    T, W = T @ q.T, q @ W @ q.T                            # avoid the pole of the section
    A, (B, C) = T[j], [T[i] for i in range(3) if i != j]
    roots = np.einsum('gij,j->gi', W, A)
    roots = roots[np.unique(np.round(roots @ [1, .377, .0713], 7), return_index=True)[1]]
    N = len(roots)
    fun = homogeneous(roots)[0]
    alpha = math.acos(np.clip(unit(np.cross(A, B)) @ unit(np.cross(A, C)), -1, 1))
    e1 = unit(B - (B @ A) * A)
    e2 = np.cross(A, e1)
    e2 = e2 * np.sign(e2 @ C)
    s = alpha * np.linspace(0, 1, n + 1)                   # equal angles at A ...
    U = np.cos(s)[:, None] * e1 + np.sin(s)[:, None] * e2
    nu = np.cross(B, C)
    D = np.arctan2(-(nu @ A) * np.sign(U @ nu), np.abs(U @ nu))
    D = np.where(D < 0, D + PI, D)                         # ... out to the side BC
    top = math.asinh(N * D.mean() / 2)
    m = max(4, int(round(top / (alpha / n))))
    r = np.sinh(np.linspace(0, top, m + 1)) / math.sinh(top)
    r[0] = 1e-6
    a = r[:, None] * D[None]
    y = np.cos(a)[..., None] * A + np.sin(a)[..., None] * U[None]
    z, w = lift(y)
    V = lift(A)
    turn = np.conj(z) * V[0] + np.conj(w) * V[1]
    turn /= np.abs(turn)                                   # lift horizontally from the circle
    z, w = z * turn, w * turn                              # over A, so that phases vary slowly
    x = np.stack([z.real, z.imag, w.real, w.imag], -1).reshape(-1, 4)
    ix = np.stack([-z.imag, z.real, -w.imag, w.real], -1).reshape(-1, 4)
    c, sn = math.cos(PI / (2 * N)), math.sin(PI / (2 * N))
    im = fun(c * x - sn * ix)                              # Im f(x) = Re f(e^{-i pi/2N} x)
    arg = np.arctan2(im, fun(x)).reshape(m + 1, n + 1)
    arg = np.unwrap(np.unwrap(arg, axis=1), axis=0)
    G = rotate(z, w, (PI / 2 - arg) / N)
    phase = lambda P: np.angle(((P[:, 0] + 1j * P[:, 1]) * np.conj(V[0])
                                + (P[:, 2] + 1j * P[:, 3]) * np.conj(V[1])).sum())
    t0 = phase(G[1:, 0])                                   # constant along a horizontal arc
    t1 = t0 + np.angle(np.exp(1j * (phase(G[1:, -1]) - t0)))
    G[0] = rotate(*V, np.linspace(t0, t1, n + 1))          # exactly on the circle over A
    X = G.reshape(-1, 4)
    F = lattice(m, n)
    sides = [G[-1], G[:, 0], G[:, -1]]
    turns = [half_turn(P) for P in sides]
    off = max(np.abs(P @ t - P).max() for P, t in zip(sides, turns))
    assert off < 1e-7, 'the boundary is not made of great circle arcs'
    even = int(round(PI / alpha)) % 2 == 0
    turns.append(half_turn(G[0]) if even else swap(A, G))
    inner = np.zeros((m + 1, n + 1), bool)
    inner[1:-1, 1:-1] = True
    inner[0, 1:-1] = not even
    return dict(X=X, F=F, inner=inner.ravel(), turns=np.array(turns), N=N, shape=(m + 1, n + 1),
                even=even)


def swap(A, G):
    """The half-turn exchanging the two ends of the side over A. Its axis is horizontal, passes
    through the midpoint of that side, and is perpendicular to the bisector of the angle at A."""
    a, b = lift(A)
    U = np.array([[np.conj(a), np.conj(b)], [-b, a]])      # takes the circle over A to w = 0
    to = lambda x: U @ np.array([x[0] + 1j * x[1], x[2] + 1j * x[3]])
    t0, t1 = np.angle(to(G[0, 0])[0]), np.angle(to(G[0, -1])[0])
    d0, d1 = to(G[1, 0]), to(G[1, -1])
    f0 = np.angle(d0[1] / d0[0])
    f1 = f0 + np.angle((d1[1] / d1[0]) / (d0[1] / d0[0]))
    mu = t0 + t1
    e = np.exp(1j * np.array([mu, mu + f0 + f1 + PI]))
    out = np.empty((4, 4))
    for k in range(4):
        v = U.conj().T @ (e * np.conj(to(np.eye(4)[k])))
        out[:, k] = [v[0].real, v[0].imag, v[1].real, v[1].imag]
    return out


def minimal(p, tol=1e-11):
    """Newton's method with the boundary fixed on its great circles. In the odd case the patch is
    solved together with its image across the free side."""
    X, F, (m, n), turn = p['X'], p['F'], p['shape'], p['turns'][3]
    k = len(X)
    rep = np.arange(k)
    F2 = F
    if not p['even']:                                      # the free side is glued to itself,
        ids = np.r_[np.arange(n)[::-1], np.arange(n, k) + k - n]
        F2 = np.concatenate([F, ids[F]])                   # the other vertices get a second copy
        rep = np.r_[rep, np.arange(n, k)]
    I = np.flatnonzero(p['inner'])
    P = coo_matrix((np.ones(len(rep)), (np.arange(len(rep)), rep)), shape=(len(rep), k)).tocsc()
    P = P[:, I]
    for _ in range(40):
        Y = X if p['even'] else np.concatenate([X, X[n:] @ turn.T])
        D = normals(Y, F2)
        _, G = area_gradient(Y, F2)
        r, w = P.T @ (G * D).sum(1), P.T @ lumped(Y, F2)
        res = math.sqrt((r * r / w).sum())
        if res < tol:
            break
        K = (P.T @ second_variation(Y, F2, D, G) @ P).tocsc()
        d = -splu(K).solve(r)
        t = min(1.0, .3 / max(abs(d).max(), 1e-300))
        X = X.copy()
        X[I] = unit(X[I] + t * d[:, None] * D[I])
        if not p['even']:                                  # keep the free side symmetric
            X[:n] = unit(X[:n] + X[:n][::-1] @ turn.T)
    if res > 1e-8:
        raise FloatingPointError(f'the patch did not converge ({res:.1e})')
    return X, res


def assemble(X, p):
    """All images of the patch under the group generated by the four half-turns, welded."""
    S = np.zeros((4, 5, 5))
    S[:, :4, :4], S[:, 4, 4] = p['turns'], -1.0            # axes in the surface swap its sides
    if not p['even']:
        S[3, 4, 4] = 1.0
    G = closure(S)
    k, n = len(G), len(X)
    Y = np.einsum('gij,vj->gvi', G[:, :4, :4], X).reshape(-1, 4)
    T = np.repeat(p['F'][None], k, 0) + n * np.arange(k)[:, None, None]
    flip = G[:, 4, 4] < 0
    T[flip] = T[flip][:, :, ::-1]
    return merge(Y, T.reshape(-1, 3), np.flatnonzero(np.tile(rim(p['shape']), k))) + (k,)


def surface(name, j, n=10):
    p = patch(name, j, n)
    X, res = minimal(p)
    Y, T, k = assemble(X, p)
    return Y, T, dict(N=p['N'], patches=k, area=float(k * flat_areas(X, p['F']).sum()),
                      residual=res)
