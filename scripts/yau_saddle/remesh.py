"""Isotropic remeshing of closed surfaces in S^3 (split, collapse, flip, tangential smoothing).

Everything is measured in R^4, so no chart and no projection pole is needed. `H` is the target
edge length, one number or one value per vertex.
"""
from __future__ import annotations

import numpy as np
from numba import njit

VAL = 40


@njit(cache=True)
def _normal(X, a, b, c, out):
    p, q, r = X[a], X[b], X[c]
    for k in range(4):
        i, j, l = [(1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)][k]
        u0, u1, u2 = q[i] - p[i], q[j] - p[j], q[l] - p[l]
        v0, v1, v2 = r[i] - p[i], r[j] - p[j], r[l] - p[l]
        d = (p[i] * (u1 * v2 - u2 * v1) - p[j] * (u0 * v2 - u2 * v0) + p[l] * (u0 * v1 - u1 * v0))
        out[k] = d if k % 2 else -d


@njit(cache=True)
def _len(X, a, b):
    s = 0.0
    for k in range(4):
        s += (X[a, k] - X[b, k]) ** 2
    return np.sqrt(s)


@njit(cache=True)
def _wing(F, inc, cnt, a, b):
    """Faces on the edge ab and the vertices opposite to it (number of faces first)."""
    n, f0, f1, c0, c1 = 0, -1, -1, -1, -1
    for i in range(cnt[a]):
        f = inc[a, i]
        for k in range(3):
            if F[f, k] == b:
                c = F[f, 0] + F[f, 1] + F[f, 2] - a - b
                if n == 0:
                    f0, c0 = f, c
                else:
                    f1, c1 = f, c
                n += 1
    return n, f0, f1, c0, c1


@njit(cache=True)
def _drop(inc, cnt, v, f):
    for i in range(cnt[v]):
        if inc[v, i] == f:
            cnt[v] -= 1
            inc[v, i] = inc[v, cnt[v]]
            return


@njit(cache=True)
def _add(inc, cnt, v, f):
    inc[v, cnt[v]] = f
    cnt[v] += 1


@njit(cache=True)
def _swap(F, f, a, b):
    for k in range(3):
        if F[f, k] == a:
            F[f, k] = b


@njit(cache=True)
def _adjacent(F, inc, cnt, a, b):
    for i in range(cnt[a]):
        f = inc[a, i]
        if F[f, 0] == b or F[f, 1] == b or F[f, 2] == b:
            return True
    return False


@njit(cache=True)
def _run(X, F, H, nv, nf, iters, smooth):
    inc = np.full((len(X), VAL), -1, np.int32)
    cnt = np.zeros(len(X), np.int32)
    for f in range(nf):
        for k in range(3):
            _add(inc, cnt, F[f, k], f)
    u, w, z = np.zeros(4), np.zeros(4), np.zeros(4)
    for it in range(iters):
        # split long edges
        f = 0
        while f < nf:
            if F[f, 0] >= 0:
                for k in range(3):
                    a, b = F[f, k], F[f, (k + 1) % 3]
                    if _len(X, a, b) > 1.3333 * .5 * (H[a] + H[b]):
                        n, f0, f1, c0, c1 = _wing(F, inc, cnt, a, b)
                        if n != 2 or nv >= len(X) or nf + 2 > len(F):
                            continue
                        if cnt[c0] > VAL - 4 or cnt[c1] > VAL - 4:
                            continue
                        m = nv
                        nv += 1
                        s = 0.0
                        for q in range(4):
                            X[m, q] = X[a, q] + X[b, q]
                            s += X[m, q] ** 2
                        X[m] /= np.sqrt(s)
                        H[m] = .5 * (H[a] + H[b])
                        for g, c in ((f0, c0), (f1, c1)):
                            for q in range(3):
                                F[nf, q] = F[g, q]
                            _swap(F, g, b, m)
                            _swap(F, nf, a, m)
                            _drop(inc, cnt, b, g)
                            _add(inc, cnt, b, nf)
                            _add(inc, cnt, c, nf)
                            _add(inc, cnt, m, g)
                            _add(inc, cnt, m, nf)
                            nf += 1
                        break
            f += 1
        # collapse short edges
        for f in range(nf):
            for k in range(3):
                if F[f, 0] < 0:
                    break
                a, b = F[f, k], F[f, (k + 1) % 3]
                if _len(X, a, b) >= .8 * .5 * (H[a] + H[b]):
                    continue
                n, f0, f1, c0, c1 = _wing(F, inc, cnt, a, b)
                if n != 2 or cnt[c0] <= 4 or cnt[c1] <= 4 or cnt[a] + cnt[b] > VAL - 6:
                    continue
                com = 0
                for i in range(cnt[a]):
                    g = inc[a, i]
                    for q in range(3):
                        v = F[g, q]
                        if v != a and v != b and _adjacent(F, inc, cnt, b, v):
                            com += 1
                if com != 4:                              # each common neighbour is seen twice
                    continue
                s = 0.0
                for q in range(4):
                    z[q] = X[a, q] + X[b, q]
                    s += z[q] ** 2
                z /= np.sqrt(s)
                ok = True
                for v0 in (a, b):
                    for i in range(cnt[v0]):
                        g = inc[v0, i]
                        if g == f0 or g == f1:
                            continue
                        _normal(X, F[g, 0], F[g, 1], F[g, 2], u)
                        old = X[v0].copy()
                        X[v0] = z
                        _normal(X, F[g, 0], F[g, 1], F[g, 2], w)
                        for q in range(3):
                            if F[g, q] != v0 and _len(X, v0, F[g, q]) > 1.3 * H[F[g, q]]:
                                ok = False
                        X[v0] = old
                        if (u * w).sum() < .2 * np.sqrt((u * u).sum() * (w * w).sum()):
                            ok = False
                        if not ok:
                            break
                    if not ok:
                        break
                if not ok:
                    continue
                X[a] = z
                for g, c in ((f0, c0), (f1, c1)):
                    _drop(inc, cnt, a, g)
                    _drop(inc, cnt, b, g)
                    _drop(inc, cnt, c, g)
                    F[g, 0] = -1
                for i in range(cnt[b]):
                    g = inc[b, i]
                    _swap(F, g, b, a)
                    _add(inc, cnt, a, g)
                cnt[b] = 0
        # flip edges towards valence six
        for f in range(nf):
            for k in range(3):
                if F[f, 0] < 0:
                    break
                a, b = F[f, k], F[f, (k + 1) % 3]
                n, f0, f1, c, d = _wing(F, inc, cnt, a, b)
                if n != 2:
                    continue
                if f0 != f:
                    f0, f1, c, d = f1, f0, d, c
                old = abs(cnt[a] - 6) + abs(cnt[b] - 6) + abs(cnt[c] - 6) + abs(cnt[d] - 6)
                new = abs(cnt[a] - 7) + abs(cnt[b] - 7) + abs(cnt[c] - 5) + abs(cnt[d] - 5)
                if new >= old or cnt[a] <= 4 or cnt[b] <= 4 or _adjacent(F, inc, cnt, c, d):
                    continue
                _normal(X, a, b, c, u)                    # f0 = (a b c), f1 = (b a d)
                _normal(X, c, a, d, w)
                _normal(X, c, d, b, z)
                uu, ww, zz = np.sqrt((u * u).sum()), np.sqrt((w * w).sum()), np.sqrt((z * z).sum())
                if (u * w).sum() < .5 * uu * ww or (u * z).sum() < .5 * uu * zz:
                    continue
                F[f0, 0], F[f0, 1], F[f0, 2] = c, a, d
                F[f1, 0], F[f1, 1], F[f1, 2] = c, d, b
                _drop(inc, cnt, b, f0)
                _drop(inc, cnt, a, f1)
                _add(inc, cnt, d, f0)
                _add(inc, cnt, c, f1)
        _relax(X, F, inc, cnt, nv, smooth)
    return nv, nf


@njit(cache=True)
def _relax(X, F, inc, cnt, nv, sweeps):
    """Move each vertex towards the area centroid of its star, inside its tangent plane."""
    Y = np.empty_like(X)
    u, w, c, N = np.zeros(4), np.zeros(4), np.zeros(4), np.zeros(4)
    for _ in range(sweeps):
        for a in range(nv):
            if cnt[a] == 0:
                continue
            c[:] = 0
            N[:] = 0
            s = 0.0
            for i in range(cnt[a]):
                g = inc[a, i]
                _normal(X, F[g, 0], F[g, 1], F[g, 2], u)
                A = np.sqrt((u * u).sum())
                N += u
                s += A
                for q in range(3):
                    c += A / 3 * X[F[g, q]]
            w[:] = c / s - X[a]
            N /= np.sqrt((N * N).sum())
            w -= (w * N).sum() * N
            w -= (w * X[a]).sum() * X[a]
            Y[a] = X[a] + .8 * w
            Y[a] /= np.sqrt((Y[a] ** 2).sum())
        for a in range(nv):
            if cnt[a]:
                X[a] = Y[a]


def remesh(X, F, H, iters=6, smooth=3):
    """Remesh with target edge length H (scalar, or one value per vertex)."""
    n, m = len(X), len(F)
    H = np.broadcast_to(np.asarray(H, float), (n,))
    e = X[F[:, [1, 2, 0]]] - X[F]
    area = .25 * (e ** 2).sum() / 1.7
    cap = int(4 * area / (.4 * H.min() ** 2)) + 3 * n + 1000
    P, G, S = np.zeros((cap, 4)), np.full((2 * cap, 3), -1, np.int64), np.zeros(cap)
    P[:n], G[:m], S[:n] = X, F, H
    nv, nf = _run(P, G, S, n, m, iters, smooth)
    G = G[:nf]
    G = G[G[:, 0] >= 0]
    ids, inv = np.unique(G, return_inverse=True)
    return P[ids], inv.reshape(G.shape)


def smooth(X, F, sweeps=5):
    """Tangential smoothing with fixed connectivity."""
    n = len(X)
    inc, cnt = np.full((n, VAL), -1, np.int32), np.zeros(n, np.int32)
    o = np.argsort(F.ravel(), kind='stable')
    v, f = F.ravel()[o], o // 3
    k = np.arange(len(v)) - np.searchsorted(v, v)
    inc[v, k] = f
    cnt[:] = np.bincount(v, minlength=n)
    X = X.copy()
    _relax(X, F.astype(np.int64), inc, cnt, n, sweeps)
    return X


def quality(X, F):
    """Smallest angle (degrees) and the fraction of triangles with an angle below 25 degrees."""
    a = []
    for i in range(3):
        p, q, r = X[F[:, i]], X[F[:, (i + 1) % 3]], X[F[:, (i + 2) % 3]]
        u, v = q - p, r - p
        a.append(np.degrees(np.arccos(np.clip((u * v).sum(1) / np.linalg.norm(u, axis=1)
                                              / np.linalg.norm(v, axis=1), -1, 1))))
    a = np.min(a, 0)
    return float(a.min()), float((a < 25).mean())
