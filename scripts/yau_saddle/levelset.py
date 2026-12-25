"""Level sets of functions on S^3 as clean triangle meshes: marching cubes on the eight faces of
the hypercube; stereographic charts for pictures."""
from __future__ import annotations

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

from s3 import unit


TILT = np.linalg.qr(np.random.default_rng(7).normal(size=(4, 4)))[0]


def extract(fun, n=40):
    """Zero level set of fun: S^3 -> R (vectorized on rows of an (m, 4) array).

    The grid is tilted by a fixed generic rotation, because symmetric functions vanish exactly on
    nodes of the straight one."""
    from skimage.measure import marching_cubes
    t = np.tan(np.linspace(-np.pi / 4, np.pi / 4, n + 1))
    P, T, off = [], [], 0
    g = np.stack(np.meshgrid(t, t, t, indexing='ij'), -1).reshape(-1, 3)
    for ax in range(4):
        for sg in (-1., 1.):
            Y = np.insert(g, ax, sg, axis=1)
            v = fun(unit(Y) @ TILT).reshape((n + 1,) * 3)
            if v.min() >= 0 or v.max() <= 0:
                continue
            q, f, _, _ = marching_cubes(v, 0.0)
            i = np.clip(q.astype(int), 0, n - 1)
            q = t[i] + (q - i) * (t[i + 1] - t[i])
            P.append(np.insert(q, ax, sg, axis=1))
            T.append(f + off)
            off += len(q)
    return weld(unit(np.concatenate(P)) @ TILT, np.concatenate(T), 1e-6)


def weld(X, F, tol=1e-6):
    from scipy.spatial import cKDTree
    pr = cKDTree(X).query_pairs(tol, output_type='ndarray')
    n = len(X)
    lab = connected_components(coo_matrix((np.ones(len(pr)), (pr[:, 0], pr[:, 1])),
                                          shape=(n, n)), directed=False)[1]
    _, first = np.unique(lab, return_index=True)
    F = lab[F]
    keep = (F[:, 0] != F[:, 1]) & (F[:, 1] != F[:, 2]) & (F[:, 2] != F[:, 0])
    return X[first], orient(F[keep])


def merge(X, F, candidates, tol=1e-6):
    """Identify coinciding vertices among the candidates (the boundaries of glued pieces)."""
    from scipy.spatial import cKDTree
    b = candidates
    pr = b[cKDTree(X[b]).query_pairs(tol, output_type='ndarray')]
    lab = connected_components(coo_matrix((np.ones(len(pr), np.int8), (pr[:, 0], pr[:, 1])),
                                          shape=(len(X),) * 2), directed=False)[1]
    _, first = np.unique(lab, return_index=True)
    return X[first], lab[F]


def orient(F):
    """Consistent orientation by breadth-first search over the faces."""
    m = len(F)
    E = np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]])
    s = np.sort(E, 1)
    o = np.lexsort((s[:, 1], s[:, 0]))
    s, E, f = s[o], E[o], np.tile(np.arange(m), 3)[o]
    i = np.flatnonzero((s[1:] == s[:-1]).all(1))
    same = (E[i, 0] == E[i + 1, 0])
    nb = [[] for _ in range(m)]
    for a, b, c in zip(f[i], f[i + 1], same):
        nb[a].append((b, c))
        nb[b].append((a, c))
    flip = np.full(m, -1)
    for r in range(m):
        if flip[r] >= 0:
            continue
        flip[r], st = 0, [r]
        while st:
            a = st.pop()
            for b, c in nb[a]:
                if flip[b] < 0:
                    flip[b] = flip[a] ^ int(c)
                    st.append(b)
    G = F.copy()
    G[flip == 1] = G[flip == 1][:, ::-1]
    return G


def far_pole(X, tries=4000, seed=0):
    """A point of S^3 far from the surface, to project from."""
    from scipy.spatial import cKDTree
    t = cKDTree(X)
    c = unit(np.random.default_rng(seed).normal(size=(tries, 4)))
    for r in (.2, .05, .01):
        d = t.query(c)[0]
        b = c[np.argsort(-d)[:20]]
        c = np.concatenate([b, unit(np.repeat(b, 60, 0) + r * np.random.default_rng(1).normal(
            size=(1200, 4)))])
    return c[np.argmax(t.query(c)[0])]


def frame_to(c):
    """Rotation of R^4 taking c to the north pole e4."""
    q, _ = np.linalg.qr(np.c_[c, np.eye(4)[:, :3] if abs(c[3]) > .3 else np.eye(4)[:, 1:]])
    q[:, 0] *= np.sign(q[:, 0] @ c)
    R = np.stack([q[:, 1], q[:, 2], q[:, 3], q[:, 0]])
    if np.linalg.det(R) < 0:
        R[0] *= -1
    return R


def stereo(X):
    return X[:, :3] / (1 - X[:, 3:])


def stereo_inv(P):
    r = (P * P).sum(1, keepdims=True)
    return np.c_[2 * P, r - 1] / (1 + r)


def project(X, fun, grad, iters=6):
    """Move points onto {fun = 0} along the gradient on S^3."""
    for _ in range(iters):
        g = grad(X)
        g -= (g * X).sum(1, keepdims=True) * X
        X = unit(X - (fun(X) / np.maximum((g * g).sum(1), 1e-12))[:, None] * g)
    return X
