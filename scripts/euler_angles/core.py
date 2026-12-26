#!/usr/bin/env python3
"""Shared geometry for the Euler-angle attack on the filling area conjecture.

Conventions.  q(a, b, c) = exp(a k/2) exp(b j/2) exp(c k/2) on the unit sphere S^3 = SU(2), so
the metric of the brief, da^2 + db^2 + dc^2 + 2 cos(b) da dc, is FOUR times the unit round metric.
We work on the unit S^3, where the lifted boundary loop

    a in [0, 4 pi),  b = pi/2,  c = 0

is a great circle of length 2 pi.  Its body-frame velocity is constant (-e1), so with weights
(l1, l2, l3) on the left-invariant frame its length is 2 pi l1.  We always fix l1 = 1.

A surface is (V, F): unit quaternions and triangles; the metric is evaluated at centroids.
"""
import json
import os

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
RES = os.path.join(ROOT, "results", "euler_angles")
VIS = os.path.join(ROOT, "visualizations", "euler_angles")
TWO_PI = 2 * np.pi

# right multiplication by i, j, k:  (q * e_m) = R[m] @ q,  q = (w, x, y, z)
R = np.array([
    [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]],
    [[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]],
    [[0, 0, 0, -1], [0, 0, 1, 0], [0, -1, 0, 0], [1, 0, 0, 0]]], float)


def quat(a, b, c):
    """Unit quaternion of the Z-Y-Z Euler angles (alpha, beta, gamma)."""
    a, b, c = np.broadcast_arrays(a, b, c)
    p, m = (a + c) / 2, (a - c) / 2
    return np.stack([np.cos(b / 2) * np.cos(p), -np.sin(b / 2) * np.sin(m),
                     np.sin(b / 2) * np.cos(m), np.cos(b / 2) * np.sin(p)], -1)


def euler(q):
    """Euler angles of unit quaternions; alpha and gamma are arbitrary at gimbal lock."""
    w, x, y, z = np.moveaxis(np.asarray(q), -1, 0)
    b = 2 * np.arctan2(np.hypot(x, y), np.hypot(w, z))
    p, m = np.arctan2(z, w), np.arctan2(-x, y)
    return p + m, b, p - m


def normalize(v):
    return v / np.linalg.norm(v, axis=-1, keepdims=True)


def frame(c, e):
    """Components of tangent vectors e at points c in the left-invariant frame."""
    return np.einsum("...i,mij,...j->...m", e, R, c)


# Orthonormal basis of R^4 adapted to the loop: L0, L1 span its plane; E2, E3 its complement,
# with E2 (E3) pointing along body axis 2 (3) at the start of the loop.
L0 = quat(0., np.pi / 2, 0.)
L1 = -R[0] @ L0
E2, E3 = R[1] @ L0, R[2] @ L0


def loop(s):
    """The boundary great circle, unit speed, s = alpha / 2."""
    s = np.asarray(s)[..., None]
    return np.cos(s) * L0 + np.sin(s) * L1


def page(rad, s, phi):
    """Open book with binding the loop: rad = pi/2 on the loop, phi labels the hemisphere."""
    rad, s, phi = (np.asarray(t)[..., None] for t in (rad, s, phi))
    return (np.sin(rad) * (np.cos(s) * L0 + np.sin(s) * L1)
            + np.cos(rad) * (np.cos(phi) * E2 + np.sin(phi) * E3))


def disc_mesh(n):
    """Triangulated disc with n hexagonal rings; returns polar (r, s), faces, rim indices."""
    r, s, start = [0.], [0.], [0]
    for k in range(1, n + 1):
        start.append(len(r))
        r += [k / n] * (6 * k)
        s += list(TWO_PI * np.arange(6 * k) / (6 * k))
    F = []
    for k in range(1, n + 1):
        a0, na, b0, nb = start[k - 1], max(1, 6 * (k - 1)), start[k], 6 * k
        for sec in range(6):
            for j in range(k):
                b1, b2 = b0 + sec * k + j, b0 + (sec * k + j + 1) % nb
                a1 = a0 + (sec * (k - 1) + j) % na
                F.append((a1, b1, b2))
                if j < k - 1:
                    F.append((a1, b2, a0 + (sec * (k - 1) + j + 1) % na))
    return np.array(r), np.array(s), np.array(F), np.arange(start[n], start[n] + 6 * n)


def hemisphere(n, phi=0.):
    r, s, F, rim = disc_mesh(n)
    return page(r * np.pi / 2, s, phi), F, rim


def star_hole(F, v):
    """Remove the star of vertex v: (remaining faces, ordered link, oriented along the star)."""
    hit = (F == v).any(1)
    nxt = {}
    for t in F[hit]:
        i = int(np.where(t == v)[0][0])
        nxt[int(t[(i + 1) % 3])] = int(t[(i + 2) % 3])
    ring = [next(iter(nxt))]
    while len(ring) < len(nxt):
        ring.append(nxt[ring[-1]])
    assert nxt[ring[-1]] == ring[0]
    return F[~hit], ring


def tube(V, F, A, B, rings, lift=None, flip=True):
    """Join the oriented hole rims A, B by a tube.  flip=True keeps the surface orientable."""
    m = len(A)
    B = list(B)[::-1] if flip else list(B)
    shift = min(range(m), key=lambda k: sum(np.sum((V[A[i]] - V[B[(i + k) % m]]) ** 2)
                                            for i in range(m)))
    B = [B[(i + shift) % m] for i in range(m)]
    layers, W, nv = [list(A)], [V], len(V)
    for t in np.linspace(0, 1, rings + 2)[1:-1]:
        P = (1 - t) * V[A] + t * V[B]
        if lift is not None:
            P = P + np.sin(np.pi * t) ** .5 * lift
        W.append(normalize(P))
        layers.append(list(range(nv, nv + m)))
        nv += m
    layers.append(B)
    G = []
    for a, b in zip(layers[:-1], layers[1:]):
        for i in range(m):
            j = (i + 1) % m
            G += [(a[i], a[j], b[j]), (a[i], b[j], b[i])]
    # orient the tube against the hole rim: the removed star ran along A
    return np.concatenate(W), np.concatenate([F, np.array(G)])


def compact(V, F, rim):
    used = np.unique(F)
    new = -np.ones(len(V), int)
    new[used] = np.arange(len(used))
    return V[used], new[F], new[rim]


def nearest_inner(V, r, F, rim, target):
    val = np.bincount(F.ravel())[:len(V)]
    ok = (val == 6) & (r < 0.85)
    d = np.linalg.norm(V - target, axis=1)
    return int(np.argmin(np.where(ok, d, 9)))


def surface(kind, n=16, phi=0., beta0=1.0):
    """Build a filling: 'disk', 'handle1', 'handle2', 'handle3', 'torus1', 'torus2',
    'klein' (non-orientable handle) or 'crosscap'."""
    r, s, F, rim = disc_mesh(n)
    V = page(r * np.pi / 2, s, phi)
    normal = page(0., 0., phi + np.pi / 2)
    if kind.startswith("handle") or kind == "klein":
        g = 1 if kind == "klein" else int(kind[-1])
        for h in range(g):
            c = TWO_PI * h / g
            for_ = []
            for sg in (-1, 1):
                v = nearest_inner(V[:len(r)], r, F, rim,
                                  page(.85, c + sg * (.5 if g > 2 else .6), phi))
                F, ring = star_hole(F, v)
                for_.append(ring)
            V, F = tube(V, F, for_[0], for_[1], 9, .55 * normal, flip=(kind != "klein"))
    elif kind.startswith("torus"):
        g = int(kind[-1])
        for h in range(g):
            b = beta0 if h == 0 else np.pi - beta0
            m = 24
            A, C = np.meshgrid(np.arange(m), np.arange(m), indexing="ij")
            # deck lattice of (alpha, gamma): generated by (2pi, 2pi) and (2pi, -2pi)
            T = quat(TWO_PI * (A + C) / m, b, TWO_PI * (A - C) / m).reshape(-1, 4)
            idx = lambda i, j: (i % m) * m + j % m
            G = np.array([t for i in range(m) for j in range(m) for t in
                          ((idx(i, j), idx(i + 1, j), idx(i + 1, j + 1)),
                           (idx(i, j), idx(i + 1, j + 1), idx(i, j + 1)))])
            ok = np.where((r < .8) & (r > .1))[0]
            val = np.bincount(F.ravel(), minlength=len(V))[ok]
            ok = ok[val == 6]
            D = np.linalg.norm(V[ok][:, None] - T[None], axis=2)
            D = np.where(D < .22, 9, D)
            i, j = np.unravel_index(np.argmin(D), D.shape)
            F, ra = star_hole(F, int(ok[i]))
            G, rb = star_hole(G, int(j))
            nv = len(V)
            V = np.concatenate([V, T])
            F = np.concatenate([F, G + nv])
            V, F = tube(V, F, ra, [x + nv for x in rb], 2)
    elif kind == "crosscap":
        v = nearest_inner(V, r, F, rim, page(.7, .4, phi))
        F, ring = star_hole(F, v)
        ren = np.arange(len(V))
        for i in range(3):
            V[ring[i]] = normalize(V[ring[i]] + V[ring[i + 3]])
            ren[ring[i + 3]] = ring[i]
        # two extra rings keep the quotient a simplicial complex
        F = ren[F]
    elif kind != "disk":
        raise ValueError(kind)
    return compact(V, F, rim)


def topology(F, rim):
    """Euler characteristic, orientability, boundary check and genus from the faces alone."""
    e = np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]])
    key = np.sort(e, 1)
    u, cnt = np.unique(key, axis=0, return_counts=True)
    chi = len(np.unique(F)) - len(u) + len(F)
    assert cnt.max() == 2, "non-manifold edge"
    bd = u[cnt == 1]
    assert len(bd) == len(rim) and set(bd.ravel()) == set(rim.tolist())
    # propagate orientations across edges
    where = {}
    for t, f in enumerate(F):
        for i in range(3):
            a, b = int(f[i]), int(f[(i + 1) % 3])
            where.setdefault((min(a, b), max(a, b)), []).append((t, a < b))
    nb = [[] for _ in F]
    for v in where.values():
        if len(v) == 2:
            (t, x), (w, y) = v
            nb[t].append((w, x == y))
            nb[w].append((t, x == y))
    sign, stack, orient = {0: 1}, [0], True
    while stack:
        t = stack.pop()
        for w, same in nb[t]:
            sg = -sign[t] if same else sign[t]
            if w not in sign:
                sign[w] = sg
                stack.append(w)
            elif sign[w] != sg:
                orient = False
    assert len(sign) == len(F), "disconnected"
    return dict(chi=int(chi), orientable=orient,
                genus=(1 - int(chi)) // 2 if orient else 1 - int(chi))


def areas(V, F, lam):
    a, b, c = V[F[:, 0]], V[F[:, 1]], V[F[:, 2]]
    m = normalize(a + b + c)
    u, v = frame(m, b - a) * lam, frame(m, c - a) * lam
    return .5 * np.linalg.norm(np.cross(u, v), axis=1)


def refine(V, F, rim, times=1):
    """Split every triangle in four and project new vertices to S^3."""
    for _ in range(times):
        e = np.sort(np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]), 1)
        u, inv = np.unique(e, axis=0, return_inverse=True)
        inv = inv.ravel().reshape(3, -1) + len(V)
        look = {(int(a), int(b)): i + len(V) for i, (a, b) in enumerate(u)}
        mid = V[u[:, 0]] + V[u[:, 1]]
        nr = []
        for a, b in zip(rim, np.roll(rim, -1)):
            nr += [a, look[(min(a, b), max(a, b))]]
        V = np.concatenate([V, normalize(mid)])
        x, y, z = F.T
        p, q, r = inv
        F = np.concatenate([np.stack(t, 1) for t in ((x, p, r), (p, y, q), (r, q, z), (p, q, r))])
        rim = np.array(nr)
    return V, F, rim


class Steiner:
    """Shortest paths through the flat triangles, with k Steiner points on every edge.

    Lengths over-estimate the distances of the triangulated surface, so constraints look
    easier and areas look cheaper than they are: an error in favour of a counterexample."""

    def __init__(self, V, F, k=3):
        e = np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]])
        u, inv = np.unique(np.sort(e, 1), axis=0, return_inverse=True)
        inv = inv.ravel().reshape(3, -1).T
        nv, t = len(V), np.arange(1, k + 1) / (k + 1)
        self.n = nv + k * len(u)
        ids, bary, side = [], [], []
        for c in range(3):
            ids.append(F[:, c])
            bary.append(np.tile(np.eye(3)[c], (len(F), 1)))
            side.append({c, (c + 2) % 3})
        for c in range(3):
            fwd = F[:, c] < F[:, (c + 1) % 3]
            for j in range(k):
                ids.append(nv + k * inv[:, c] + np.where(fwd, j, k - 1 - j))
                w = np.zeros((len(F), 3))
                w[:, c], w[:, (c + 1) % 3] = 1 - t[j], t[j]
                bary.append(w)
                side.append({c})
        I, J, D, T = [], [], [], []
        for a in range(len(ids)):
            for b in range(a):
                if a >= 3 and b >= 3 and side[a] & side[b] and abs(a - b) > 1:
                    continue
                I.append(ids[a]); J.append(ids[b])
                D.append(bary[a] - bary[b]); T.append(np.arange(len(F)))
        self.I, self.J = np.concatenate(I), np.concatenate(J)
        self.D, self.T = np.concatenate(D), np.concatenate(T)
        self.F = F
        lo, hi = np.minimum(self.I, self.J), np.maximum(self.I, self.J)
        self.key = lo * self.n + hi

    def weights(self, V, lam):
        P = V[self.F]
        E = np.einsum("nc,nci->ni", self.D, P[self.T])
        m = normalize(P.sum(1))[self.T]
        return np.linalg.norm(frame(m, E) * lam, axis=1) + 1e-12

    def graph(self, V, lam):
        w = self.weights(V, lam)
        o = np.lexsort((w, self.key))
        first = np.r_[True, np.diff(self.key[o]) > 0]
        self.pick = o[first]                    # shortest copy of every graph edge
        self.pkey = self.key[self.pick]
        p = self.pick
        return coo_matrix((w[p], (self.I[p], self.J[p])), (self.n, self.n)).tocsr()

    def distances(self, V, lam, src, pred=False):
        return dijkstra(self.graph(V, lam), directed=False, indices=src,
                        return_predecessors=pred)

    def path_edges(self, pred, src, dst):
        out, v = [], dst
        while v != src:
            p = pred[v]
            out.append((min(p, v) * self.n + max(p, v)))
            v = p
        return self.pick[np.searchsorted(self.pkey, out)]


def arc(n, step=1):
    i = np.arange(0, n, step)
    d = np.abs(i[:, None] - np.arange(n)[None]) * TWO_PI / n
    return np.minimum(d, TWO_PI - d)


def evaluate(V, F, rim, lam, times=2, k=2, step=None):
    """Accurate area, contraction factor m and rho = Area / (2 pi m^2) after refinement.

    m = min d_M(p, q) / d_circle(p, q).  Scaling the surface by 1/m makes it an admissible
    filling (a thin collar repairs the longer rim), so the conjecture says rho >= 1."""
    lam = np.asarray(lam, float)
    V, F, rim = refine(normalize(V), F, rim, times)
    A = areas(V, F, lam).sum()
    n = len(rim)
    step = step or max(1, n // 48)
    S = Steiner(V, F, k)
    d = S.distances(V, lam, rim[::step])[:, rim]
    a = arc(n, step)
    far = a > .15
    q = np.where(far, d / np.where(far, a, 1), 9)
    m = min(1., q.min())
    return dict(area=float(A), m=float(m), rho=float(A / (TWO_PI * m * m)),
                excess=float(A / TWO_PI - 1))


def save_json(name, obj):
    os.makedirs(RES, exist_ok=True)
    with open(os.path.join(RES, name + ".json"), "w") as f:
        json.dump(obj, f, indent=1)


def load_json(name):
    with open(os.path.join(RES, name + ".json")) as f:
        return json.load(f)
