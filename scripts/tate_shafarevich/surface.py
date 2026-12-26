"""Piecewise flat fillings of every genus and the closed 1-forms on them.

Hemisphere of radius 1 with g round holes; to each hole a flat s x s torus with a matching round
hole is glued.  Every triangle is flat.  Flat triangles bend the rim inwards a little, which would
create short cuts, so all edges off the rim are longer than on the smooth model by 1 + eps.  A multi-valued function is stored as one value per vertex
plus 2g periods, added at the corners that lie on the right or top side of a torus square.
"""
import numpy as np
from scipy.spatial import Delaunay

PI = np.pi


def cross2(u, v):
    return u[..., 0] * v[..., 1] - u[..., 1] * v[..., 0]


def _stereo(p):
    return p[:, :2] / (1 + p[:, 2:3])


def hole_centres(g):
    """Unit vectors: the pole for g = 1, otherwise a ring at polar angle 0.8."""
    if g == 1:
        return np.array([[0., 0., 1.]])
    t = 2 * PI * np.arange(g) / g + 0.3
    return np.c_[np.sin(.8) * np.cos(t), np.sin(.8) * np.sin(t), np.full(g, np.cos(.8))]


def min_side(rho):
    """Side of the square from which on the torus is no shortcut between points of its mouth."""
    return (2 + PI) * np.sin(rho)


class Surface:
    """tri: vertex ids (F,3); loc: planar corner coordinates (F,3,2); jump: (F,3,2g) in {0,1}."""

    def __init__(self, g, rho=.45, side=None, N=48, h=.13, K=24, m=None, eps=0.):
        assert N % 4 == 0
        self.g, self.rho, self.N, self.eps = g, rho, N, eps
        side = (min_side(rho) if side is None else side) * (1 + eps) if g else None
        self.side = side
        cen = hole_centres(g) if g else np.zeros((0, 3))
        th = 2 * PI * np.arange(N) / N
        pts = [np.c_[np.cos(th), np.sin(th), 0 * th]]
        rings = []
        for c in cen:
            e1 = np.cross(c, [0.31, 0.95, 0.05]); e1 /= np.linalg.norm(e1)
            e2 = np.cross(c, e1)
            a = 2 * PI * np.arange(K) / K
            rings.append(sum(len(p) for p in pts) + np.arange(K))
            pts.append(np.cos(rho) * c + np.sin(rho) * (np.cos(a)[:, None] * e1
                                                        + np.sin(a)[:, None] * e2))
        fill = []
        n_lat = int(round(PI / 2 / h))
        for i in range(1, n_lat + 1):
            lat = i * PI / 2 / n_lat
            # rows aligned with the rim up to latitude 60 degrees, coarser near the pole
            k = N if np.cos(lat) > .5 else max(1, int(round(2 * PI * np.cos(lat) / h)))
            a = 2 * PI * (np.arange(k) + .5 * (i % 2)) / k
            fill.append(np.c_[np.cos(lat) * np.cos(a), np.cos(lat) * np.sin(a),
                              np.full(k, np.sin(lat))])
        fill = np.vstack(fill)
        if g:
            ang = np.arccos(np.clip(fill @ cen.T, -1, 1)).min(1)
            fill = fill[ang > rho + .5 * min(h, 2 * PI * np.sin(rho) / K * 1.5)]
        pts.append(fill)
        P = np.vstack(pts)
        T = Delaunay(_stereo(np.vstack([P, cen]))).simplices
        T = T[(T < len(P)).all(1)]
        w = _stereo(P)
        T = self._ccw(T, w)
        flat = (np.abs(cross2(w[T[:, 1]] - w[T[:, 0]], w[T[:, 2]] - w[T[:, 0]])) < 1e-12)
        T = T[~flat]

        def L(i, j):
            a, b = T[:, i], T[:, j]
            rim = (a < N) & (b < N) & np.isin((a - b) % N, (1, N - 1))
            return np.arccos(np.clip((P[a] * P[b]).sum(1), -1, 1)) * np.where(rim, 1, 1 + eps)

        a, b, c = L(1, 2), L(2, 0), L(0, 1)
        x = (b ** 2 + c ** 2 - a ** 2) / (2 * c)
        loc = np.stack([np.zeros((len(T), 2)), np.c_[c, 0 * c], np.c_[x, np.sqrt(b ** 2 - x ** 2)]], 1)
        tri, locs, jumps, part = [T], [loc], [np.zeros((len(T), 3, 2 * g))], [np.zeros(len(T), int)]
        self.sphere = P
        self.square = {}
        nv = len(P)
        for j in range(g):
            e = np.arccos(P[rings[j][0]] @ P[rings[j][1]]) * (1 + eps)
            R = e / (2 * np.sin(PI / K))
            mm = m or max(8, int(np.ceil(side / h)))
            gx = np.linspace(-side / 2, side / 2, mm + 1)
            I, J = np.meshgrid(np.arange(mm + 1), np.arange(mm + 1), indexing="ij")
            I, J = I.ravel(), J.ravel()
            q = np.c_[gx[I], gx[J]]
            keep = np.linalg.norm(q, axis=1) > R + .45 * max(e, .5 * side / mm)
            I, J, q = I[keep], J[keep], q[keep]
            a = -2 * PI * np.arange(K) / K
            Q = np.vstack([R * np.c_[np.cos(a), np.sin(a)], q, [[0, 0]]])
            t = Delaunay(Q).simplices
            t = t[(t < len(Q) - 1).all(1)]
            t = self._ccw(t, Q)
            uniq, inv = np.unique((I % mm) * mm + J % mm, return_inverse=True)
            ids = np.r_[rings[j], nv + inv]
            jmp = np.zeros((len(Q) - 1, 2 * g))
            jmp[K:, 2 * j] = I == mm
            jmp[K:, 2 * j + 1] = J == mm
            tri.append(ids[t]); locs.append(Q[t]); jumps.append(jmp[t])
            part.append(np.full(len(t), j + 1))
            pos = np.zeros((len(uniq), 2)); pos[inv] = np.c_[gx[I % mm], gx[J % mm]]
            self.square[j] = (nv, pos, R)
            nv += len(uniq)
        self.nv = nv
        self.tri, self.loc = np.vstack(tri), np.vstack(locs)
        self.jump, self.part = np.vstack(jumps), np.concatenate(part)
        self.rings = rings
        u, v = self.loc[:, 1] - self.loc[:, 0], self.loc[:, 2] - self.loc[:, 0]
        self.area_t = .5 * cross2(u, v)
        assert self.area_t.min() > 0
        # gradients of the three hat functions, (F, 2, 3)
        rot = lambda d: np.stack([-d[:, 1], d[:, 0]], 1)
        l0, l1, l2 = self.loc[:, 0], self.loc[:, 1], self.loc[:, 2]
        self.grad = np.stack([rot(l2 - l1), rot(l0 - l2), rot(l1 - l0)], 2) \
            / (2 * self.area_t)[:, None, None]
        self._check()

    @staticmethod
    def _ccw(T, w):
        s = cross2(w[T[:, 1]] - w[T[:, 0]], w[T[:, 2]] - w[T[:, 0]])
        T = T.copy(); T[s < 0] = T[s < 0][:, ::-1]
        return T

    def _check(self):
        """Oriented surface, one boundary circle through vertices 0..N-1, Euler number 1 - 2g."""
        T = self.tri
        E = np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]])
        S = {tuple(e) for e in E}
        assert len(S) == len(E)
        bd = {e for e in S if (e[1], e[0]) not in S}
        assert bd == {(i, (i + 1) % self.N) for i in range(self.N)}
        assert len(np.unique(T)) == self.nv
        n_edges = (len(S) + len(bd)) // 2
        assert self.nv - n_edges + len(T) == 1 - 2 * self.g
        lens = {}
        for k, (a, b) in enumerate(((0, 1), (1, 2), (2, 0))):
            for t, l in enumerate(np.linalg.norm(self.loc[:, a] - self.loc[:, b], axis=1)):
                key = tuple(sorted((T[t, a], T[t, b])))
                assert abs(lens.setdefault(key, l) - l) < 1e-9

    @property
    def area(self):
        return float(self.area_t.sum())

    def corners(self, f, a):
        return f[self.tri] + self.jump @ np.asarray(a, float)

    def gradient(self, f, a):
        return np.einsum("fdk,fk->fd", self.grad, self.corners(f, a))

    def wedge(self, f, a, h, b):
        """Integral of df ^ dh, face by face."""
        p, q = self.gradient(f, a), self.gradient(h, b)
        return float((self.area_t * cross2(p, q)).sum())

    def rim_integral(self, f, h):
        """Integral of f dh over the boundary, exact for piecewise linear functions."""
        i = np.arange(self.N); j = (i + 1) % self.N
        return float((.5 * (f[i] + f[j]) * (h[j] - h[i])).sum())


def pairing(a, b):
    a, b = np.reshape(a, (-1, 2)), np.reshape(b, (-1, 2))
    return float((a[:, 0] * b[:, 1] - a[:, 1] * b[:, 0]).sum())


def rim_distance(N, k):
    """Distance to boundary vertex k, minus pi/2; linear between vertices."""
    d = np.abs(np.arange(N) - k % N)
    return 2 * PI / N * np.minimum(d, N - d) - PI / 2
