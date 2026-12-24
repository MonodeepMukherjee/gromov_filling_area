"""Boundary-to-boundary distances on the glued surface.

Shortest paths run through the mesh corners and m extra points on every edge.  A metric is given
as (ratio field) x (hyperbolic metric): the extra points lie on hyperbolic segments and lengths are
exact hyperbolic lengths times the integrated ratio, so the cone points of the flat reference
surface cause no trouble.  Graph distances exceed the true ones slightly; the README quotes the
size of that error (0.01% against the exact hyperbolic formula, 0.1 to 0.3% on optimised metrics,
where several values of m are compared).

    python3 geodesics.py          compares with the exact formula of round_hole.py
"""
import math

import numba as nb
import numpy as np

from mesh import Mesh
from surface import PI


@nb.njit(cache=True)
def _dijkstra(loc, inc, ptr, wt, nt, src, n, lim):
    """Distances from src; prev[v] and code[v] = (wedge triangle, i, j) of the last segment."""
    dist = np.full(n, np.inf)
    prev = np.full(n, -1, np.int64)
    code = np.zeros(n, np.int64)
    done = np.zeros(n, np.bool_)
    m = loc.shape[1]
    cap = 1 << 16
    hk, hv = np.empty(cap), np.empty(cap, np.int64)
    dist[src], hk[0], hv[0], sz = 0., 0., src, 1
    while sz > 0:
        k, v = hk[0], hv[0]
        sz -= 1
        x, y, i = hk[sz], hv[sz], 0
        while True:
            c = 2 * i + 1
            if c >= sz:
                break
            if c + 1 < sz and hk[c + 1] < hk[c]:
                c += 1
            if hk[c] >= x:
                break
            hk[i], hv[i] = hk[c], hv[c]
            i = c
        hk[i], hv[i] = x, y
        if done[v]:
            continue
        done[v] = True
        if k > lim:
            break
        for q in range(ptr[v], ptr[v + 1]):
            t, a = inc[q] // m, inc[q] % m
            for j in range(m):
                u = loc[t, j]
                if done[u]:
                    continue
                nd = k + wt[t % nt, a, j]
                if nd < dist[u] - 1e-15:
                    dist[u], prev[u], code[u] = nd, v, ((t % nt) * m + a) * m + j
                    if sz == cap:
                        hk2, hv2 = np.empty(2 * cap), np.empty(2 * cap, np.int64)
                        hk2[:cap], hv2[:cap] = hk, hv
                        hk, hv, cap = hk2, hv2, 2 * cap
                    i = sz
                    sz += 1
                    while i > 0:
                        c = (i - 1) // 2
                        if hk[c] <= nd:
                            break
                        hk[i], hv[i] = hk[c], hv[c]
                        i = c
                    hk[i], hv[i] = nd, u
    return dist, prev, code


@nb.njit(cache=True)
def _functional(prev, code, y, m, ln, bar, tri, out):
    """out . psi = length of the path to y, for a piecewise linear ratio field psi."""
    while prev[y] >= 0:
        c = code[y]
        j, c = c % m, c // m
        i, t = c % m, c // m
        for a in range(3):
            out[tri[t, a]] += ln[t, i, j] / 2 * (bar[t, i, a] + bar[t, j, a])
        y = prev[y]


def hyperbolic_areas(w, tri):
    """Areas of the geodesic triangles with corners w (unit disc)."""
    a, b, c = (w[tri[:, i]] for i in range(3))

    def d(p, q):
        return 2 * np.arctanh(np.abs((p - q) / (1 - np.conj(p) * q)))
    x, y, z = d(b, c), d(c, a), d(a, b)
    s = (x + y + z) / 2
    t = np.tanh(s / 2) * np.tanh((s - x) / 2) * np.tanh((s - y) / 2) * np.tanh((s - z) / 2)
    return 4 * np.arctan(np.sqrt(t))


# degree-5 quadrature on the triangle, and the quadratic shape functions
_A = ((1 / 3, 1 / 3, 1 / 3), .225), \
     *((p, .1323941527885062) for p in ((.0597158717897698, .4701420641051151, .4701420641051151),
                                        (.4701420641051151, .0597158717897698, .4701420641051151),
                                        (.4701420641051151, .4701420641051151, .0597158717897698))), \
     *((p, .1259391805448272) for p in ((.7974269853530873, .1012865073234563, .1012865073234563),
                                        (.1012865073234563, .7974269853530873, .1012865073234563),
                                        (.1012865073234563, .1012865073234563, .7974269853530873)))


def _shape(b, order):
    b = np.asarray(b)
    if order == 3:
        return b
    x, y, z = b[..., 0], b[..., 1], b[..., 2]
    return np.concatenate([b * (2 * b - 1), 4 * np.stack([y * z, z * x, x * y], -1)], -1)


class Geodesics:
    def __init__(self, mesh, m=4):
        self.mesh, self.m = mesh, m
        tri, nt, nv = mesh.tri, mesh.nt, mesh.nv
        ends = np.sort(np.concatenate([tri[:, [1, 2]], tri[:, [2, 0]], tri[:, [0, 1]]]), 1)
        edge, inv = np.unique(ends, axis=0, return_inverse=True)
        inv, ne = inv.ravel(), len(edge)
        opposite = inv.reshape(3, nt).T                     # edge opposite to each corner
        ang = np.angle(mesh.w)
        on_a, on_b = np.abs(ang) < 1e-9, np.abs(ang - PI / 7) < 1e-9
        on_rim = np.abs(np.abs(mesh.w) - abs(mesh.w[0])) < 1e-12
        copy = np.tile(np.arange(14)[:, None], (1, ne))
        for e in np.flatnonzero(np.bincount(inv) == 1):
            a, b = edge[e]
            if not (on_rim[a] and on_rim[b]):
                other = (mesh.ray_a if on_a[a] and on_a[b] else
                         mesh.ray_b if on_b[a] and on_b[b] else mesh.across)
                copy[:, e] = np.minimum(np.arange(14), other)
        uniq, gid = np.unique(copy * ne + np.arange(ne), return_inverse=True)
        gid = gid.reshape(14, ne)
        self.n = mesh.nodes + len(uniq) * m
        size = 3 + 3 * m
        loc = np.empty((14, nt, size), np.int64)
        bar = np.zeros((nt, size, 3))
        loc[:, :, :3] = mesh.srf.reshape(14, nv)[:, tri]
        bar[:, [0, 1, 2], [0, 1, 2]] = 1
        for i in range(3):
            e = opposite[:, i]
            a, b = edge[e, 0], edge[e, 1]
            for j in range(m):
                f = (j + 1) / (m + 1)
                loc[:, :, 3 + i * m + j] = mesh.nodes + gid[:, e] * m + j
                bar[:, 3 + i * m + j] = (tri == a[:, None]) * (1 - f) + (tri == b[:, None]) * f
        w = mesh.w
        hyp = np.stack([1 + np.abs(w) ** 2, 2 * w.real, 2 * w.imag]) / (1 - np.abs(w) ** 2)
        x = np.einsum('ctk,tpk->ctp', hyp[:, tri], bar)
        x /= np.sqrt(x[0] ** 2 - x[1] ** 2 - x[2] ** 2)
        p = self.pos = (x[1] + 1j * x[2]) / (1 + x[0])
        self.len = 2 * np.arctanh(np.abs((p[:, :, None] - p[:, None])
                                         / (1 - np.conj(p)[:, :, None] * p[:, None])))
        self.loc, self.bar = loc.reshape(14 * nt, size), bar
        self.inc = np.argsort(self.loc.ravel(), kind='stable')
        self.ptr = np.searchsorted(self.loc.ravel()[self.inc], np.arange(self.n + 1))
        self.areas = hyperbolic_areas(w, tri)

    def weights(self, field):
        """field: ratio to the hyperbolic metric at the 3 corners of each wedge triangle, or at the
        corners and the midpoints opposite to them (6 values).  Three-point Gauss rule."""
        order = field.shape[1]

        def ev(b):
            return np.einsum('tijc,tc->tij', _shape(b, order), field)
        a, b = self.bar[:, :, None], self.bar[:, None]
        g = math.sqrt(3 / 5) / 2
        return self.len * (5 * ev(a * (.5 - g) + b * (.5 + g)) + 8 * ev((a + b) / 2)
                           + 5 * ev(a * (.5 + g) + b * (.5 - g))) / 18

    def area(self, field):
        s = sum(wt * (field @ _shape(np.array(p), field.shape[1])) ** 2 for p, wt in _A)
        return 14 * (self.areas * s).sum()

    def distances(self, wt, src, lim=1e9):
        """Raw Dijkstra output from boundary point src."""
        return _dijkstra(self.loc, self.inc, self.ptr, wt, self.mesh.nt, int(self.mesh.rim[src]),
                         self.n, lim)

    def ratios(self, wt, src, lim=1e9):
        """distance / arc length from src to every boundary point (9 at src itself)."""
        d = self.distances(wt, src, lim)[0][self.mesh.rim]
        a = self.mesh.arc(src)
        a[src] = 1
        q = d / a
        q[src] = 9
        return q

    def worst(self, wt, srcs=None, lim=1e9):
        """min over boundary pairs of distance / arc; the sources of one wedge are enough."""
        srcs = range(self.mesh.nr + 1) if srcs is None else srcs
        return min(self.ratios(wt, s, lim).min() for s in srcs)

    def path(self, wt, src, dst):
        """Points (wedge copy unknown) and graph nodes of a shortest path, from dst back to src."""
        _, prev, code = self.distances(wt, src)
        v, out = int(self.mesh.rim[dst]), []
        while prev[v] >= 0:
            out.append((v, int(prev[v]), int(code[v])))
            v = int(prev[v])
        return out


def cost(geo, field, srcs=None):
    """Area / (2 pi lambda^2): the cost after scaling the metric until it has no shortcuts."""
    lam = geo.worst(geo.weights(field), srcs)
    return geo.area(field) / (2 * PI * lam ** 2), lam


if __name__ == "__main__":
    from round_hole import cost_at
    for k, r in ((5, .81912), (3, .95083), (7, .8), (5, 1.2), (3, 1.3)):
        geo = Geodesics(Mesh(k, r, 16, 1, 2), 5)
        val, lam = cost(geo, np.ones((geo.mesh.nt, 3)))
        exact = cost_at(k, 0, r)
        print(f"k={k} r={r}: graph lambda {lam:.5f} cost {val:.5f}   exact lambda {exact[1]:.5f} "
              f"cost {exact[0]:.5f}", flush=True)
