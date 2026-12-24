"""Triangulated genus-3 surface with a round hole, as 14 mirror copies of one wedge.

The mesh lives on the flat 14-gon cone surface, which is conformal to the hyperbolic one, so
piecewise linear functions and closed one-forms on it are honest objects on the exact Riemann
surface.  The hole is the disc |w| < tanh(r/2) around the centre (hyperbolic radius r); its
boundary is replaced by an inscribed polygon with 14 n 2^L >= 300 vertices, equally spaced in
angle.  Cells are nearly square in log-polar coordinates and are refined L times towards the rim.
"""
import math

import numpy as np
import scipy.sparse as sp

from conformal import x_of_w, z_of
from surface import AP, PI, RC, partner

TC = math.tanh(RC / 2)


def _side_radius(t):
    """|w| of the side of the 14-gon in direction t of the wedge."""
    s = np.tanh(np.arctanh(np.tanh(AP) / np.cos(t - PI / 14)) / 2)
    if np.ndim(t):
        s[[0, -1]] = TC
    return s


def wedge(r, n, levels, layers=4):
    """Nodes (flat z, disc w), triangles and the node lists on ray A, ray B, the side, the rim."""
    w0 = math.tanh(r / 2)
    height = np.log(_side_radius(np.linspace(0, PI / 7, 4001)).mean() / w0)
    cells, used = [], 0.
    for lev in range(levels, 0, -1):
        c = n * 2 ** lev
        cells += [c] * layers
        used += layers * PI / 7 / c
    cells += [n] * (max(3, int(round((height - used) / (PI / 7 / n)))) + 1)
    step = np.array([1 / c for c in cells[:-1]])
    u = np.r_[0, np.cumsum(step)] / step.sum()
    off = np.r_[0, np.cumsum([c + 1 for c in cells])]
    w, tri = [], []
    for j, c in enumerate(cells):
        t = np.linspace(0, PI / 7, c + 1)
        w.append(w0 * (_side_radius(t) / w0) ** u[j] * np.exp(1j * t))
        if j + 1 == len(cells):
            break
        a, b = off[j], off[j + 1]
        if cells[j + 1] == c:
            for i in range(c):
                p, q, s, v = a + i, a + i + 1, b + i + 1, b + i
                tri += [(p, q, s), (p, s, v)] if (i + j) % 2 == 0 else [(p, q, v), (q, s, v)]
        else:
            for i in range(cells[j + 1]):
                p, q, s = a + 2 * i, a + 2 * i + 1, a + 2 * i + 2
                tri += [(p, q, b + i), (q, b + i + 1, b + i), (q, s, b + i + 1)]
    w = np.concatenate(w)
    x, res = x_of_w(w)
    assert res < 1e-9, res
    ray_a, ray_b = off[:-1], off[1:] - 1
    side, rim = np.arange(off[-2], off[-1]), np.arange(cells[0] + 1)
    x[side] = x[side].real
    z = z_of(x)
    z[ray_a] = np.abs(z[ray_a])
    z[ray_b] = np.abs(z[ray_b]) * np.exp(1j * PI / 7)
    e = np.exp(1j * PI / 14)                               # put the side nodes exactly on the side
    y = (z[side] * np.conj(e)).imag
    z[side] = e * (math.cos(PI / 14) + .5j * (y - y[::-1]))
    return z, w, np.array(tri), ray_a, ray_b, side, rim


def _classes(nv, glue):
    """Union-find on 14 nv wedge nodes; glue = [(nodes, involution of the wedges), ...]."""
    par = np.arange(14 * nv)

    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]
            a = par[a]
        return a
    for nodes, inv in glue:
        for s in range(14):
            if inv[s] > s:
                for v in nodes:
                    a, b = find(s * nv + v), find(inv[s] * nv + v)
                    if a != b:
                        par[max(a, b)] = min(a, b)
    root = np.array([find(a) for a in range(14 * nv)])
    return np.unique(root, return_inverse=True)[1]


class Mesh:
    """The glued surface.

    srf[s nv + v]   node of the closed-up surface for node v of wedge s
    rim[i]          surface node at boundary angle th[i] = 2 pi i / N
    anchors         boundary indices of the base points x in one wedge (or half a wedge, which
                    covers all antipodal pairs because x and -x give the same condition)
    Gd              gradient of multivalued potentials: the last b1 columns are period jumps
    phi             marking of the rim by the circle: phi = th + (marking/7) sin 7 th, which has
                    the symmetry of the 14-gon; marking = 0 is the uniform one
    """

    def __init__(self, k, r, n=16, levels=1, q=4, layers=4, half=False, marking=0.):
        self.k, self.r, self.n, self.levels, self.q = k, r, n, levels, q
        z, w, tri, ray_a, ray_b, side, rim = wedge(r, n, levels, layers)
        self.z, self.w, self.tri = z, w, tri
        nr = self.nr = len(rim) - 1
        assert nr % (2 * q) == 0, "n 2^L must be a multiple of 2 q"
        nv, nt = self.nv, self.nt = len(z), len(tri)
        p = z[tri]
        ar = (np.conj(p[:, 1] - p[:, 0]) * (p[:, 2] - p[:, 0])).imag
        assert (ar * np.sign(ar[0]) > 1e-15).all(), "inverted triangle"
        self.area = np.abs(ar) / 2
        grad = 1j * np.stack([p[:, 2] - p[:, 1], p[:, 0] - p[:, 2], p[:, 1] - p[:, 0]], 1) \
            / ar[:, None]
        # wedge s lies over the angles between rays s and s+1; odd wedges are mirror images
        self.ray_a = [(s - 1) % 14 if s % 2 == 0 else (s + 1) % 14 for s in range(14)]
        self.ray_b = [s + 1 if s % 2 == 0 else s - 1 for s in range(14)]
        self.across = [partner(s, k) for s in range(14)]
        rays = [(ray_a, self.ray_a), (ray_b, self.ray_b)]
        pol = _classes(nv, rays)
        srf = _classes(nv, rays + [(side, self.across)])
        npol, nsrf = pol.max() + 1, srf.max() + 1
        self.srf, self.nodes = srf, nsrf
        rows = np.repeat(np.arange(14 * nt), 3)
        cols = pol[(np.arange(14)[:, None, None] * nv + tri[None])].ravel()
        g = np.broadcast_to(grad, (14, nt, 3)).ravel()
        shape = (14 * nt, npol)
        g_pol = sp.vstack([sp.csr_matrix((g.real, (rows, cols)), shape=shape),
                           sp.csr_matrix((g.imag, (rows, cols)), shape=shape)]).tocsr()
        jumps = self._jumps(pol, npol, side)
        p2s = np.empty(npol, int)
        p2s[pol] = srf
        lift = sp.csr_matrix((np.ones(npol), (np.arange(npol), p2s)), shape=(npol, nsrf))
        self.Gf = (g_pol @ lift).tocsr()
        self.Gd = (g_pol @ sp.hstack([lift, sp.csr_matrix(jumps)])).tocsr()
        self.W = np.tile(self.area, 28)
        self.b1 = jumps.shape[1]
        self.N = 14 * nr
        euler = nsrf - (42 * nt + self.N) // 2 + 14 * nt
        assert euler == 1 - self.b1, (euler, self.b1)
        idx = np.empty(self.N, int)
        for s in range(14):
            for o in range(nr + 1):
                i = (s * nr + o) if s % 2 == 0 else ((s + 1) * nr - o)
                idx[i % self.N] = srf[s * nv + rim[o]]
        assert len(np.unique(idx)) == self.N
        self.rim, self.th = idx, 2 * PI * np.arange(self.N) / self.N
        self.phi = self.th + marking / 7 * np.sin(7 * self.th)
        self.anchors = np.arange(0, (nr // 2 if half else nr) + 1, nr // q)

    def _jumps(self, pol, npol, side):
        """Potentials that jump by a constant c_s across each glued side: a basis of the periods."""
        nv, link = self.nv, {}
        for s in range(1, 14, 2):
            e = np.eye(7)[(s - 1) // 2]
            for v in side:
                a, b = pol[s * nv + v], pol[self.across[s] * nv + v]
                link.setdefault(a, []).append((b, -e))
                link.setdefault(b, []).append((a, e))
        val, closed = {}, [np.zeros(7)]
        for c0 in sorted(link):
            if c0 in val:
                continue
            val[c0], todo = np.zeros(7), [c0]
            while todo:
                a = todo.pop()
                for b, d in link[a]:
                    if b in val:
                        closed.append(val[a] + d - val[b])
                    else:
                        val[b] = val[a] + d
                        todo.append(b)
        c = np.zeros((npol, 7))
        for a, v in val.items():
            c[a] = v
        sv, vt = np.linalg.svd(np.unique(np.array(closed), axis=0))[1:]
        out = c @ vt[(sv > 1e-9).sum():].T                  # jumps consistent around the corners
        out[np.abs(out) < 1e-13] = 0
        return out

    def arc(self, i):
        """Circle distance from boundary point i to all boundary points, in the marking phi."""
        d = np.abs(self.phi - self.phi[i])
        return np.minimum(d, 2 * PI - d)
