"""A triangle mesh of the genus-3 holomorphic curve C = X cap {z3 = 0} in the Fermat K3.

    C = { z0^4 + z1^4 + z2^4 = 0 } in CP^2.

Construction. u = (z1/z0)^4 maps C to the u-sphere, branched over 0, -1 and infinity; it is the
quotient by (Z/4)^2 acting on (z1, z2). The closed upper half u-plane is the conformal image of
an equilateral triangle T (Schwarz-Christoffel, z(u) = integral of t^(-2/3)(1+t)^(-2/3) dt).
C is then 16 lifts of T over the upper half plane and their 16 complex conjugates, glued along
their edges: 32 big triangles, 8 meeting at each of the 12 branch points.

u(z) is found by integrating du/dz = u^(2/3)(1+u)^(2/3) from the centre of T on the third of T
nearest the vertex u = 0, and by the order-3 symmetry u -> -1 - 1/u on the other two thirds.

Metrics. Edge lengths come from a Kaehler potential on CP^3 (Fubini-Study or one of the
balanced K3 metrics of k3.py) evaluated at the edge midpoint, with ds^2 = 2 g(dz, dz).
"""
from __future__ import annotations

import math
import sys
from pathlib import Path

import numpy as np
from scipy.spatial import cKDTree

sys.path.insert(0, str(Path(__file__).parent))
import k3  # noqa: E402

BETA = math.gamma(1 / 3) ** 2 / math.gamma(2 / 3)     # side of T: B(1/3, 1/3)
W3 = np.exp(1j * math.pi / 3)
ZC = BETA * (1 + W3) / 3
ROT = np.exp(2j * math.pi / 3)


def ode_u(z: np.ndarray, steps: int = 400) -> np.ndarray:
    """u(z) for z in the third of T nearest 0, by RK4 along the segment from the centre."""
    f = lambda u: u ** (2 / 3) * (1 + u) ** (2 / 3)   # noqa: E731
    u = np.full(z.shape, np.exp(2j * math.pi / 3))
    h = (z - ZC) / steps
    for _ in range(steps):
        k1 = f(u)
        k2 = f(u + h * k1 / 2)
        k3_ = f(u + h * k2 / 2)
        k4 = f(u + h * k3_)
        u = u + h * (k1 + 2 * k2 + 2 * k3_ + k4) / 6
    return u


def u_of_z(z: np.ndarray) -> np.ndarray:
    """Conformal map T -> closed upper half plane; vertex BETA (u = infinity) gives inf."""
    verts = np.array([0, BETA, BETA * W3])
    near = np.argmin(np.abs(z[:, None] - verts[None, :]), 1)
    u = np.empty(z.shape, complex)
    # rho(z) = ZC + ROT (z - ZC) maps 0 -> BETA -> BETA W3 -> 0, and u(rho z) = mu(u(z)),
    # mu(u) = -1 - 1/u. A point near vertex m is rho^m of a point near 0.
    for m in range(3):
        sel = near == m
        z0 = ZC + ROT ** (-m) * (z[sel] - ZC)
        v = np.where(np.abs(z0) < 1e-12, 0, ode_u(np.where(np.abs(z0) < 1e-12, 1e-3, z0)))
        for _ in range(m):
            with np.errstate(divide="ignore", invalid="ignore"):
                v = np.where(v == 0, np.inf, -1 - 1 / v)
        u[sel] = v
    return u


def tri_grid(n: int):
    ij = [(i, j) for j in range(n + 1) for i in range(n + 1 - j)]
    idx = {p: a for a, p in enumerate(ij)}
    F = []
    for j in range(n):
        for i in range(n - j):
            F.append((idx[i, j], idx[i + 1, j], idx[i, j + 1]))
            if i + j < n - 1:
                F.append((idx[i + 1, j], idx[i + 1, j + 1], idx[i, j + 1]))
    ij = np.array(ij, float)
    z = (ij[:, 0] * BETA + ij[:, 1] * BETA * W3) / n
    on_edge = (ij[:, 0] == 0) | (ij[:, 1] == 0) | (ij.sum(1) == n)
    return z, np.array(F), on_edge


def lifts(u: np.ndarray):
    """The 16 points of C over each u in the closed upper half plane, as (16, P, 3)."""
    fin = np.isfinite(u)
    uu = np.where(fin, u, 1.0)
    uu = np.where((np.imag(uu) == 0), np.real(uu) + 0j, uu)      # imaginary part +0.0
    r = np.abs(uu) ** 0.25 * np.exp(1j * np.arctan2(np.imag(uu) + 0.0, np.real(uu)) / 4)
    w = -1 - uu
    th = np.arctan2(np.imag(w), np.real(w))
    th = np.where((np.imag(w) == 0) & (np.real(w) < 0), -math.pi, th)
    q = np.abs(w) ** 0.25 * np.exp(1j * th / 4)
    out = []
    for a in range(4):
        for b in range(4):
            P = np.stack([np.ones_like(r), 1j ** a * r, 1j ** b * q], -1)
            inf = np.stack([np.zeros_like(r), 1j ** a * np.exp(1j * math.pi / 4) * np.ones_like(r),
                            1j ** b * np.ones_like(r)], -1)
            P = np.where(fin[:, None], P, inf)
            out.append(P / np.linalg.norm(P, axis=1, keepdims=True))
    return np.array(out)


def phase_key(P):
    """Phase-invariant real coordinates of unit vectors (entries of z z^*)."""
    a = [np.abs(P[:, i]) ** 2 for i in range(3)]
    c = [P[:, i] * P[:, j].conj() for i, j in ((0, 1), (0, 2), (1, 2))]
    return np.stack(a + [x.real for x in c] + [x.imag for x in c], 1)


class Mesh:
    def __init__(self, n: int = 32):
        z, Ft, on_edge = tri_grid(n)
        u = u_of_z(z)
        u = np.where(on_edge & np.isfinite(u), np.real(u) + 0j, u)   # edges of T are real
        L = lifts(u)                                   # (16, P, 3)
        pts = [L[c] for c in range(16)] + [L[c].conj() for c in range(16)]
        tris = [Ft for _ in range(16)] + [Ft[:, ::-1] for _ in range(16)]
        self.patch = np.repeat(np.arange(32), len(Ft))   # which lift each triangle is in
        allp = np.concatenate(pts)
        offs = np.arange(32) * len(z)
        key = phase_key(allp)
        tree = cKDTree(key)
        parent = np.arange(len(allp))

        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a
        for a, b in tree.query_pairs(1e-9):
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[max(ra, rb)] = min(ra, rb)
        roots = np.array([find(a) for a in range(len(allp))])
        uniq, inv = np.unique(roots, return_inverse=True)
        self.P = allp[uniq]                              # unit vectors in C^3
        self.F = np.concatenate([inv[T + o] for T, o in zip(tris, offs)])
        self.u_of_vertex = np.concatenate([u] * 16 + [u.conj()] * 16)[uniq]
        self._edges()

    def _edges(self):
        F = self.F
        e = np.sort(np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]), 1)
        self.E, inv, cnt = np.unique(e, axis=0, return_inverse=True, return_counts=True)
        self.FE = inv.reshape(3, -1).T                    # face -> edge ids (01, 12, 20)
        self.edge_face_count = cnt

    def euler(self):
        return len(self.P) - len(self.E) + len(self.F)

    # ---------- metrics ----------
    def edge_lengths(self, G=None, E=None, k=1, block=20000):
        return pair_lengths(self.P, self.E, G, E, k, block)

    def face_areas(self, el):
        a, b, c = (el[self.FE[:, i]] for i in range(3))
        s = (a + b + c) / 2
        return np.sqrt(np.maximum(s * (s - a) * (s - b) * (s - c), 0))

    def angle_defects(self, el):
        """Gaussian curvature as angle defect per vertex (sum is 2 pi chi exactly)."""
        a, b, c = (el[self.FE[:, i]] for i in range(3))   # opposite vertices 2, 0, 1
        def ang(x, y, opp):
            return np.arccos(np.clip((x ** 2 + y ** 2 - opp ** 2) / (2 * x * y), -1, 1))
        F = self.F
        tot = np.zeros(len(self.P))
        np.add.at(tot, F[:, 0], ang(a, c, b))   # at v0: edges 01 (a) and 20 (c), opposite 12
        np.add.at(tot, F[:, 1], ang(a, b, c))
        np.add.at(tot, F[:, 2], ang(b, c, a))
        return 2 * math.pi - tot


def to_c4(P):
    return np.concatenate([P, np.zeros((len(P), 1), complex)], 1) if P.shape[1] == 3 else P


def pair_lengths(P, pairs, G=None, E=None, k=1, block=20000):
    """Kaehler length of the chord between P[i] and P[j], metric at the midpoint."""
    P4 = to_c4(P)
    out = np.empty(len(pairs))
    for a in range(0, len(pairs), block):
        pr = pairs[a:a + block]
        p, q = P4[pr[:, 0]], P4[pr[:, 1]]
        i0 = np.argmax(np.abs(p), 1)
        r = np.arange(len(pr))
        p = p / p[r, i0][:, None]
        q = q / q[r, i0][:, None]
        d, m = q - p, (p + q) / 2
        if G is None:
            s, D, Gm, kk = m, np.broadcast_to(np.eye(4), (len(m), 4, 4)).astype(complex), \
                np.eye(4), 1
        else:
            s, D = k3.eval_sections(m, E)
            Gm, kk = G, k
        g, _ = k3.ambient_hessian(s, D, Gm, kk)
        q2 = np.real(np.einsum("pn,pnm,pm->p", d.conj(), g, d))
        out[a:a + block] = np.sqrt(2 * np.maximum(q2, 0))
    return out
