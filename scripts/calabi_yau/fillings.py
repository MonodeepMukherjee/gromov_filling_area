"""Gromov fillings cut out of the genus-3 curve C: Omega = C minus a disk D.

Omega has genus 3 and one boundary circle. It is a Gromov filling of its boundary when no path
through Omega is shorter than the boundary arc between its ends. Its normalised area is

    R = 2 pi Area(Omega) / L^2        (L = boundary length),

the area after scaling L to 2 pi, divided by the hemisphere's 2 pi. The conjecture says R >= 1
for every valid filling.

D = {f < eps} for a distance function f on the mesh: f = d(p, .) gives geodesic disks; f =
d(T, .) for a geodesic tree T gives thin slits around T. Inside each triangle everything is done
in the flat layout given by the edge lengths, so clipped areas and boundary lengths are exact for
the piecewise flat metric. Distances in Omega come from a graph (mesh edges, boundary segments,
straight lines across clipped triangles and across unfolded triangle pairs), which can only
overestimate them, so very small shortcuts can be missed. Pairs of boundary points less than
8 mesh edges apart are not tested: there the discrete boundary's zig-zag dominates.
"""
from __future__ import annotations

import math

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra


def layout(el, FE):
    """2D coordinates of each triangle's vertices: v0 at 0, v1 on the x axis."""
    a, b, c = (el[FE[:, i]] for i in range(3))          # |v0v1|, |v1v2|, |v2v0|
    x2 = (a ** 2 + c ** 2 - b ** 2) / (2 * a)
    y2 = np.sqrt(np.maximum(c ** 2 - x2 ** 2, 0))
    X = np.zeros((len(a), 3, 2))
    X[:, 1, 0] = a
    X[:, 2] = np.stack([x2, y2], 1)
    return X


class Surface:
    """A mesh with a metric, ready for distance queries and filling tests."""

    def __init__(self, mesh, el):
        self.m, self.el = mesh, el
        self.X = layout(el, mesh.FE)
        self.area = mesh.face_areas(el)
        self.nv = len(mesh.P)
        self.G = self._graph()

    def _graph(self):
        m = self.m
        i, j, w = [m.E[:, 0]], [m.E[:, 1]], [self.el]
        # across each interior edge: straight segment between the two opposite vertices when
        # the unfolded quadrilateral is convex
        o, d = self._diagonals()
        i.append(o)
        j.append(d[0])
        w.append(d[1])
        self.diag = (o, d[0], d[1], d[2], d[3])
        n = self.nv
        I, J, W = (np.concatenate(x) for x in (i, j, w))
        A = coo_matrix((np.r_[W, W], (np.r_[I, J], np.r_[J, I])), shape=(n, n)).tocsr()
        return A

    def _diagonals(self):
        m = self.m
        # face pairs sharing each edge
        fe = m.FE.ravel()
        order = np.argsort(fe, kind="stable")
        fs = (order // 3)
        pos = (order % 3)
        e_sorted = fe[order]
        first = np.r_[True, e_sorted[1:] != e_sorted[:-1]]
        idx = np.flatnonzero(first)
        f1, f2 = fs[idx], fs[idx + 1]
        p1, p2 = pos[idx], pos[idx + 1]
        F = m.F
        opp1 = F[f1, (p1 + 2) % 3]
        opp2 = F[f2, (p2 + 2) % 3]
        # unfold: shared edge (a, b) with a = F[f1,p1], b = F[f1,p1+1]
        la = self.el
        e = e_sorted[idx]
        L = la[e]
        a_o1 = la[m.FE[f1, (p1 + 2) % 3]]          # edge (opp1, a) in f1: edge index p1+2
        b_o1 = la[m.FE[f1, (p1 + 1) % 3]]
        # in f2 the shared edge is traversed (b, a); its vertex a is F[f2, p2+1]
        a_o2 = la[m.FE[f2, (p2 + 1) % 3]]
        b_o2 = la[m.FE[f2, (p2 + 2) % 3]]
        def apex(da, db, sgn):
            x = (L ** 2 + da ** 2 - db ** 2) / (2 * L)
            y = np.sqrt(np.maximum(da ** 2 - x ** 2, 0))
            return x, sgn * y
        x1, y1 = apex(a_o1, b_o1, 1)
        x2, y2 = apex(a_o2, b_o2, -1)
        # segment crosses the shared edge (0..L on x axis) at x = x1 + (x2-x1) * y1/(y1-y2)
        t = y1 / np.maximum(y1 - y2, 1e-300)
        xc = x1 + (x2 - x1) * t
        ok = (xc > 0) & (xc < L)
        dist = np.hypot(x1 - x2, y1 - y2)
        assert np.array_equal(e, np.arange(len(m.E)))
        self.edge_faces = np.stack([f1, f2], 1)
        return opp1[ok], (opp2[ok], dist[ok], f1[ok], f2[ok])

    def dist_from(self, src):
        return dijkstra(self.G, directed=False, indices=np.atleast_1d(src), min_only=True)

    def path(self, p, q):
        d, pred = dijkstra(self.G, directed=False, indices=p, return_predecessors=True)
        out = [q]
        while out[-1] != p:
            out.append(pred[out[-1]])
        return np.array(out[::-1]), d

    # ---------------------------------------------------------------
    def filling(self, f, eps, n_src=120, want_geometry=False, a_min=None):
        """Test Omega = {f >= eps}. Returns a dict with R, L, area, shortcut ratio S."""
        m, X = self.m, self.X
        F, FE = m.F, m.FE
        val = f[F]                                       # (nf, 3)
        keep = val >= eps
        nk = keep.sum(1)
        # iso nodes on cut edges
        ev = f[m.E]
        cut = (ev[:, 0] >= eps) != (ev[:, 1] >= eps)
        iso_id = -np.ones(len(m.E), int)
        iso_id[cut] = self.nv + np.arange(cut.sum())
        n_nodes = self.nv + cut.sum()
        t = np.zeros(len(m.E))
        t[cut] = (eps - ev[cut, 0]) / (ev[cut, 1] - ev[cut, 0])
        full = nk == 3
        part = (nk > 0) & (nk < 3)
        res = {"eps": float(eps)}
        if part.sum() == 0:
            return res | {"valid": False, "reason": "no boundary"}
        # polygons of Omega in partial faces: list of (node ids, 2D points)
        PI, PJ, PW = [], [], []
        area = self.area[full].sum()
        seg_a, seg_b, seg_len = [], [], []
        polys = []
        for fi in np.flatnonzero(part):
            nodes, pts = [], []
            for c in range(3):
                v, w = c, (c + 1) % 3
                if keep[fi, v]:
                    nodes.append(F[fi, v])
                    pts.append(X[fi, v])
                eid = FE[fi, c]
                if iso_id[eid] >= 0:
                    a_, b_ = m.E[eid]
                    tt = t[eid] if F[fi, v] == a_ else 1 - t[eid]
                    nodes.append(iso_id[eid])
                    pts.append(X[fi, v] + tt * (X[fi, w] - X[fi, v]))
            pts = np.array(pts)
            xs, ys = pts[:, 0], pts[:, 1]
            area += 0.5 * abs(np.dot(xs, np.roll(ys, -1)) - np.dot(ys, np.roll(xs, -1)))
            k = len(nodes)
            for a_ in range(k):
                for b_ in range(a_ + 1, k):
                    PI.append(nodes[a_])
                    PJ.append(nodes[b_])
                    PW.append(np.linalg.norm(pts[a_] - pts[b_]))
            isos = [q for q, nd in enumerate(nodes) if nd >= self.nv]
            if len(isos) == 2:
                seg_a.append(nodes[isos[0]])
                seg_b.append(nodes[isos[1]])
                seg_len.append(np.linalg.norm(pts[isos[0]] - pts[isos[1]]))
            if want_geometry:
                polys.append((fi, nodes, pts))
        # graph of Omega: mesh edges with a fully kept face, diagonals across two fully kept
        # faces, and straight segments inside the clipped polygons
        kv = f >= eps
        me = full[self.edge_faces].any(1)
        o, dd, dw, f1, f2 = self.diag
        dk = full[f1] & full[f2]
        I = np.r_[m.E[me, 0], o[dk], PI]
        J = np.r_[m.E[me, 1], dd[dk], PJ]
        W = np.r_[self.el[me], dw[dk], PW]
        A = coo_matrix((np.r_[W, W], (np.r_[I, J], np.r_[J, I])), shape=(n_nodes, n_nodes))
        A = A.tocsr()
        # boundary loop(s)
        seg_a, seg_b, seg_len = map(np.array, (seg_a, seg_b, seg_len))
        L = float(seg_len.sum())
        loops = self._loops(seg_a, seg_b, seg_len)
        res |= {"L": L, "area": float(area), "R": 2 * math.pi * area / L ** 2,
                "n_loops": len(loops)}
        # topology of D: chi(C) = chi(D) + chi(Omega); D must be a disk
        res["chi_D"] = self._chi_D(f, eps)
        if len(loops) != 1 or res["chi_D"] != 1:
            return res | {"valid": False, "reason": "D is not a disk"}
        loop, cum = loops[0]
        nb = len(loop)
        src = np.unique(np.linspace(0, nb - 1, min(n_src, nb)).astype(int))
        D = dijkstra(A, directed=False, indices=loop[src])[:, loop]       # (ns, nb)
        arc = np.abs(cum[src][:, None] - cum[None, :])
        arc = np.minimum(arc, L - arc)
        with np.errstate(divide="ignore", invalid="ignore"):
            ratio = np.where(D > 1e-12, arc / D, 1.0)
        res["S_local"] = float(ratio.max())
        # pairs closer than a_min along the boundary only see the zig-zag of the discrete
        # boundary curve; they are left out of the shortcut ratio S
        a_min = 8 * float(np.mean(self.el)) if a_min is None else a_min
        ratio = np.where(arc >= a_min, ratio, 1.0)
        a_, b_ = np.unravel_index(np.argmax(ratio), ratio.shape)
        res |= {"S": float(ratio.max()), "worst_pair_arc": float(arc[a_, b_]),
                "worst_pair_dist": float(D[a_, b_])}
        if want_geometry:
            res["_geom"] = {"loop": loop, "polys": polys, "full": full, "kv": kv,
                            "worst": (int(loop[src[a_]]), int(loop[b_])), "A": A}
        return res

    def _chi_D(self, f, eps):
        m = self.m
        inside = f < eps
        V = inside.sum()
        Ein = inside[m.E].all(1).sum()
        Fin = inside[m.F].all(1).sum()
        return int(V - Ein + Fin)

    @staticmethod
    def _loops(a, b, w):
        from collections import defaultdict
        adj = defaultdict(list)
        for k, (x, y) in enumerate(zip(a, b)):
            adj[x].append((y, k))
            adj[y].append((x, k))
        used = np.zeros(len(a), bool)
        loops = []
        for k0 in range(len(a)):
            if used[k0]:
                continue
            used[k0] = True
            seq, lens = [a[k0], b[k0]], [w[k0]]
            while True:
                cur, prev = seq[-1], seq[-2]
                nxt = [(y, k) for y, k in adj[cur] if not used[k]]
                if not nxt:
                    break
                y, k = nxt[0]
                used[k] = True
                if y == seq[0]:
                    lens.append(w[k])
                    break
                seq.append(y)
                lens.append(w[k])
            cum = np.r_[0, np.cumsum(lens)[:len(seq) - 1]]
            loops.append((np.array(seq), cum))
        return loops
