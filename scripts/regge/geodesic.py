"""Exact shortest paths on a piecewise-flat surface, with derivatives in squared edge lengths.

A shortest path is a chain of straight segments joined at vertices.  From every rim vertex and
every interior vertex of cone angle > 2 pi we unfold the faces along visibility cones and record
every straight segment to another vertex up to a length cap.  Dijkstra on that segment graph
gives the exact distance (up to rounding) of any two rim vertices whose distance is below the cap.

Inside a flat triangle with squared sides x_ij, a displacement with barycentric coordinates w
(sum 0) has squared length -(w0 w1 x01 + w1 w2 x12 + w2 w0 x20).  This is LINEAR in x, so a fixed
curve has concave length in x, and the distance, an infimum of such lengths, is concave too.
"""

from __future__ import annotations

import numpy as np
from numba import njit

PI = np.pi


@njit(cache=True)
def face_areas(edge, x):
    """Triangle areas and their gradients in x (order: sides of half-edges 0, 1, 2)."""
    nf = len(edge) // 3
    area, grad = np.zeros(nf), np.zeros((nf, 3))
    for f in range(nf):
        a, b, c = x[edge[3 * f]], x[edge[3 * f + 1]], x[edge[3 * f + 2]]
        s = 2 * (a * b + b * c + c * a) - a * a - b * b - c * c
        if s <= 0:
            area[f] = -1.0
            continue
        r = np.sqrt(s)
        area[f] = r / 4
        grad[f, 0] = (b + c - a) / (4 * r)
        grad[f, 1] = (c + a - b) / (4 * r)
        grad[f, 2] = (a + b - c) / (4 * r)
    return area, grad


@njit(cache=True)
def cone_angles(org, edge, x, nv):
    ang = np.zeros(nv)
    for h in range(len(org)):
        f = 3 * (h // 3)
        i = h - f
        a, b, c = x[edge[h]], x[edge[f + (i + 1) % 3]], x[edge[f + (i + 2) % 3]]
        cs = (a + c - b) / (2 * np.sqrt(a * c))
        ang[org[h]] += np.arccos(min(1.0, max(-1.0, cs)))
    return ang


@njit(cache=True)
def _apex(px, py, qx, qy, pr2, qr2):
    """Point r to the right of p -> q with |pr|^2 = pr2 and |qr|^2 = qr2."""
    dx, dy = qx - px, qy - py
    d2 = dx * dx + dy * dy
    t = (pr2 - qr2 + d2) / (2 * d2)
    k = np.sqrt(max(pr2 / d2 - t * t, 0.0))
    return px + t * dx + k * dy, py + t * dy - k * dx


@njit(cache=True)
def _window_dist(px, py, qx, qy, lx, ly, rx, ry):
    """Distance from 0 to the part of segment pq seen inside the cone (r, l)."""
    dx, dy = qx - px, qy - py
    dr, dl = rx * dy - ry * dx, lx * dy - ly * dx
    t0 = -(rx * py - ry * px) / dr if abs(dr) > 1e-300 else 0.0
    t1 = -(lx * py - ly * px) / dl if abs(dl) > 1e-300 else 1.0
    t0, t1 = min(1.0, max(0.0, t0)), min(1.0, max(0.0, t1))
    if t0 > t1:
        t0, t1 = t1, t0
    t = min(t1, max(t0, -(px * dx + py * dy) / (dx * dx + dy * dy)))
    return np.hypot(px + t * dx, py + t * dy)


@njit(cache=True)
def segments(org, twin, edge, x, sources, cap, limit):
    """All straight vertex-to-vertex segments of length <= cap from the given sources.

    Returns arrays (source, target, start half-edge, target x, target y, length) and a flag
    that is True when a work limit was hit (the caller must then not trust the result).
    """
    out_i = np.zeros((limit, 3), np.int64)
    out_f = np.zeros((limit, 3))
    n, bad, depth = 0, False, 200000
    st_h = np.zeros(depth, np.int64)
    st = np.zeros((depth, 8))
    origin = np.zeros(depth, np.int64)
    is_src = np.zeros(org.max() + 1, np.bool_)
    is_src[sources] = True
    for h0 in range(len(org)):
        s = org[h0]
        if not is_src[s]:
            continue
        f = 3 * (h0 // 3)
        i = h0 - f
        h1, h2 = f + (i + 1) % 3, f + (i + 2) % 3
        l0, l2 = np.sqrt(x[edge[h0]]), np.sqrt(x[edge[h2]])
        cs = min(1.0, max(-1.0, (l0 * l0 + l2 * l2 - x[edge[h1]]) / (2 * l0 * l2)))
        qx, qy = l2 * cs, l2 * np.sqrt(1 - cs * cs)
        if n + 2 >= limit:
            return out_i[:n], out_f[:n], True
        out_i[n] = (s, org[h1], h0)
        out_f[n] = (l0, 0.0, l0)
        n += 1
        out_i[n] = (s, org[h2], h0)
        out_f[n] = (qx, qy, l2)
        n += 1
        top = 0
        st_h[0] = h1
        st[0] = (l0, 0.0, qx, qy, qx, qy, l0, 0.0)
        top, work = 1, 0
        while top > 0:
            top -= 1
            work += 1
            if work > 400000:
                return out_i[:n], out_f[:n], True
            h = st_h[top]
            px, py, qx, qy, lx, ly, rx, ry = st[top]
            t = twin[h]
            if t < 0 or _window_dist(px, py, qx, qy, lx, ly, rx, ry) > cap:
                continue
            g = 3 * (t // 3)
            j = t - g
            # t runs q -> p; its face has apex a: p -> a is t+1, a -> q is t+2
            pa, aq = g + (j + 1) % 3, g + (j + 2) % 3
            ax, ay = _apex(px, py, qx, qy, x[edge[pa]], x[edge[aq]])
            la = np.hypot(ax, ay)
            cr, cl = rx * ay - ry * ax, ax * ly - ay * lx
            er = 1e-12 * la * np.hypot(rx, ry)
            el = 1e-12 * la * np.hypot(lx, ly)
            if cr >= -er and cl >= -el:
                if la <= cap:
                    if n + 1 >= limit:
                        return out_i[:n], out_f[:n], True
                    out_i[n] = (s, org[aq], h0)
                    out_f[n] = (ax, ay, la)
                    n += 1
            if top + 2 >= depth:
                return out_i[:n], out_f[:n], True
            if cr > er:                                    # right part: edge p -> a
                st_h[top] = pa
                if cl > 0:
                    st[top] = (px, py, ax, ay, ax, ay, rx, ry)
                else:
                    st[top] = (px, py, ax, ay, lx, ly, rx, ry)
                top += 1
            if cl > el:                                    # left part: edge a -> q
                st_h[top] = aq
                if cr > 0:
                    st[top] = (ax, ay, qx, qy, lx, ly, ax, ay)
                else:
                    st[top] = (ax, ay, qx, qy, lx, ly, rx, ry)
                top += 1
    return out_i[:n], out_f[:n], bad


@njit(cache=True)
def _add_piece(edge, x, f, ws, grad):
    """Add d(length)/dx of the straight piece with barycentric displacement ws in face f."""
    e0, e1, e2 = edge[f], edge[f + 1], edge[f + 2]
    c0, c1, c2 = -ws[0] * ws[1], -ws[1] * ws[2], -ws[2] * ws[0]
    d2 = c0 * x[e0] + c1 * x[e1] + c2 * x[e2]
    if d2 <= 1e-26:
        return 0.0
    d = np.sqrt(d2)
    grad[e0] += c0 / (2 * d)
    grad[e1] += c1 / (2 * d)
    grad[e2] += c2 / (2 * d)
    return d


@njit(cache=True)
def add_segment_gradient(org, twin, edge, x, h0, tx, ty, target, grad, tie):
    """March the segment through the faces, adding its length gradient.  Returns its length.

    A segment may graze a vertex; ``tie`` (+1, 0 or -1) says on which side to pass it.
    Returns -1 when the target is missed (then try another ``tie``).
    """
    f = 3 * (h0 // 3)
    i = h0 - f
    h1, h2 = f + (i + 1) % 3, f + (i + 2) % 3
    l0, l2 = np.sqrt(x[edge[h0]]), np.sqrt(x[edge[h2]])
    cs = min(1.0, max(-1.0, (l0 * l0 + l2 * l2 - x[edge[h1]]) / (2 * l0 * l2)))
    px, py, qx, qy = l0, 0.0, l2 * cs, l2 * np.sqrt(1 - cs * cs)
    tol = 1e-7 * (abs(tx) + abs(ty))
    ws = np.zeros(3)
    for (vx, vy, k) in ((px, py, (i + 1) % 3), (qx, qy, (i + 2) % 3)):
        if abs(vx - tx) + abs(vy - ty) < tol:
            ws[i], ws[k] = -1.0, 1.0
            return _add_piece(edge, x, f, ws, grad)
    total, h = 0.0, h1
    old = np.zeros(3)
    old[i] = 1.0
    for _ in range(100000):
        cp, cq = tx * py - ty * px, tx * qy - ty * qx       # cp <= 0 <= cq
        if cq - cp <= 0:
            return -1.0
        u = min(1.0, max(0.0, -cp / (cq - cp)))
        k = h - f
        ws[:] = -old
        ws[k] += 1 - u
        ws[(k + 1) % 3] += u
        total += _add_piece(edge, x, f, ws, grad)
        t = twin[h]
        if t < 0:
            return -1.0
        f = 3 * (t // 3)
        j = t - f
        old[:] = 0.0
        old[j], old[(j + 1) % 3] = u, 1 - u
        pa, aq = f + (j + 1) % 3, f + (j + 2) % 3
        ax, ay = _apex(px, py, qx, qy, x[edge[pa]], x[edge[aq]])
        if org[aq] == target and abs(ax - tx) + abs(ay - ty) < tol:
            ws[:] = -old
            ws[(j + 2) % 3] += 1.0
            return total + _add_piece(edge, x, f, ws, grad)
        if tx * ay - ty * ax > tie * tol * (abs(ax) + abs(ay)):
            qx, qy, h = ax, ay, pa
        else:
            px, py, h = ax, ay, aq
    return -1.0


@njit(cache=True)
def rim_dijkstra(seg_i, seg_len, node, n_rim, n_node):
    """Distances between rim nodes 0..n_rim-1 plus, for each pair, the last segment used."""
    m = len(seg_len)
    start = np.zeros(n_node + 1, np.int64)
    for k in range(m):
        if node[seg_i[k, 1]] >= 0:
            start[node[seg_i[k, 0]] + 1] += 1
    start = np.cumsum(start)
    fill, arcs = start[:-1].copy(), np.zeros(max(start[-1], 1), np.int64)
    for k in range(m):
        if node[seg_i[k, 1]] >= 0:
            a = node[seg_i[k, 0]]
            arcs[fill[a]] = k
            fill[a] += 1
    dist = np.full((n_rim, n_node), np.inf)
    last = np.full((n_rim, n_node), -1)
    for s in range(n_rim):
        d, done = dist[s], np.zeros(n_node, np.bool_)
        d[s] = 0.0
        for _ in range(n_node):
            u, best = -1, np.inf
            for v in range(n_node):
                if not done[v] and d[v] < best:
                    u, best = v, d[v]
            if u < 0:
                break
            done[u] = True
            for p in range(start[u], start[u + 1]):
                k = arcs[p]
                v = node[seg_i[k, 1]]
                if best + seg_len[k] < d[v]:
                    d[v] = best + seg_len[k]
                    last[s, v] = k
    return dist, last


def circle_distance(n):
    k = np.abs(np.arange(n)[:, None] - np.arange(n)[None, :])
    return 2 * PI / n * np.minimum(k, n - k)


class Geodesics:
    """Exact rim-to-rim distances of a metric ``x`` on ``surf``; paths kept for gradients.

    Only straight segments up to ``cap`` are followed, so distances above ``cap`` are not exact.
    They are recorded as the smaller of the chain found and never below ``cap``.
    """

    def __init__(self, surf, x, cap=1.02 * PI, edges_only=False):
        self.surf, self.x = surf, x
        org, twin, edge = surf.org, surf.twin, surf.edge
        if edges_only:
            h = np.arange(len(org))
            nx = np.where(h % 3 == 2, h - 2, h + 1)
            ln = np.sqrt(x[edge])
            px, py = ln, np.zeros(len(h))
            self.seg_i = np.concatenate([np.stack([org, org[nx], h], 1),
                                         np.stack([org[nx], org, -1 - h], 1)])
            self.seg_f = np.concatenate([np.stack([px, py, ln], 1)] * 2)
            nodes = np.arange(surf.n_verts)
        else:
            ang = cone_angles(org, edge, x, surf.n_verts)
            on_rim = np.zeros(surf.n_verts, bool)
            on_rim[surf.rim] = True
            nodes = np.flatnonzero(on_rim | (ang > 2 * PI - 1e-9))
            self.seg_i, self.seg_f, bad = segments(org, twin, edge, x, nodes, cap, 4000000)
            if bad:
                raise RuntimeError("geodesic work limit reached")
        rim = surf.rim
        order = np.concatenate([rim, np.setdiff1d(nodes, rim)])
        self.node = -np.ones(surf.n_verts, np.int64)
        self.node[order] = np.arange(len(order))
        dist, self.last = rim_dijkstra(self.seg_i, self.seg_f[:, 2], self.node, len(rim),
                                       len(order))
        self.dist = dist[:, :len(rim)]
        if not edges_only:
            far = self.dist > cap
            self.dist[far] = np.maximum(cap, np.minimum(self.dist[far], cap))
        self.want = circle_distance(len(rim))

    @property
    def stretch(self):
        """Smallest factor by which lengths must grow to satisfy every rim constraint."""
        off = ~np.eye(len(self.want), dtype=bool)
        return float((self.want[off] / self.dist[off]).max())

    def path_gradient(self, a, b):
        """Gradient in x of the shortest path between rim positions a and b."""
        g, total, v = np.zeros(self.surf.n_edges), 0.0, b
        s = self.surf
        while v != a:
            k = self.last[a, v]
            if k < 0:
                return None, np.inf
            total += self._segment(k, g)
            v = self.node[self.seg_i[k, 0]]
        return g, total

    def _segment(self, k, g):
        s, h0 = self.surf, self.seg_i[k, 2]
        if h0 < 0 or self.seg_f[k, 1] == 0.0:
            e = s.edge[h0 if h0 >= 0 else -1 - h0]
            g[e] += 0.5 / np.sqrt(self.x[e])
            return np.sqrt(self.x[e])
        for tie in (0.0, 1.0, -1.0):
            part = np.zeros_like(g)
            d = add_segment_gradient(s.org, s.twin, s.edge, self.x, h0, self.seg_f[k, 0],
                                     self.seg_f[k, 1], self.seg_i[k, 1], part, tie)
            if d > 0 and abs(d - self.seg_f[k, 2]) < 1e-7:
                g += part
                return d
        return np.nan            # no cut from this curve; its length still counts in dist

    def tight_paths(self, slack):
        """Gradients and targets of all near-critical curves joining two rim vertices.

        Includes the shortest path of each pair and every straight segment between rim vertices
        (other homotopy classes), when shorter than (1 + slack) times the required distance.
        """
        rows, rhs = [], []
        n = len(self.want)
        for a in range(n):
            for b in range(a + 1, n):
                if self.dist[a, b] < (1 + slack) * self.want[a, b]:
                    g, d = self.path_gradient(a, b)
                    if g is not None and np.isfinite(d):
                        rows.append(g)
                        rhs.append(self.want[a, b] - d / 2)
        i, j = self.node[self.seg_i[:, 0]], self.node[self.seg_i[:, 1]]
        ok = np.flatnonzero((i < j) & (j < n) & (j >= 0) & (i >= 0))
        ok = ok[self.seg_f[ok, 2] < (1 + slack) * self.want[i[ok], j[ok]]]
        for k in ok:
            if self.last[i[k], j[k]] == k:
                continue
            g = np.zeros(self.surf.n_edges)
            d = self._segment(k, g)
            if not np.isfinite(d):
                continue
            rows.append(g)
            rhs.append(self.want[i[k], j[k]] - d / 2)
        return rows, rhs
