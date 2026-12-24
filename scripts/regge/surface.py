"""Triangulated surfaces with boundary: combinatorics, intrinsic flips and starting metrics.

A surface is a half-edge structure.  Half-edge ``h = 3 f + i`` runs from corner ``i`` to corner
``i + 1`` of face ``f``.  A metric is the vector ``x`` of SQUARED edge lengths, one per edge.
Everything (area, distance, constraints) is intrinsic; nothing is embedded in R^3.
"""

from __future__ import annotations

from collections import defaultdict
from itertools import product

import numpy as np
from scipy.spatial import ConvexHull


class Surface:
    """Oriented triangulated surface with one boundary cycle, listed in order in ``rim``."""

    def __init__(self, faces, rim, name="", pos=None):
        faces = np.asarray(faces, dtype=np.int64)
        used = np.unique(faces)
        relabel = -np.ones(faces.max() + 1, dtype=np.int64)
        relabel[used] = np.arange(len(used))
        faces = relabel[faces]
        self.name, self.rim = name, relabel[np.asarray(rim)]
        self.pos = None if pos is None else np.asarray(pos)[used]
        self.org = faces.reshape(-1).copy()
        n = len(self.org)
        self.twin = -np.ones(n, dtype=np.int64)
        self.edge = -np.ones(n, dtype=np.int64)
        lookup = {}
        for h in range(n):
            key = (int(self.org[h]), int(self.org[nxt(h)]))
            assert key not in lookup, "inconsistent orientation or repeated edge"
            lookup[key] = h
        count = 0
        for (a, b), h in lookup.items():
            t = lookup.get((b, a), -1)
            self.twin[h] = t
            if self.edge[h] < 0:
                self.edge[h] = count
                if t >= 0:
                    self.edge[t] = count
                count += 1
        self.n_edges, self.n_verts = count, len(used)
        self.check()

    @property
    def faces(self):
        return self.org.reshape(-1, 3)

    @property
    def n_rim(self):
        return len(self.rim)

    @property
    def genus(self):
        chi = self.n_verts - self.n_edges + len(self.faces)
        assert (1 - chi) % 2 == 0
        return (1 - chi) // 2

    def rim_edges(self):
        """Edge index of the rim edge joining rim[i] and rim[i + 1]."""
        by_pair = {}
        for h in np.flatnonzero(self.twin < 0):
            by_pair[frozenset((int(self.org[h]), int(self.org[nxt(h)])))] = self.edge[h]
        r = self.rim
        return np.array([by_pair[frozenset((int(r[i]), int(r[(i + 1) % len(r)])))]
                         for i in range(len(r))])

    def check(self):
        """One boundary circle, equal to ``rim``; every vertex link connected; surface connected."""
        assert (self.twin < 0).sum() == len(self.rim) == len(set(self.rim.tolist()))
        self.rim_edges()
        self.check_links()

    def check_links(self):
        """Twins consistent, every vertex link connected, surface connected."""
        for h, t in enumerate(self.twin):
            if t >= 0:
                assert self.twin[t] == h and self.edge[t] == self.edge[h]
                assert self.org[t] == self.org[nxt(h)] and self.org[h] == self.org[nxt(t)]
        corners = defaultdict(list)
        for h in range(len(self.org)):
            corners[int(self.org[h])].append(h)
        for hs in corners.values():
            seen, todo = {hs[0]}, [hs[0]]
            while todo:
                h = todo.pop()
                for k in (self.twin[prv(h)], nxt(self.twin[h]) if self.twin[h] >= 0 else -1):
                    if k >= 0 and k not in seen:
                        seen.add(int(k))
                        todo.append(int(k))
            assert len(seen) == len(hs), "vertex link is not connected"
        seen, todo = {0}, [0]
        while todo:
            f = todo.pop()
            for h in range(3 * f, 3 * f + 3):
                if self.twin[h] >= 0 and self.twin[h] // 3 not in seen:
                    seen.add(int(self.twin[h] // 3))
                    todo.append(int(self.twin[h] // 3))
        assert len(seen) == len(self.faces), "surface is not connected"

    def flip(self, x, e, min_area=1e-9):
        """Replace edge ``e`` by the other diagonal of its flat quadrilateral, in place.

        The metric does not change at all (same points, same distances); only the coordinates
        used to describe it do.  Returns False, changing nothing, when the quad is not convex.
        """
        hs = np.flatnonzero(self.edge == e)
        if len(hs) != 2 or hs[0] // 3 == hs[1] // 3:
            return False
        h, t = int(hs[0]), int(hs[1])
        hn, hp, tn, tp = nxt(h), prv(h), nxt(t), prv(t)
        s = [np.sqrt(x[self.edge[k]]) for k in (h, hn, hp, tn, tp)]
        # h runs a -> b with apex c on the left; t runs b -> a with apex d on the right
        cx = (s[0] ** 2 + s[2] ** 2 - s[1] ** 2) / (2 * s[0])
        dx = (s[0] ** 2 + s[3] ** 2 - s[4] ** 2) / (2 * s[0])
        cy = np.sqrt(max(s[2] ** 2 - cx ** 2, 0.0))
        dy = -np.sqrt(max(s[3] ** 2 - dx ** 2, 0.0))
        left = cx * dy - cy * dx              # a on the proper side of cd
        right = (cx - s[0]) * dy - cy * (dx - s[0])
        if min(-left, right) < 2 * min_area:
            return False
        a, b, c, d = (int(self.org[k]) for k in (h, t, hp, tp))
        # keep the triangulation simplicial: no loop, no second edge between c and d
        nxts = self.org[np.arange(len(self.org)) // 3 * 3 + (np.arange(len(self.org)) + 1) % 3]
        if c == d or ((self.org == c) & (nxts == d)).any() or ((self.org == d) & (nxts == c)).any():
            return False
        ring = [(hp, c, a), (tn, a, d), (tp, d, b), (hn, b, c)]
        old = [(int(self.twin[k]), int(self.edge[k])) for k, _, _ in ring]
        where = {k: i for i, (k, _, _) in enumerate(ring)}
        f, g = 3 * (h // 3), 3 * (t // 3)
        # new faces (c, a, d) and (d, b, c); half-edges f+2 = d->c and g+2 = c->d
        self.org[f:f + 3] = (c, a, d)
        self.org[g:g + 3] = (d, b, c)
        slot = [f, f + 1, g, g + 1]
        for i, (tw, ed) in enumerate(old):
            tw = slot[where[tw]] if tw in where else tw
            self.twin[slot[i]], self.edge[slot[i]] = tw, ed
            if tw >= 0:
                self.twin[tw] = slot[i]
        self.twin[f + 2], self.twin[g + 2] = g + 2, f + 2
        self.edge[f + 2] = self.edge[g + 2] = e
        x[e] = (cx - dx) ** 2 + (cy - dy) ** 2
        return True

    def delaunay(self, x, limit=5000):
        """Flip edges until the triangulation is intrinsically Delaunay (metric unchanged)."""
        todo, n = list(range(self.n_edges)), 0
        while todo and limit > 0:
            limit -= 1
            e = todo.pop()
            hs = np.flatnonzero(self.edge == e)
            if len(hs) != 2:
                continue
            tot = 0.0
            for h in hs:
                a, b, c = (x[self.edge[k]] for k in (h, nxt(h), prv(h)))
                tot += np.arccos(np.clip((b + c - a) / (2 * np.sqrt(b * c)), -1, 1))
            if tot > np.pi + 1e-7 and self.flip(x, e):
                n += 1
                for h in hs:
                    todo += [int(self.edge[k]) for k in range(3 * (h // 3), 3 * (h // 3) + 3)
                             if self.edge[k] != e]
        return n

    def copy(self):
        new = object.__new__(Surface)
        new.__dict__.update(self.__dict__)
        for k in ("org", "twin", "edge"):
            setattr(new, k, getattr(self, k).copy())
        return new


def nxt(h):
    return h - 2 if h % 3 == 2 else h + 1


def prv(h):
    return h + 2 if h % 3 == 0 else h - 1


def subdivide(surf, x):
    """Split every triangle into four through edge midpoints.  The metric is unchanged."""
    nv, faces, side = surf.n_verts, [], {}
    for f, tri in enumerate(surf.faces):
        a, b, c = (int(v) for v in tri)
        e = [int(surf.edge[3 * f + i]) for i in range(3)]
        m = [nv + k for k in e]
        faces += [(a, m[0], m[2]), (m[0], b, m[1]), (m[2], m[1], c), (m[0], m[1], m[2])]
        for i, (u, v) in enumerate(((a, b), (b, c), (c, a))):
            side[frozenset((u, m[i]))] = side[frozenset((v, m[i]))] = x[e[i]] / 4
            side[frozenset((m[(i + 1) % 3], m[(i + 2) % 3]))] = x[e[i]] / 4
    rim = []
    for v, e in zip(surf.rim, surf.rim_edges()):
        rim += [int(v), nv + int(e)]
    new = Surface(faces, rim, surf.name)          # all labels used, so labels are kept
    return new, lengths_from(new, lambda u, v: side[frozenset((u, v))])


def split_rim(surf, x, m):
    """Cut each rim edge into ``m`` equal parts by a fan from the opposite corner."""
    faces, val, rim_pts, nv = [], {}, {}, surf.n_verts
    pairs = {}
    multi = len({frozenset((int(surf.org[h]), int(surf.org[nxt(h)]))) for h in
                 range(len(surf.org))}) < surf.n_edges
    if multi:
        raise ValueError("split_rim needs a simplicial surface; subdivide first")
    for h in range(len(surf.org)):
        pairs[frozenset((int(surf.org[h]), int(surf.org[nxt(h)])))] = x[surf.edge[h]]
    val.update(pairs)
    for f in range(len(surf.faces)):
        hb = [h for h in range(3 * f, 3 * f + 3) if surf.twin[h] < 0]
        if not hb:
            faces.append(tuple(surf.faces[f]))
            continue
        if len(hb) > 1:
            raise ValueError("face with two rim edges")
        h = hb[0]
        a, b, c = (int(surf.org[k]) for k in (h, nxt(h), prv(h)))
        ab, bc, ca = (x[surf.edge[k]] for k in (h, nxt(h), prv(h)))
        pts = [a] + list(range(nv, nv + m - 1)) + [b]
        nv += m - 1
        rim_pts[(a, b)] = pts
        rim_pts[(b, a)] = pts[::-1]
        for j in range(m):
            faces.append((pts[j], pts[j + 1], c))
            val[frozenset((pts[j], pts[j + 1]))] = ab / m ** 2
            t = j / m
            if j:
                val[frozenset((pts[j], c))] = (1 - t) * ca + t * bc - t * (1 - t) * ab
    rim = []
    for i, v in enumerate(surf.rim):
        rim += rim_pts[(int(v), int(surf.rim[(i + 1) % surf.n_rim]))][:-1]
    new = Surface(faces, rim, surf.name)
    return new, lengths_from(new, lambda u, v: val[frozenset((u, v))])


def refine_rim(surf, x):
    """The same metric with every rim edge cut into four equal parts."""
    rim_sides = (surf.twin.reshape(-1, 3) < 0).sum(1)
    if rim_sides.max() <= 1:
        return split_rim(surf, x, 4)
    return subdivide(*subdivide(surf, x))


def lengths_from(surf, fn):
    x = np.zeros(surf.n_edges)
    for h in range(len(surf.org)):
        x[surf.edge[h]] = fn(int(surf.org[h]), int(surf.org[nxt(h)]))
    return x


# ------------------------------------------------------------------ hemisphere with handles

def hemisphere_points(n, density=1.0):
    pts = [(np.cos(t), np.sin(t), 0.0) for t in 2 * np.pi * np.arange(n) / n]
    rows = max(2, round(density * n / 4 * 2 / np.sqrt(3)))
    for k in range(1, rows):
        lat = np.pi / 2 * k / rows
        m = max(3, round(density * n * np.cos(lat)))
        shift = 0.5 * (k % 2)
        pts += [(np.cos(lat) * np.cos(t), np.cos(lat) * np.sin(t), np.sin(lat))
                for t in 2 * np.pi * (np.arange(m) + shift) / m]
    pts.append((0.0, 0.0, 1.0))
    return np.array(pts)


def hemisphere(n, density=1.0):
    """Spherical Delaunay triangulation of the round hemisphere with n rim vertices."""
    p = hemisphere_points(n, density)
    mirror = p[n:] * np.array([1, 1, -1])
    hull = ConvexHull(np.vstack([p, mirror])).simplices
    faces = []
    for tri in hull:
        if (tri < len(p)).all() and not (tri < n).all():
            a, b, c = tri
            if np.linalg.det(p[[a, b, c]]) < 0:
                b, c = c, b
            faces.append((a, b, c))
    return faces, p


def arc(p, q):
    return np.arccos(np.clip(p @ q, -1, 1))


def with_handles(n, genus, density=1.0, seed=0):
    """Round hemisphere with ``genus`` handles: 2g triangles removed, g tubes glued in.

    The tubes start long enough to give no shortcut, so the start is a feasible filling.
    """
    faces, p = hemisphere(n, density)
    if genus == 0:
        s = Surface(faces, range(n), f"hemisphere N={n}", p)
        return s, lengths_from(s, lambda u, v: arc(s.pos[u], s.pos[v]) ** 2)
    rng = np.random.default_rng(seed)
    inner = [f for f in range(len(faces)) if min(faces[f]) >= n]
    holes, tries = [], 0
    while len(holes) < 2 * genus:
        tries += 1
        if tries > 5000:
            raise ValueError("mesh too coarse for this many handles")
        if tries % 100 == 0:
            holes = []
        f = int(rng.choice(inner))
        if all(not set(faces[f]) & set(faces[g]) for g in holes):
            holes.append(f)
    keep = [t for f, t in enumerate(faces) if f not in set(holes)]
    pos, extra, val = list(p), [], {}
    for k in range(genus):
        A, B = faces[holes[2 * k]], faces[holes[2 * k + 1]]
        B = (B[0], B[2], B[1])                      # reversed, so the tube is oriented
        reach = max(arc(p[a], p[b]) for a, b in zip(A, B))
        mid = []
        for a, b in zip(A, B):
            mid.append(len(pos))
            q = p[a] + p[b]
            pos.append(1.35 * q / max(np.linalg.norm(q), 1e-9))
        w = np.mean([arc(p[A[i]], p[A[i - 1]]) for i in range(3)])
        for lo, hi in ((A, mid), (mid, B)):
            for i in range(3):
                j = (i + 1) % 3
                extra += [(lo[i], lo[j], hi[j]), (lo[i], hi[j], hi[i])]
                val[frozenset((lo[i], hi[i]))] = (0.55 * reach + w) ** 2
                val[frozenset((lo[i], hi[j]))] = (0.55 * reach + w) ** 2 + w ** 2
                val[frozenset((mid[i], mid[j]))] = w ** 2
    s = Surface(keep + extra, range(n), f"hemisphere + {genus} handles N={n}", pos)
    used = np.unique(np.array(keep + extra))

    def side(u, v):
        key = frozenset((int(used[u]), int(used[v])))
        return val[key] if key in val else arc(pos[used[u]], pos[used[v]]) ** 2
    return s, lengths_from(s, side)


# ------------------------------------------------------- symmetric closed surfaces, one star out

def remove_star(faces, v, name):
    """Remove the open star of ``v``; its link becomes the boundary circle."""
    star = [t for t in faces if v in t]
    follow = {}
    for t in star:
        i = t.index(v)
        follow[t[(i + 1) % 3]] = t[(i + 2) % 3]
    rim = [star[0][(star[0].index(v) + 1) % 3]]
    while len(rim) < len(star):
        rim.append(follow[rim[-1]])
    return Surface([t for t in faces if v not in t], rim, name)


def fermat(n):
    """Regular triangulation of the Fermat curve x^n + y^n = z^n (genus (n-1)(n-2)/2).

    Vertices a_i, b_j, c_k with i, j, k mod n; triangles with i+j+k = 0 (one orientation) and
    i+j+k = 1 (the other).  The edge graph is K_{n,n,n}; n = 4 is Dyck's genus 3 surface.
    """
    faces = []
    for i, j in product(range(n), repeat=2):
        faces.append((i, n + j, 2 * n + (-i - j) % n))
        faces.append((i, 2 * n + (1 - i - j) % n, n + j))
    return faces


def hurwitz(q):
    """The {3,7} triangulation with group PSL(2, q): q = 7 Klein quartic, q = 8 Macbeath."""
    if q == 7:
        add, mul = (lambda a, b: (a + b) % 7), (lambda a, b: a * b % 7)
        neg = lambda a: -a % 7                                            # noqa: E731
    else:
        def mul(a, b):
            r = 0
            for i in range(3):
                if b >> i & 1:
                    r ^= a << i
            for i in (4, 3):
                if r >> i & 1:
                    r ^= 0b1011 << (i - 3)
            return r
        add, neg = (lambda a, b: a ^ b), (lambda a: a)

    def canon(m):
        return min(m, tuple(neg(t) for t in m))

    def times(m, k):
        a, b, c, d = m
        e, f, g, h = k
        return canon((add(mul(a, e), mul(b, g)), add(mul(a, f), mul(b, h)),
                      add(mul(c, e), mul(d, g)), add(mul(c, f), mul(d, h))))
    group = sorted({canon(m) for m in product(range(q), repeat=4)
                    if add(mul(m[0], m[3]), neg(mul(m[1], m[2]))) == 1})
    one = canon((1, 0, 0, 1))

    def order(m):
        k, t = 1, m
        while t != one:
            t, k = times(t, m), k + 1
        return k
    twos = [m for m in group if order(m) == 2]
    threes = [m for m in group if order(m) == 3]
    r, s = next((r, s) for r in threes for s in twos if order(times(r, s)) == 7)
    # darts = group elements; r turns inside a face, s crosses an edge, r s turns at a vertex
    turn = times(s, r)
    vert, nv = {}, 0
    for m in group:
        if m not in vert:
            t = m
            while t not in vert:
                vert[t] = nv
                t = times(t, turn)
            nv += 1
    faces, done = [], set()
    for m in group:
        if m not in done:
            orbit = [m, times(m, r), times(times(m, r), r)]
            done.update(orbit)
            faces.append(tuple(vert[t] for t in orbit))
    return faces


def symmetric(kind, level):
    """A symmetric closed surface minus a vertex star, refined ``level`` times.

    Start metric: equilateral with side 2 pi / N, except that interior edges are longer.
    """
    table = {"F3": (lambda: fermat(3), "Fermat cubic"), "F4": (lambda: fermat(4), "Dyck / F4"),
             "F5": (lambda: fermat(5), "Fermat quintic"),
             "Klein": (lambda: hurwitz(7), "Klein quartic"),
             "Macbeath": (lambda: hurwitz(8), "Macbeath")}
    build, label = table[kind]
    s = remove_star(build(), 0, label)
    h = 2 * np.pi / s.n_rim
    x = np.full(s.n_edges, max(h, 1.6) ** 2)
    x[s.rim_edges()] = h ** 2
    for _ in range(level):
        s, x = subdivide(s, x)
    s.name = f"{label} N={s.n_rim}"
    return s, x
