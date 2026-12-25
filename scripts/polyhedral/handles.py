#!/usr/bin/env python3
"""Regular skew polyhedra as fillings with handles.

Coxeter's {4,6|3} (30 squares, six at each corner) and {6,4|3} (20 hexagons, four at each corner)
are closed surfaces of genus 6 in R^4.  The map x -> -x acts on them without fixed points and
reverses orientation.  A shortest path from a point to its antipode, together with its mirror
image, is a closed curve; if it separates the surface, each half is an oriented filling of that
curve without shortcuts, here of genus 3.  Relative to the hemisphere its area is

    rho = pi Area / (4 D^2),   D = min_x d(x, -x)   (distances inside the surface).

The metric is flat with corners of negative curvature.  So a shortest antipodal path either runs
through corners, along straight segments found by unfolding, or is a smooth loop, which
`domes._loops` enumerates.

    python3 scripts/polyhedral/handles.py
"""
from __future__ import annotations

import heapq
import itertools
import json
import math

import numpy as np

from domes import OUT, _loops, area


def basis5():
    """Orthonormal basis of the hyperplane sum x = 0 in R^5."""
    B = np.array([[1, -1, 0, 0, 0], [1, 1, -2, 0, 0], [1, 1, 1, -3, 0], [1, 1, 1, 1, -4]], float)
    return B / np.linalg.norm(B, axis=1)[:, None]


def pair(points):
    P = []
    for p in points:
        if tuple(-x for x in p) not in P:
            P.append(p)
    return P + [tuple(-x for x in p) for p in P]


def skew_46():
    """{4,6|3}: corners e_i - e_j, squares {i,j} x {k,l}."""
    e = np.eye(5, dtype=int)
    V = pair([tuple(e[i] - e[j]) for i, j in itertools.permutations(range(5), 2)])
    at = {v: i for i, v in enumerate(V)}
    F = [[at[tuple(e[a] - e[b])] for a, b in ((i, k), (j, k), (j, m), (i, m))]
         for i, j in itertools.combinations(range(5), 2)
         for k, m in itertools.combinations(sorted(set(range(5)) - {i, j}), 2)]
    return np.array(V) @ basis5().T / math.sqrt(2), F


def skew_64():
    """{6,4|3}: corners the permutations of (-1,-1,0,1,1), hexagons with two coordinates fixed."""
    V = pair(sorted(set(itertools.permutations((-1, -1, 0, 1, 1)))))
    at = {v: i for i, v in enumerate(V)}
    F = []
    for d, e in itertools.permutations(range(5), 2):
        abc = [i for i in range(5) if i not in (d, e)]
        cyc = []
        for t in ((-1, 0, 1), (0, -1, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1), (-1, 1, 0)):
            x = [0] * 5
            x[d], x[e] = -1, 1
            for i, y in zip(abc, t):
                x[i] = y
            cyc.append(at[tuple(x)])
        F.append(cyc)
    return np.array(V) @ basis5().T / math.sqrt(2), F


def orient(F):
    """Turn the faces so that every edge is used once in each direction."""
    side = {}
    for f, cyc in enumerate(F):
        for a, b in zip(cyc, cyc[1:] + cyc[:1]):
            side.setdefault(frozenset((a, b)), []).append((f, a, b))
    assert all(len(s) == 2 for s in side.values()), "not a closed surface"
    flip, stack = {0: False}, [0]
    while stack:
        f = stack.pop()
        for a, b in zip(F[f], F[f][1:] + F[f][:1]):
            (f1, a1, b1), (f2, a2, b2) = side[frozenset((a, b))]
            g = f2 if f1 == f else f1
            want = flip[f] ^ ((a1, b1) == (a2, b2))
            if g not in flip:
                flip[g] = want
                stack.append(g)
            assert flip[g] == want, "not orientable"
    assert len(flip) == len(F), "not connected"
    return [c[::-1] if flip[f] else c for f, c in enumerate(F)]


def half_edges(F, m):
    """Half-edge arrays of a triangulation that x -> -x preserves; X[i + m] = -X[i]."""
    n = 2 * m
    anti = lambda v: (v + m) % n
    done, tris = set(), []
    for cyc in F:
        key = frozenset(cyc)
        if key in done:
            continue
        mate = [anti(v) for v in cyc]
        done |= {key, frozenset(mate)}
        assert key != frozenset(mate), "a face is its own antipode"
        for i in range(1, len(cyc) - 1):
            tris.append((cyc[0], cyc[i], cyc[i + 1]))
            tris.append((mate[0], mate[i + 1], mate[i]))
    org = np.array(tris).ravel()
    end = np.array([(b, c, a) for a, b, c in tris]).ravel()
    at = {(a, b): h for h, (a, b) in enumerate(zip(org.tolist(), end.tolist()))}
    assert len(at) == len(org), "x -> -x keeps the orientation"
    twin = np.array([at[b, a] for a, b in zip(org.tolist(), end.tolist())])
    mir = np.array([at[anti(b), anti(a)] for a, b in zip(org.tolist(), end.tolist())])
    return org, end, twin, mir


class Surface:
    def __init__(self, X, F):
        self.X, self.m = X, len(X) // 2
        self.F = orient(F)
        self.org, self.end, self.twin, self.mir = half_edges(self.F, self.m)
        self.L = np.linalg.norm(X[self.org] - X[self.end], axis=1)
        H = len(self.org)
        nx = np.arange(H) // 3 * 3 + (np.arange(H) + 1) % 3
        pv = np.arange(H) // 3 * 3 + (np.arange(H) + 2) % 3
        self.nx, self.pv = nx, pv
        ang = np.arccos(np.clip((self.L ** 2 + self.L[pv] ** 2 - self.L[nx] ** 2)
                                / (2 * self.L * self.L[pv]), -1, 1))
        self.pos, self.total, self.out = np.zeros(H), np.zeros(len(X)), {}
        for v in range(len(X)):  # polar angle of the edges that leave v, counterclockwise
            h0 = h = int(np.flatnonzero(self.org == v)[0])
            t, ring = 0.0, []
            while True:
                self.pos[h] = t
                ring.append(h)
                t += ang[h]
                h = int(self.twin[pv[h]])
                if h == h0:
                    break
            self.total[v], self.out[v] = t, ring
        self.euler = len(X) - H // 2 + H // 3
        self.area = area(X, self.org)

    def segments(self, v, bound):
        """Straight segments from the corner v to other corners, up to the length bound:
        (length, end, angle at v, angle back at the end, half-edges crossed)."""
        out = []
        for h in self.out[v]:
            out.append((self.L[h], int(self.end[h]), self.pos[h], self.pos[self.twin[h]], []))
            a = self.L[h]
            q = self.L[self.nx[h]]
            c = self.L[self.pv[h]]
            s = (a * a + c * c - q * q) / (2 * a)
            A, B = np.array([a, 0.0]), np.array([s, math.sqrt(max(c * c - s * s, 0))])
            stack = [(int(self.twin[self.nx[h]]), A, B, A, B, [])]
            while stack:  # gate g, crossed from outside, runs from P (left) to Q (right)
                g, Q, P, lo, hi, way = stack.pop()
                e = P - Q
                t = np.clip(-(Q @ e) / (e @ e), 0, 1)
                if np.linalg.norm(Q + t * e) > bound:
                    continue
                way = way + [g]
                n1, n2 = int(self.nx[g]), int(self.pv[g])  # from Q to the apex, apex to P
                d = Q - P
                w = d @ d
                x = (self.L[n2] ** 2 - self.L[n1] ** 2 + w) / (2 * w)
                y = math.sqrt(max(self.L[n2] ** 2 / w - x * x, 0))
                T = P + x * d + y * np.array([-d[1], d[0]])
                cl = lo[0] * T[1] - lo[1] * T[0]
                ch = T[0] * hi[1] - T[1] * hi[0]
                r = math.hypot(*T)
                if cl > 1e-9 and ch > 1e-9 and r <= bound:
                    back = math.acos(np.clip((T - Q) @ T / (r * math.dist(T, Q)), -1, 1))
                    out.append((r, int(self.org[n2]), self.pos[h] + math.atan2(T[1], T[0]),
                                self.pos[self.twin[n1]] - back, way))
                if cl > 1e-9:
                    stack.append((int(self.twin[n1]), Q, T, lo, T if ch > 1e-9 else hi, way))
                if ch > 1e-9:
                    stack.append((int(self.twin[n2]), T, P, T if cl > 1e-9 else lo, hi, way))
        return out

    def antipodal(self):
        """D, the kind of shortest antipodal path, and all shortest corner paths."""
        X, m = self.X, self.m
        nv = len(X)
        bound = 2.0 * max(np.linalg.norm(X, axis=1)) * math.pi / 2 * 1.3
        G = [self.segments(v, bound) for v in range(nv)]
        best, paths = math.inf, []
        for v in range(m):
            d, q = np.full(nv, math.inf), [(0.0, v)]
            d[v] = 0
            while q:
                r, a = heapq.heappop(q)
                if r > d[a] + 1e-12:
                    continue
                for s in G[a]:
                    if r + s[0] < d[s[1]] - 1e-12:
                        d[s[1]] = r + s[0]
                        heapq.heappush(q, (d[s[1]], s[1]))
            if d[v + m] < best - 1e-9:
                best, paths = d[v + m], []
            if d[v + m] < best + 1e-9:  # all shortest paths, backwards from the antipode
                stack = [(v + m, [])]
                while stack:
                    b, tail = stack.pop()
                    if b == v:
                        paths.append([v, tail])
                        continue
                    for a in range(nv):
                        for s in G[a]:
                            if s[1] == b and abs(d[a] + s[0] - d[b]) < 1e-9:
                                stack.append((a, [(a, s)] + tail))
        val, size, way, k = _loops(X, self.org, self.twin, self.mir, best * 1.0001, 0.0, 4000, 60)
        smooth = val[:k].min() if k > 0 else math.inf
        return best, smooth, paths

    def crossings(self, path):
        """Parity with which path + mirror image, pushed to its left, crosses every edge."""
        v, segs = path
        loop = list(segs)
        for a, (ln, b, t0, t1, way) in segs:  # the mirror image: x -> -x reverses angles
            loop.append(((a + self.m) % (2 * self.m), None, (a, (ln, b, t0, t1, way))))
        par = np.zeros(len(self.org), int)

        def mirror_angle(a, t):
            """Angle at -a of the image of the direction t at a."""
            ring = self.out[a]
            t %= self.total[a]
            h = max((h for h in ring if self.pos[h] <= t + 1e-9), key=lambda h: self.pos[h])
            g = int(self.twin[self.mir[h]])  # leaves -a along the image of h
            return self.pos[g] - (t - self.pos[h])

        data = []
        for item in loop:
            if item[1] is None:
                a, (ln, b, t0, t1, way) = item[2]
                data.append(((a + self.m) % (2 * self.m), (b + self.m) % (2 * self.m),
                             mirror_angle(a, t0), mirror_angle(b, t1),
                             [int(self.mir[h]) for h in way]))
            else:
                a, (ln, b, t0, t1, way) = item
                data.append((a, b, t0, t1, way))
        for (a, b, t0, t1, way), nxt in zip(data, data[1:] + data[:1]):
            for h in way:
                par[h] ^= 1
                par[self.twin[h]] ^= 1
            assert nxt[0] == b
            width = (t1 - nxt[2]) % self.total[b]  # from the way out, counterclockwise, to the way in
            for h in self.out[b]:
                t = (self.pos[h] - nxt[2]) % self.total[b]
                if 1e-7 < t < width - 1e-7:
                    par[h] ^= 1
                    par[self.twin[h]] ^= 1
        return par, [d[0] for d in data]

    def separates(self, path):
        """Does path + mirror image cut the surface into two pieces?  Returns the sides too."""
        par, corners = self.crossings(path)
        side, stack = {0: 0}, [0]
        while stack:
            v = stack.pop()
            for h in self.out[v]:
                w, s = int(self.end[h]), side[v] ^ par[h]
                if w not in side:
                    side[w] = s
                    stack.append(w)
                elif side[w] != s:
                    return False, corners, None
        return True, corners, side


def cocycles(S):
    """Labels in Z_2^b1(Q), Q = surface / +-1, for the half-edges: closed, mirror invariant and
    zero on a spanning tree.  The sum along a loop of Q is its mod 2 homology class."""
    m, H = S.m, len(S.org)
    key = [min(x, S.twin[x], S.mir[x], S.twin[S.mir[x]]) for x in range(H)]
    ids = {k: i for i, k in enumerate(sorted(set(key)))}
    e = [ids[k] for k in key]
    seen, stack, tree = {0}, [0], set()
    while stack:
        for x in S.out[stack.pop()]:
            w = int(S.end[x]) % m
            if w not in seen:
                seen.add(w)
                tree.add(e[x])
                stack.append(w)
    rows = [(1 << e[3 * f]) ^ (1 << e[3 * f + 1]) ^ (1 << e[3 * f + 2]) for f in range(H // 3)]
    piv = {}
    for r in rows + [1 << t for t in tree]:
        for p, q in piv.items():
            if r >> p & 1:
                r ^= q
        if r:
            p = r.bit_length() - 1
            for k in piv:
                if piv[k] >> p & 1:
                    piv[k] ^= r
            piv[p] = r
    free = [i for i in range(len(ids)) if i not in piv]
    lab = [0] * len(ids)
    for j, f in enumerate(free):
        lab[f] |= 1 << j
        for p, q in piv.items():
            if q >> f & 1:
                lab[p] |= 1 << j
    return [lab[i] for i in e], len(free)


def label(S, lab, v, seg):
    """Class of a straight segment: follow one side of the strip of triangles it crosses."""
    _, w, t0, _, way = seg
    if not way:
        return next(lab[x] for x in S.out[v] if S.end[x] == w and abs(S.pos[x] - t0) < 1e-9)
    chain = [v] + [int(S.org[g]) for g in way] + [w]
    strip = {int(x) // 3 for x in way} | {int(S.twin[x]) // 3 for x in way}
    out = 0
    for a, b in zip(chain, chain[1:]):
        if a != b:
            labs = {lab[x] for x in S.out[a] if S.end[x] == b
                    and (x // 3 in strip or int(S.twin[x]) // 3 in strip)}
            assert len(labs) == 1
            out ^= labs.pop()
    return out


def by_class(S, bound=5.0):
    """Shortest antipodal corner path in every homology class: {class: (length, path)}.
    Straight pieces longer than `bound` are left out, so a length is exact only if it is at most
    the bound, or if the path is known to be optimal otherwise."""
    lab, b1 = cocycles(S)
    m, best = S.m, {}
    G = [[(s, label(S, lab, v, s)) for s in S.segments(v, bound)] for v in range(2 * m)]
    for v in range(m):
        dist, prev, q = {(v, 0): 0.0}, {}, [(0.0, v, 0)]
        while q:
            r, a, c = heapq.heappop(q)
            if r > dist[a, c] + 1e-12:
                continue
            for s, l in G[a]:
                k = (s[1], c ^ l)
                if r + s[0] < dist.get(k, math.inf) - 1e-10:
                    dist[k] = r + s[0]
                    prev[k] = ((a, c), s)
                    heapq.heappush(q, (dist[k], *k))
        for c in range(1 << b1):
            k = (v + m, c)
            if dist.get(k, math.inf) < best.get(c, (math.inf,))[0] - 1e-9:
                path, cur = [], k
                while cur != (v, 0):
                    p, s = prev[cur]
                    path.append((p[0], s))
                    cur = p
                best[c] = (dist[k], [v, path[::-1]])
    return best


def study():
    rows = []
    for name, (X, F) in {"{4,6|3}": skew_46(), "{6,4|3}": skew_64()}.items():
        S = Surface(X, F)
        D, smooth, paths = S.antipodal()
        sep = [S.separates(p)[0] for p in paths]
        simple = [len(set(S.separates(p)[1])) == len(S.separates(p)[1]) for p in paths]
        d = min(D, smooth)
        classes = by_class(S, 10.0)
        cut = [t for t in classes.values() if S.separates(t[1])[0]]
        assert len(cut) == 1  # the class dual to w_1
        rows.append(dict(name=name, corners=len(X), faces=len(F), genus=1 - S.euler // 2,
                         area=S.area, corner_path=D, smooth_loop=smooth, D=d,
                         rho=math.pi * S.area / (4 * d * d), shortest_paths=len(paths),
                         separating=int(np.sum(sep)), simple=int(np.sum(simple)),
                         classes=len(classes), half_rim=cut[0][0], half_genus=(1 - S.euler // 2) // 2,
                         half_over_hemisphere=math.pi * S.area / (4 * cut[0][0] ** 2)))
    return rows


if __name__ == "__main__":
    R = study()
    for r in R:
        print(r)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "handles.json").write_text(json.dumps(R, indent=1, default=float))
