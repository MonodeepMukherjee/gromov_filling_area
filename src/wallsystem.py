"""Exact combinatorics of wallsystems (Cossarini's discrete surfaces).

A *wallsystem* on a compact surface ``M`` with one boundary circle is a finite family
of curves ("walls") in general position.  The discrete length of a path is its number
of wall crossings, and the discrete area of ``(M, W)`` is the number of crossings
between walls.  Cossarini (arXiv:2009.02415, Thm 1.1) proves that the discrete filling
area conjecture

    every wallsystem filling the 2n-cycle isometrically has >= n(n-1)/2 crossings

is equivalent, topological class by class, to the filling area conjecture for
self-reverse Finsler metrics (Holmes-Thompson area).

Encoding (orientable surfaces)
------------------------------
The boundary carries ``2n`` wall endpoints ``0, ..., 2n-1`` in cyclic order; the
boundary segment ``s_k`` lies between endpoints ``k`` and ``k+1``.  A diagram is

* ``arcs``: list of ``(a, b, seq)``: a wall from endpoint ``a`` to endpoint ``b``
  visiting the crossings listed in ``seq`` in order;
* ``loops``: list of ``seq``: closed walls (cyclic sequences of crossings);
* ``signs``: ``{crossing: +1 | -1}``.

Every crossing id occurs exactly twice among all sequences (twice in one sequence for
a self-crossing).  At a crossing, with the first occurrence ``A`` and second ``B``,
the cyclic (rotation) order of darts is ``[A_out, B_out, A_in, B_in]`` for sign ``+1``
and ``[A_out, B_in, A_in, B_out]`` for ``-1``.  At boundary endpoint ``k`` it is
``[to k+1, wall, to k-1]``.  Every such rotation system is a closed orientable surface,
and removing the face bounded by the boundary cycle leaves a surface with one boundary
circle, so *every* diagram is a filling of some genus ``g`` (computed by Euler).
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field


@dataclass
class Diagram:
    n: int
    arcs: list  # list of [a, b, seq]
    loops: list = field(default_factory=list)  # list of seq
    signs: dict = field(default_factory=dict)

    def copy(self) -> "Diagram":
        return Diagram(
            self.n,
            [[a, b, list(s)] for a, b, s in self.arcs],
            [list(s) for s in self.loops],
            dict(self.signs),
        )

    @property
    def area(self) -> int:
        return len(self.signs)

    def to_json(self) -> dict:
        return {
            "n": self.n,
            "arcs": [[a, b, list(s)] for a, b, s in self.arcs],
            "loops": [list(s) for s in self.loops],
            "signs": {str(k): v for k, v in self.signs.items()},
        }

    @staticmethod
    def from_json(d: dict) -> "Diagram":
        return Diagram(
            d["n"],
            [[a, b, list(s)] for a, b, s in d["arcs"]],
            [list(s) for s in d.get("loops", [])],
            {int(k): v for k, v in d["signs"].items()},
        )


@dataclass
class Analysis:
    genus: int
    n_faces: int
    dist: list  # dist[a][b] between boundary segments
    deficit: int  # sum over pairs of max(0, circ - dist)
    max_deficit: int
    isometric: bool
    valid: bool  # outer face is exactly the boundary cycle


def circ(a: int, b: int, m: int) -> int:
    d = abs(a - b) % m
    return min(d, m - d)


def analyze(D: Diagram) -> Analysis:
    n2 = 2 * D.n
    # ---- build darts ----------------------------------------------------------
    # each edge e has darts 2e (forward) and 2e+1 (backward)
    edges_is_wall = []
    # rotation slots: per crossing occurrence we need in/out darts
    # node ids: boundary k -> k ; crossing c -> n2 + idx
    occ_in: dict = {}  # (c, occurrence#) -> dart arriving... we store dart leaving node
    occ_out: dict = {}
    seen_count: dict = {}
    bnd_wall_dart = [None] * n2
    n_edges = 0

    def new_edge(is_wall: bool) -> int:
        nonlocal n_edges
        edges_is_wall.append(is_wall)
        n_edges += 1
        return n_edges - 1

    def occ_id(c: int) -> int:
        k = seen_count.get(c, 0)
        seen_count[c] = k + 1
        return k

    # boundary edges: edge k joins endpoint k -> k+1 ; dart 2k leaves k, 2k+1 leaves k+1
    for k in range(n2):
        new_edge(False)

    for a, b, seq in D.arcs:
        # nodes along the wall: ('B', a), ('X', c, occ), ..., ('B', b)
        prev_leave = None  # dart leaving previous node toward next node
        nodes = [("B", a)] + [("X", c, occ_id(c)) for c in seq] + [("B", b)]
        for i in range(len(nodes) - 1):
            e = new_edge(True)
            fwd, bwd = 2 * e, 2 * e + 1  # fwd leaves nodes[i], bwd leaves nodes[i+1]
            u, v = nodes[i], nodes[i + 1]
            if u[0] == "B":
                bnd_wall_dart[u[1]] = fwd
            else:
                occ_out[(u[1], u[2])] = fwd
            if v[0] == "B":
                bnd_wall_dart[v[1]] = bwd
            else:
                occ_in[(v[1], v[2])] = bwd
    for seq in D.loops:
        nodes = [("X", c, occ_id(c)) for c in seq]
        L = len(nodes)
        for i in range(L):
            e = new_edge(True)
            fwd, bwd = 2 * e, 2 * e + 1
            u, v = nodes[i], nodes[(i + 1) % L]
            occ_out[(u[1], u[2])] = fwd
            occ_in[(v[1], v[2])] = bwd

    nd = 2 * n_edges
    rot = [0] * nd  # rot[d] = next dart counter-clockwise at tail(d)
    for k in range(n2):
        to_next = 2 * k  # leaves k toward k+1
        to_prev = 2 * ((k - 1) % n2) + 1  # leaves k toward k-1
        w = bnd_wall_dart[k]
        if w is None:
            raise ValueError(f"endpoint {k} has no wall")
        rot[to_next], rot[w], rot[to_prev] = w, to_prev, to_next
    for c, s in D.signs.items():
        ao, ai = occ_out[(c, 0)], occ_in[(c, 0)]
        bo, bi = occ_out[(c, 1)], occ_in[(c, 1)]
        cyc = [ao, bo, ai, bi] if s > 0 else [ao, bi, ai, bo]
        for i in range(4):
            rot[cyc[i]] = cyc[(i + 1) % 4]

    # ---- faces -----------------------------------------------------------------
    face = [-1] * nd
    nf = 0
    for d0 in range(nd):
        if face[d0] >= 0:
            continue
        d = d0
        while face[d] < 0:
            face[d] = nf
            d = rot[d ^ 1]
        nf += 1
    outer = face[0]
    valid = all(face[2 * k] == outer for k in range(n2)) and sum(
        1 for d in range(nd) if face[d] == outer
    ) == n2
    # connectedness of the surface = connectedness of the face-adjacency graph
    # (closed walls drawn on a separate component would otherwise sneak in)
    fadj = [[] for _ in range(nf)]
    for e in range(n_edges):
        f1, f2 = face[2 * e], face[2 * e + 1]
        fadj[f1].append(f2)
        fadj[f2].append(f1)
    seen = [False] * nf
    seen[outer] = True
    stack = [outer]
    while stack:
        u = stack.pop()
        for v in fadj[u]:
            if not seen[v]:
                seen[v] = True
                stack.append(v)
    valid = valid and all(seen)
    V = n2 + len(D.signs)
    E = n_edges
    chi = V - E + nf
    genus = (2 - chi) // 2

    # ---- dual graph & distances --------------------------------------------------
    adj = [[] for _ in range(nf)]
    for e in range(n_edges):
        if edges_is_wall[e]:
            f1, f2 = face[2 * e], face[2 * e + 1]
            if f1 != f2:
                adj[f1].append(f2)
                adj[f2].append(f1)
    seg_face = [face[2 * k + 1] for k in range(n2)]
    dist = [[0] * n2 for _ in range(n2)]
    deficit = 0
    maxdef = 0
    for a in range(n2):
        dd = [-1] * nf
        src = seg_face[a]
        dd[src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dd[v] < 0:
                    dd[v] = dd[u] + 1
                    q.append(v)
        for b in range(n2):
            x = dd[seg_face[b]]
            dist[a][b] = x
            gap = circ(a, b, n2) - x
            if gap > 0:
                deficit += gap
                maxdef = max(maxdef, gap)
    return Analysis(genus, nf, dist, deficit, maxdef, valid and deficit == 0, valid)


def pseudoline_disk(n: int) -> Diagram:
    """The hemisphere model: n antipodal chords of a convex 2n-gon, pairwise crossing once.

    Chord i joins endpoint i to endpoint i+n.  Along chord i the crossings are met in
    the order of the chords' angles, i.e. chord j crosses chord i at "time" depending on
    the cyclic position.  We realize it geometrically and read off the combinatorics.
    """
    import math

    n2 = 2 * n
    pts = [(math.cos(math.pi * k / n), math.sin(math.pi * k / n)) for k in range(n2)]
    arcs = []
    cid = {}
    signs = {}
    for i in range(n):
        arcs.append([i, i + n, []])
    hits = {i: [] for i in range(n)}
    nxt = 0
    for i in range(n):
        for j in range(i + 1, n):
            # intersection parameters of chord i and chord j
            p, r = pts[i], (pts[i + n][0] - pts[i][0], pts[i + n][1] - pts[i][1])
            q, s = pts[j], (pts[j + n][0] - pts[j][0], pts[j + n][1] - pts[j][1])
            # perturb to general position: shrink chords slightly toward rotated centres
            den = r[0] * s[1] - r[1] * s[0]
            t = ((q[0] - p[0]) * s[1] - (q[1] - p[1]) * s[0]) / den
            u = ((q[0] - p[0]) * r[1] - (q[1] - p[1]) * r[0]) / den
            t += 1e-3 * (j - i) / n  # break the concurrency at the centre
            u += 1e-3 * (i - j) / n * 0.7
            cid[(i, j)] = nxt
            hits[i].append((t, nxt))
            hits[j].append((u, nxt))
            # sign: does j cross i from right to left (+1)?
            signs[nxt] = 1 if den > 0 else -1
            nxt += 1
    for i in range(n):
        arcs[i][2] = [c for _, c in sorted(hits[i])]
    D = Diagram(n, arcs, [], signs)
    # The first occurrence of each crossing must be on the lower-index wall: it is.
    return D
