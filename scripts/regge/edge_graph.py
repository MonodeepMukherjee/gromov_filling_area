"""The literal edge-graph problem has infimum 0 in every genus: explicit surfaces.

A rhombic tiling of a regular 2n-gon has n(n-1)/2 unit rhombi.  Its edge graph is a partial cube:
the distance of two vertices is the number of zones between them, so the 2n-gon boundary is an
isometric cycle.  Cut each rhombus by a diagonal of length 2: the triangles are (1, 1, 2), of area
zero, and no graph distance changes.  Handles are tubes of such squares, long enough to give no
shortcut.  All of this is checked here in integer arithmetic (Dijkstra on small integers).
"""

from __future__ import annotations

import json
from collections import Counter, deque
from pathlib import Path

import numpy as np

from geodesic import Geodesics, circle_distance
from optimize import total_area
from surface import Surface, lengths_from

OUT = Path(__file__).resolve().parents[2] / "results" / "regge"


def rhombic_tiling(n, seed=0):
    """Random rhombic tiling of the 2n-gon: vertices are subsets of zones (bit masks)."""
    rng = np.random.default_rng(seed)
    word, cells = list(range(n)), []
    while True:
        ups = [i for i in range(n - 1) if word[i] < word[i + 1]]
        if not ups:
            break
        i = int(rng.choice(ups))
        base = sum(1 << k for k in word[:i])
        a, b = word[i], word[i + 1]
        cells.append((base, base | 1 << a, base | 1 << a | 1 << b, base | 1 << b))
        word[i], word[i + 1] = b, a
    rim = [sum(1 << k for k in range(j)) for j in range(n)]
    rim += [sum(1 << k for k in range(j, n)) for j in range(n)]
    return cells, rim


def add_handles(cells, n, genus, seed=0):
    """Remove 2g disjoint interior squares and join them by g tubes of unit squares."""
    rng, rim_free = np.random.default_rng(seed), None
    deg = Counter(frozenset(p) for c in cells for p in zip(c, c[1:] + c[:1]))
    rim_free = {v for p, k in deg.items() if k == 1 for v in p}
    inner = [c for c in cells if not set(c) & rim_free]
    for _ in range(4000):
        pick, used = [], set()
        for k in rng.permutation(len(inner)):
            if not set(inner[k]) & used:
                pick.append(inner[k])
                used |= set(inner[k])
            if len(pick) == 2 * genus:
                break
        if len(pick) == 2 * genus:
            break
    else:
        raise ValueError("tiling too small")
    out, fresh = [c for c in cells if c not in pick], 1 << n
    for k in range(genus):
        A, B = pick[2 * k], pick[2 * k + 1]
        best = None
        for r in range(0, 4):                   # reversed gluing; any rotation of the corners
            C = tuple(B[(r - i) % 4] for i in range(4))
            reach = max(bin(a ^ b).count("1") for a, b in zip(A, C))
            if best is None or reach < best[0]:
                best = (reach, C)
        reach, C = best
        length = max(reach, 2)
        ring = [A]
        for _ in range(length - 1):
            ring.append(tuple(range(fresh, fresh + 4)))
            fresh += 4
        ring.append(C)
        for lo, hi in zip(ring, ring[1:]):
            out += [(lo[i], lo[(i + 1) % 4], hi[(i + 1) % 4], hi[i]) for i in range(4)]
    return out


def graph_check(cells, rim):
    """Exact integer test: boundary distances in the edge graph equal the cycle distances."""
    adj = {}
    for c in cells:
        for a, b in zip(c, c[1:] + c[:1]):
            adj.setdefault(a, set()).add(b)
            adj.setdefault(b, set()).add(a)
    m, ok = len(rim), True
    for i, s in enumerate(rim):
        dist, todo = {s: 0}, deque([s])
        while todo:
            u = todo.popleft()
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    todo.append(v)
        for j, t in enumerate(rim):
            k = abs(i - j)
            ok &= dist[t] == min(k, m - k)
    # diagonals have length 2 and join vertices at distance <= 2: they never shorten a path
    return ok


def triangulated(cells, rim, eps):
    """Squares cut by a diagonal of length 2 - eps, scaled so rim edges are 2 pi / N."""
    faces, diag = [], set()
    for a, b, c, d in cells:
        faces += [(a, b, c), (a, c, d)]
        diag.add(frozenset((a, c)))
    names = np.unique(np.array(faces))
    index = {int(v): i for i, v in enumerate(names)}
    faces = [tuple(index[v] for v in t) for t in faces]
    diag = {frozenset(index[v] for v in p) for p in diag}
    s = Surface(faces, [index[v] for v in rim], "rhombic")
    h = 2 * np.pi / len(rim)
    return s, lengths_from(s, lambda u, v: ((2 - eps) * h) ** 2
                           if frozenset((u, v)) in diag else h * h)


def main():
    exact, sweep = [], []
    for n in (4, 6, 8, 10, 12, 16):
        for g in range(6):
            cells, rim = rhombic_tiling(n, seed=n)
            assert len(cells) == n * (n - 1) // 2
            try:
                cells = add_handles(cells, n, g, seed=g) if g else cells
            except ValueError:
                continue
            ok = graph_check(cells, rim)
            s, x = triangulated(cells, rim, 0.0)
            assert s.genus == g and ok
            assert set(np.round(x / x.min()).astype(int)) == {1, 4}
            exact.append(dict(N=2 * n, genus=g, squares=len(cells), graph_isometric=bool(ok),
                              area=0))
    for g in (0, 3):
        cells, rim = rhombic_tiling(12, seed=12)
        cells = add_handles(cells, 12, g, seed=g) if g else cells
        for eps in np.geomspace(0.586, 1e-3, 12):
            s, x = triangulated(cells, rim, eps)
            area = total_area(s, x)[0]
            row = dict(genus=g, eps=float(eps), area=float(area))
            for key, flag in (("edge_graph", True), ("geodesic", False)):
                geo = Geodesics(s, x, edges_only=flag)
                off = ~np.eye(24, dtype=bool)
                lam = float((circle_distance(24)[off] / geo.dist[off]).max())
                row[key] = dict(stretch=lam, score=float(area * max(lam, 1) ** 2))
            sweep.append(row)
            print(g, f"{eps:.4f} area {area:.4f} graph {row['edge_graph']['score']:.4f} "
                  f"geodesic {row['geodesic']['score']:.4f}", flush=True)
    (OUT / "edge_graph.json").write_text(json.dumps(dict(exact=exact, sweep=sweep), indent=1))
    print(len(exact), "zero-area surfaces verified, genus",
          sorted({r['genus'] for r in exact}))


if __name__ == "__main__":
    main()
