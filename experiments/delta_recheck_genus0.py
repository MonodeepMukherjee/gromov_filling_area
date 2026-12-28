#!/usr/bin/env python3
"""Convergence recheck of the best genus-0 surface from delta_unconstrained_search.py.

The edge-graph screen can only use paths along mesh edges, so it misses geodesics that cross
faces diagonally. Here each mesh edge gets k interior Steiner points, and every pair of
points lying on a common face is joined by a straight segment (a segment inside a flat face
is a real surface path). The shortest path in this graph is an upper bound on the true
intrinsic distance that converges from above as k grows. Since delta_est >= delta, the
ratio Area/delta_est^2 is a lower bound on the true ratio; a finer k can only raise it.

Usage (under the watchdog):
    python3 scripts/memguard.py --max-gb 3 -- python3 experiments/delta_recheck_genus0.py
"""

from __future__ import annotations

import heapq
import json
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from delta_unconstrained_search import area, orient_ok  # noqa: E402

BEST = Path(__file__).resolve().parent / "output" / "delta_genus0_best.json"
OUT = Path(__file__).resolve().parent / "output" / "delta_recheck_genus0.log"
KS = [1, 2, 4, 8]


def steiner_graph(verts, tris, k):
    """Points: vertices plus k interior points per edge; edges join points sharing a face."""
    pts = [tuple(v) for v in verts]
    edge_pts = {}

    def points_on(a, b):
        key = (a, b) if a < b else (b, a)
        if key not in edge_pts:
            if key[0] == a:
                s, t, ids = a, b, None
            else:
                s, t = b, a
            p, q = verts[s], verts[t]
            ids = []
            for j in range(1, k + 1):
                f = j / (k + 1)
                pts.append(tuple(p[i] + f * (q[i] - p[i]) for i in range(3)))
                ids.append(len(pts) - 1)
            edge_pts[key] = (s, t, ids)
        s, t, ids = edge_pts[key]
        # return the chain from a to b
        return ids if a == s else list(reversed(ids))

    faces = []
    for a, b, c in tris:
        chain = [a] + points_on(a, b) + [b] + points_on(b, c) + [c] + points_on(c, a)
        faces.append(chain)
    adj = {i: {} for i in range(len(pts))}
    for chain in faces:
        for i in range(len(chain)):
            for j in range(i + 1, len(chain)):
                u, v = chain[i], chain[j]
                if u == v or v in adj[u]:
                    continue
                w = math.dist(pts[u], pts[v])
                adj[u][v] = w
                adj[v][u] = w
    return pts, adj


def dijkstra(adj, src):
    dist = {src: 0.0}
    heap = [(0.0, src)]
    while heap:
        d, u = heapq.heappop(heap)
        if d > dist.get(u, math.inf):
            continue
        for v, w in adj[u].items():
            nd = d + w
            if nd < dist.get(v, math.inf):
                dist[v] = nd
                heapq.heappush(heap, (nd, v))
    return dist


def delta_steiner(adj, boundary):
    n = len(boundary)
    best = math.inf
    for i in range(n):
        dist = dijkstra(adj, boundary[i])
        for j in range(i + 1, n):
            k = j - i
            d_s1 = min(k, n - k) * (2 * math.pi / n)
            best = min(best, dist[boundary[j]] / d_s1)
    return best


def main():
    data = json.loads(BEST.read_text())
    verts = [tuple(v) for v in data["verts"]]
    tris = [tuple(t) for t in data["tris"]]
    boundary = data["boundary"]
    ok = orient_ok(verts, tris)
    a = area(verts, tris)
    lines = [f"area {a:.6f} orient_ok {ok} (edge-graph screen gave ratio 4.689252)"]
    for k in KS:
        _, adj = steiner_graph(verts, tris, k)
        delta = delta_steiner(adj, boundary)
        ratio = a / (delta * delta)
        lines.append(f"k {k} points {len(adj)} delta_est {delta:.6f} ratio {ratio:.6f}")
        print(lines[-1], flush=True)
    below = float(lines[-1].split("ratio ")[1]) < 2 * math.pi
    lines.append("finest level below 2*pi: " + ("YES" if below else "no"))
    OUT.write_text("\n".join(lines) + "\n")
    print(lines[-1])
    return 0


if __name__ == "__main__":
    sys.exit(main())
