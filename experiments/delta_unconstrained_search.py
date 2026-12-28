#!/usr/bin/env python3
"""Scoped screening search for small Area(M)/delta(M)^2 over genus-0 graph surfaces.

Scope (deliberately narrow):
* Genus 0 only. M is a polyhedral graph z = f(x, y) over the unit disk, with boundary
  vertices fixed on the unit circle at z = 0 (boundary rim length 2*pi, parametrised by
  angle). Every triangle is required to keep positive orientation in the xy-projection,
  so the surface cannot fold. Genus 1 and higher handles are NOT covered here.
* delta is estimated as min over boundary pairs of d_M(x, y) / d_S1(x, y), where d_M is the
  shortest path on the mesh EDGE GRAPH. Edge-graph distances are upper bounds for the true
  intrinsic distances, so delta_est >= delta and Area / delta_est^2 <= Area / delta^2.
  Hence a screened value >= 2*pi implies the true ratio is >= 2*pi for that surface, but a
  value below 2*pi is only a candidate: re-check it with exact geodesics before any claim.
* Simulated annealing over interior vertex heights and planar positions.

Usage (under the RAM watchdog, as CLAUDE.md requires):
    python3 scripts/memguard.py --max-gb 3 -- python3 experiments/delta_unconstrained_search.py
"""

from __future__ import annotations

import heapq
import math
import random
import sys
from pathlib import Path

RINGS = 6          # number of rings of interior+boundary vertices (boundary is ring RINGS)
PER_RING = 24      # vertices per ring; boundary has PER_RING vertices
ITERS = 40000
SEED = 20261228
OUT = Path(__file__).resolve().parent / "output" / "delta_unconstrained_search_genus0.log"
BEST = Path(__file__).resolve().parent / "output" / "delta_genus0_best.json"


def ccw(verts, tri):
    """Reorder a triangle so its xy-projection is counter-clockwise."""
    a, b, c = tri
    cross = ((verts[b][0] - verts[a][0]) * (verts[c][1] - verts[a][1])
             - (verts[b][1] - verts[a][1]) * (verts[c][0] - verts[a][0]))
    return tri if cross > 0 else (a, c, b)


def build_mesh():
    """Vertex list (x, y, z), triangles, boundary indices in angular order."""
    verts = [(0.0, 0.0, 0.0)]  # centre
    idx = {}
    for m in range(1, RINGS + 1):
        r = m / RINGS
        for k in range(PER_RING):
            th = 2 * math.pi * k / PER_RING
            idx[(m, k)] = len(verts)
            verts.append((r * math.cos(th), r * math.sin(th), 0.0))
    tris = []
    for k in range(PER_RING):
        tris.append((0, idx[(1, k)], idx[(1, (k + 1) % PER_RING)]))
    for m in range(1, RINGS):
        for k in range(PER_RING):
            a, b = idx[(m, k)], idx[(m, (k + 1) % PER_RING)]
            c, d = idx[(m + 1, k)], idx[(m + 1, (k + 1) % PER_RING)]
            tris.append((a, b, d))
            tris.append((a, d, c))
    tris = [ccw(verts, t) for t in tris]
    boundary = [idx[(RINGS, k)] for k in range(PER_RING)]
    interior = [i for i in range(len(verts)) if i not in set(boundary)]
    return verts, tris, boundary, interior


def orient_ok(verts, tris):
    """All xy-projected triangles counter-clockwise (positive), so the graph does not fold."""
    for a, b, c in tris:
        ax, ay = verts[a][0], verts[a][1]
        bx, by = verts[b][0], verts[b][1]
        cx, cy = verts[c][0], verts[c][1]
        if (bx - ax) * (cy - ay) - (by - ay) * (cx - ax) <= 1e-9:
            return False
    return True


def area(verts, tris):
    total = 0.0
    for a, b, c in tris:
        u = [verts[b][i] - verts[a][i] for i in range(3)]
        v = [verts[c][i] - verts[a][i] for i in range(3)]
        cross = (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
        total += 0.5 * math.sqrt(sum(x * x for x in cross))
    return total


def edge_graph(verts, tris):
    adj = {i: {} for i in range(len(verts))}
    for tri in tris:
        for i in range(3):
            a, b = tri[i], tri[(i + 1) % 3]
            w = math.dist(verts[a], verts[b])
            adj[a][b] = w
            adj[b][a] = w
    return adj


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


def delta_estimate(verts, tris, boundary):
    """min over boundary pairs of d_M / d_S1 with d_S1 the circle distance on length 2*pi."""
    adj = edge_graph(verts, tris)
    n = len(boundary)
    best = math.inf
    for i in range(n):
        dist = dijkstra(adj, boundary[i])
        for j in range(i + 1, n):
            k = j - i
            d_s1 = min(k, n - k) * (2 * math.pi / n)
            ratio = dist[boundary[j]] / d_s1
            if ratio < best:
                best = ratio
    return best


def score(verts, tris, boundary):
    if not orient_ok(verts, tris):
        return math.inf
    delta = delta_estimate(verts, tris, boundary)
    return area(verts, tris) / (delta * delta)


def main():
    rng = random.Random(SEED)
    verts, tris, boundary, interior = build_mesh()
    cur = score(verts, tris, boundary)
    best_score, best_verts = cur, list(verts)
    start = cur
    temp0 = 0.05
    lines = [f"start ratio {start:.6f} (2*pi = {2 * math.pi:.6f})"]
    for it in range(ITERS):
        temp = temp0 * (1 - it / ITERS) + 1e-6
        v = rng.choice(interior)
        old = verts[v]
        step = 0.05 * (1 - it / ITERS) + 0.005
        new = (old[0] + rng.gauss(0, step), old[1] + rng.gauss(0, step),
               old[2] + rng.gauss(0, step))
        verts[v] = new
        s = score(verts, tris, boundary)
        if s <= cur or rng.random() < math.exp(-(s - cur) / temp):
            cur = s
            if cur < best_score:
                best_score, best_verts = cur, list(verts)
        else:
            verts[v] = old
        if it % 500 == 0:
            lines.append(f"iter {it} current {cur:.6f} best {best_score:.6f}")
    lines.append(f"final best ratio {best_score:.6f}")
    lines.append(
        "candidate below 2*pi (re-check with exact geodesics): "
        + ("YES" if best_score < 2 * math.pi else "no")
    )
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text("\n".join(lines) + "\n")
    import json
    BEST.write_text(json.dumps({"verts": best_verts, "tris": tris, "boundary": boundary}))
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main())
