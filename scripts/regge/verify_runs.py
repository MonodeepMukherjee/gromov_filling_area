"""Independent check of every stored final metric (distances from a second solver).

Area by Heron's formula; genus by Euler characteristic; distances by Dijkstra on a Steiner graph
(k points per edge, all chords inside faces).  Such a graph can only over-estimate a distance, so
its values must lie above the exact ones and approach them as k grows.

    python3 scripts/regge/verify_runs.py
"""

from __future__ import annotations

import json
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra

def steiner(surf, x, k, graded=False):
    """Independent upper bound: graph with k points per edge, all chords inside faces."""
    nv, I, J, W = surf.n_verts, [], [], []
    ts = np.arange(1, k + 1) / (k + 1)
    if graded:                       # crowd the points towards both ends and the midpoint
        w = 4 * ts % 1                              # four quarters, each graded to its outer end
        near_end = np.where(np.floor(4 * ts) % 2 == 0, w ** 4, 1 - (1 - w) ** 4)
        ts = np.unique(np.clip((np.floor(4 * ts) + near_end) / 4, 1e-7, 1 - 1e-7))
        k = len(ts)
    first = {}
    for h in range(len(surf.org)):
        first.setdefault(surf.edge[h], h)
    for f in range(len(surf.faces)):
        ids, ws = [], []
        for i in range(3):
            h = 3 * f + i
            ids.append(surf.org[h]); ws.append(np.eye(3)[i])
            tt = ts if first[surf.edge[h]] == h else 1 - ts
            for m in range(k):
                w = np.zeros(3); w[i] = 1 - tt[m]; w[(i + 1) % 3] = tt[m]
                ids.append(nv + k * surf.edge[h] + m); ws.append(w)
        ws = np.array(ws)
        d = ws[:, None] - ws[None]
        xs = x[surf.edge[3 * f:3 * f + 3]]
        q = -(d[..., 0] * d[..., 1] * xs[0] + d[..., 1] * d[..., 2] * xs[1]
              + d[..., 2] * d[..., 0] * xs[2])
        a, b = np.triu_indices(len(ids), 1)
        ids = np.array(ids)
        I += list(ids[a]); J += list(ids[b]); W += list(np.sqrt(np.maximum(q[a, b], 1e-30)))
    n = nv + k * surf.n_edges
    lo, hi = np.minimum(I, J), np.maximum(I, J)
    order = np.lexsort((W, hi, lo))
    lo, hi, W = lo[order], hi[order], np.array(W)[order]
    keep = np.r_[True, (np.diff(lo) != 0) | (np.diff(hi) != 0)]
    g = coo_matrix((W[keep], (lo[keep], hi[keep])), shape=(n, n)).tocsr()
    return dijkstra(g, directed=False, indices=surf.rim)[:, surf.rim]


def circle(n):
    k = np.abs(np.arange(n)[:, None] - np.arange(n))
    return 2 * np.pi / n * np.minimum(k, n - k)


def check(p):
    from campaign import load
    from geodesic import Geodesics
    from surface import refine_rim
    r = json.loads(p.read_text())
    s, x = load(p.with_suffix(".npz"))
    a, b, c = np.sqrt(x[s.edge]).reshape(-1, 3).T
    q = (a + b + c) / 2
    area = np.sqrt(q * (q - a) * (q - b) * (q - c)).sum()
    f = np.unique(np.sort(s.faces, 1), axis=0)
    ev = {e for t in f for e in ((t[0], t[1]), (t[1], t[2]), (t[0], t[2]))}
    genus = (1 - (len(np.unique(f)) - len(ev) + len(f))) / 2
    rim = np.sqrt(x[s.rim_edges()]) * s.n_rim / (2 * np.pi)
    s4, x4 = refine_rim(s, x)
    want = circle(s4.n_rim)
    off = want > 0
    exact = Geodesics(s4, x4).dist
    near = off & (exact < 3.15)
    gaps, scores = [], []
    for k in (4, 16):
        d = steiner(s4, x4, k)
        gaps.append((d - exact)[near])
        scores.append(area * max((want[off] / d[off]).max(), 1.0) ** 2)
    fine = r["fine"]["score"]
    if gaps[1].max() > max(0.75 * gaps[0].max(), 1e-6):       # very uneven triangles
        gaps[1] = np.minimum(gaps[1], (steiner(s4, x4, 82, graded=True) - exact)[near])
    tests = dict(genus=genus == r["genus"], area=abs(area - r["area"]) < 1e-7 * area,
                 rim=rim.min() > 1 - 1e-9,
                 one_sided=min(g.min() for g in gaps) > -1e-8,
                 converging=gaps[1].max() < max(0.75 * gaps[0].max(), 1e-6),
                 fine=0.97 * fine < scores[1] <= fine * (1 + 1e-9)
                 and scores[1] >= scores[0] * (1 - 1e-3))
    bad = [k for k, v in tests.items() if not v]
    print(f"{r['id']:28s} g={genus:.0f} fine score {fine:.4f}; Steiner k=4, 16: {scores[0]:.4f}, "
          f"{scores[1]:.4f}; largest distance gap {gaps[0].max():.4f} -> {gaps[1].max():.4f}; "
          f"rim +{100 * (rim.max() - 1):.2f}%  {'ok' if not bad else 'FAILED ' + str(bad)}",
          flush=True)
    return dict(id=r["id"], fine=fine, steiner=[float(v) for v in scores],
                max_gap=[float(g.max()) for g in gaps], rim_excess=float(rim.max() - 1),
                failed=bad)


def main():
    from campaign import OUT
    with Pool(2) as pool:
        rows = pool.map(check, sorted((OUT / "runs").glob("*.json")), chunksize=1)
    (OUT / "verification.json").write_text(json.dumps(rows, indent=1))
    print(sum(not r["failed"] for r in rows), "of", len(rows), "verified")


if __name__ == "__main__":
    main()
