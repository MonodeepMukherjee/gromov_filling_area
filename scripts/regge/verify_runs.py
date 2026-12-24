"""Independent check of every stored final metric (shares no geometry code with the search).

Area by Heron's formula; genus by Euler characteristic; distances by Dijkstra on a Steiner graph
(k points per edge, all chords inside faces), which can only over-estimate the true distance.
So `steiner score <= exact score`, and the two must agree as k grows.

    python3 scripts/regge/verify_runs.py
"""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra

def steiner(surf, x, k):
    """Independent upper bound: graph with k points per edge, all chords inside faces."""
    nv, I, J, W = surf.n_verts, [], [], []
    ts = np.arange(1, k + 1) / (k + 1)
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


def main():
    from campaign import OUT, load
    rows = []
    for p in sorted((OUT / "runs").glob("*.json")):
        r = json.loads(p.read_text())
        s, x = load(p.with_suffix(".npz"))
        a, b, c = np.sqrt(x[s.edge]).reshape(-1, 3).T
        q = (a + b + c) / 2
        area = np.sqrt(q * (q - a) * (q - b) * (q - c)).sum()
        f = np.unique(np.sort(s.faces, 1), axis=0)
        ev = {tuple(sorted(e)) for t in f for e in ((t[0], t[1]), (t[1], t[2]), (t[0], t[2]))}
        genus = (1 - (len(np.unique(f)) - len(ev) + len(f))) / 2
        rim = np.sqrt(x[s.rim_edges()]) * s.n_rim / (2 * np.pi)
        n = s.n_rim
        k = np.abs(np.arange(n)[:, None] - np.arange(n))
        want = 2 * np.pi / n * np.minimum(k, n - k)
        d = steiner(s, x, 8)
        off = want > 0
        sc = area * max((want[off] / d[off]).max(), 1.0) ** 2
        ok = (genus == r["genus"] and abs(rim - 1).max() < 1e-9
              and sc <= r["final"] * (1 + 1e-9) and sc > r["final"] * 0.99)
        rows.append(dict(id=r["id"], exact=r["final"], steiner=sc, ok=bool(ok)))
        print(f"{r['id']:28s} g={genus:.0f} exact {r['final']:.5f}  steiner {sc:.5f} "
              f"({sc / r['final'] - 1:+.1e})  {'ok' if ok else 'MISMATCH'}", flush=True)
    (OUT / "verification.json").write_text(json.dumps(rows, indent=1))
    print(sum(r["ok"] for r in rows), "of", len(rows), "verified")


if __name__ == "__main__":
    main()
