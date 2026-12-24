"""Pictures of an intrinsic metric: a surface in R^3 whose edges fit the optimised lengths.

Classical MDS of the exact geodesic distances gives the start; least squares on edge lengths
refines it.  The fit is only a picture (high-genus metrics need not embed), so its error is kept.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import minimize as fit
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra

from campaign import OUT, load
from geodesic import cone_angles


def immerse(s, x):
    h = np.arange(len(s.org))
    nx = np.where(h % 3 == 2, h - 2, h + 1)
    u, v = np.zeros(s.n_edges, int), np.zeros(s.n_edges, int)
    u[s.edge], v[s.edge] = s.org, s.org[nx]
    ln = np.sqrt(x)
    g = coo_matrix((ln, (u, v)), shape=(s.n_verts,) * 2).tocsr()
    d = dijkstra(g, directed=False)
    # chord of a unit-sphere arc: exact for the round hemisphere
    c = 2 * np.sin(np.minimum(d, np.pi) / 2)
    J = np.eye(len(c)) - 1 / len(c)
    w, V = np.linalg.eigh(-0.5 * J @ (c * c) @ J)
    p = V[:, -3:] * np.sqrt(np.maximum(w[-3:], 1e-9))
    far = np.maximum(d, 0.15) ** -2
    np.fill_diagonal(far, 0)

    def energy(q):
        q = q.reshape(-1, 3)
        e = q[u] - q[v]
        L = np.sqrt((e * e).sum(1) + 1e-12)
        r = (L - ln) / ln
        f = 100 * (r * r).sum()
        G = np.zeros_like(q)
        t = (200 * r / ln / L)[:, None] * e
        np.add.at(G, u, t)
        np.add.at(G, v, -t)
        diff = q[:, None] - q[None]
        D = np.sqrt((diff ** 2).sum(-1) + 1e-12)
        R = D - c
        f += 0.05 * (far * R * R).sum()
        G += 0.2 * ((far * R / D)[..., None] * diff).sum(1)
        return f, G.reshape(-1)
    r = fit(energy, p.reshape(-1), jac=True, method="L-BFGS-B", options=dict(maxiter=1500))
    q = r.x.reshape(-1, 3)
    err = np.abs(np.linalg.norm(q[u] - q[v], axis=1) / ln - 1)
    rim = q[s.rim]                                  # rim to the plane z = 0, surface above
    q = q - rim.mean(0)
    _, _, W = np.linalg.svd(rim - rim.mean(0))
    q = q @ W.T
    if q[:, 2].mean() < 0:
        q[:, 2] *= -1
    return q, float(np.median(err)), float(np.quantile(err, 0.95))


def main(ids):
    info = {}
    for name in ids:
        s, x = load(OUT / "runs" / f"{name}.npz")
        ang = cone_angles(s.org, s.edge, x, s.n_verts)
        defect = 2 * np.pi - ang
        defect[s.rim] -= np.pi
        assert abs(defect.sum() - 2 * np.pi * (1 - 2 * s.genus)) < 1e-6      # Gauss-Bonnet
        q, med, q95 = immerse(s, x)
        np.savez_compressed(OUT / "runs" / f"{name}_r3.npz", q=q, faces=s.faces, rim=s.rim,
                            defect=defect)
        info[name] = dict(median_edge_error=med, q95_edge_error=q95)
        print(name, info[name], flush=True)
    return info


if __name__ == "__main__":
    path = OUT / "immersions.json"
    old = json.loads(path.read_text()) if path.exists() else {}
    old.update(main(sys.argv[1:]))
    path.write_text(json.dumps(old, indent=1))
