"""The one-way wind: a non-reversible Finsler metric that empties the Busemann area of a filling.

Take the round hemisphere (metric g) and a function h with h = 0 on the rim and |dh| < 1, and put

    F(v) = |v|_g + dh(v).

Going uphill costs more, coming back gives a refund. A path from p to q has F-length equal to its
round length plus h(q) - h(p), so between rim points nothing changes: F still fills the circle
isometrically. The unit ball of F is an ellipse with a focus at the origin, of area
pi / (1 - |dh|^2)^(3/2). Hence

    Busemann area  = integral of (1 - |dh|^2)^(3/2) dA,
    Holmes-Thompson area = 2 pi, whatever h is (the dual ball is only translated).

Two choices of h, with strength 0 <= s < 1 (z = height, phi = latitude):

    h = s z     smooth;  share of 2 pi = (5 - 3 s^2)/8 + 3 (1 - s^2)^2 artanh(s) / (8 s)  -> 1/4
    h = s phi   smooth except at the pole;  share = (1 - s^2)^(3/2)                       -> 0

    .venv/bin/python3 scripts/finsler_areas/randers.py
"""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra

from densities import area, dual, hull

ROOT = Path(__file__).resolve().parents[2]
RES = ROOT / "results" / "finsler_areas"


def share_height(s):
    """Busemann area / 2 pi for h = s z."""
    s = np.asarray(s, float)
    with np.errstate(divide="ignore", invalid="ignore"):
        t = np.arctanh(np.minimum(s, 1 - 1e-16))
        tail = np.where(s < 1, 3 * (1 - s**2) ** 2 * t / (8 * s), 0)
    return np.where(s < 1e-4, 1 - s**2, (5 - 3 * s**2) / 8 + tail)


def share_latitude(s):
    """Busemann area / 2 pi for h = s phi."""
    return (1 - np.asarray(s, float) ** 2) ** 1.5


def randers_ball(b, m=2000):
    """Polygon approximating {v : |v| + b v_1 <= 1}; r = 1 / (1 + b cos t)."""
    t = 2 * np.pi * (np.arange(m) + 0.5) / m
    r = 1 / (1 + b * np.cos(t))
    return np.column_stack([r * np.cos(t), r * np.sin(t)])


def hemisphere_mesh(m):
    """Points on rings of the hemisphere and a dense set of edges between near neighbours."""
    pts, ring = [], []
    for i in range(m + 1):
        phi = np.pi / 2 * i / m
        k = max(1, int(round(4 * m * np.cos(phi))))
        t = 2 * np.pi * np.arange(k) / k
        pts.append(np.column_stack([np.cos(phi) * np.cos(t), np.cos(phi) * np.sin(t),
                                    np.full(k, np.sin(phi))]))
        ring += [i] * k
    P = np.vstack(pts)
    from scipy.spatial import cKDTree
    pairs = cKDTree(P).query_pairs(2.6 * np.pi / 2 / m, output_type="ndarray")
    return P, np.array(ring), pairs


def distances(P, pairs, h, sources):
    """Directed graph distances from the sources for F = g + dh."""
    i, j = pairs.T
    L = 2 * np.arcsin(np.minimum(1, np.linalg.norm(P[i] - P[j], axis=1) / 2))
    w1, w2 = L + h[j] - h[i], L + h[i] - h[j]
    assert min(w1.min(), w2.min()) > 0
    n = len(P)
    g = coo_matrix((np.r_[w1, w2], (np.r_[i, j], np.r_[j, i])), shape=(n, n)).tocsr()
    return dijkstra(g, indices=sources)


def main():
    RES.mkdir(parents=True, exist_ok=True)
    rows = []
    for s in (0.0, 0.25, 0.5, 0.75, 0.9, 0.99, 0.999):
        num = quad(lambda z: (1 - s**2 * (1 - z**2)) ** 1.5, 0, 1, epsabs=1e-13)[0]
        assert abs(num - share_height(s)) < 1e-9
        rows.append({"s": s, "busemann_share_height": float(share_height(s)),
                     "busemann_share_latitude": float(share_latitude(s)), "holmes_share": 1.0})
        print(f"s={s:5.3f}: Busemann share {100*share_height(s):7.3f}% (h = s z)  "
              f"{100*share_latitude(s):7.3f}% (h = s phi); Holmes-Thompson 100%", flush=True)
    # densities straight from the unit balls, without the formula
    err = 0.0
    for b in np.linspace(0, 0.95, 20):
        B = randers_ball(b, 20000)
        err = max(err, abs(np.pi / area(hull(B)) / (1 - b * b) ** 1.5 - 1),
                  abs(area(dual(hull(B))) / np.pi - 1))
    assert err < 1e-5
    print(f"densities recomputed from sampled unit balls: largest relative error {err:.1e}")
    # the directed metric on a mesh: rim distances, and d_F(p, q) = d_g(p, q) + h(q) - h(p)
    P, ring, pairs = hemisphere_mesh(24)
    z, phi = P[:, 2], np.arcsin(np.clip(P[:, 2], 0, 1))
    rim = np.flatnonzero(ring == 0)
    inner = np.random.default_rng(0).choice(np.flatnonzero(ring > 0), 60, replace=False)
    src = np.r_[rim, inner]
    D0 = distances(P, pairs, 0 * z, src)
    dev = law = moved = 0.0
    for h in (0.5 * z, 0.95 * z, 0.5 * phi, 0.95 * phi):
        D = distances(P, pairs, h, src)
        dev = max(dev, np.abs(D - D0)[: len(rim), rim].max())
        law = max(law, np.abs(D - D0 - h[None, :] + h[src][:, None]).max())
        moved = max(moved, np.abs(D - D0).max())
    q = np.arange(len(rim))
    arc = np.abs(np.subtract.outer(q, q))
    arc = np.minimum(arc, len(q) - arc) * 2 * np.pi / len(q)
    gap = (D0[: len(rim), rim] - arc).min()
    assert dev < 1e-9 and law < 1e-9 and gap > -1e-9 and moved > 1
    print(f"mesh of {len(P)} points: rim distances change by {dev:.1e}, other distances by up to "
          f"{moved:.2f}, always h(q) - h(p) up to {law:.1e}; rim distance minus arc >= {gap:.1e}")
    (RES / "randers.json").write_text(json.dumps(
        {"rows": rows, "limits": {"height": 0.25, "latitude": 0.0},
         "ball_check_max_rel_error": err, "mesh_points": len(P),
         "mesh_rim_distance_change": dev, "mesh_largest_change": moved,
         "mesh_law_error": law}, indent=1) + "\n")


if __name__ == "__main__":
    main()
