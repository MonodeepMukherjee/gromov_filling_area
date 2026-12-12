#!/usr/bin/env python3
"""Collar-over-ribbon-graph fillings of genus g = 0..100 (numerical evidence, NOT a proof).

Model.  A one-face ribbon graph G of genus g (all valences >= 3) with edge lengths l_e,
sum l_e = pi, has a single face whose boundary walk has length 2*pi.  Glue a flat collar
S^1 x [0, h] (circumference 2*pi) to G along that walk.  The result is a genus-g filling of
the round circle; it is admissible iff for all boundary points x, y

    2h + d_G(p(x), p(y)) >= d_{S^1}(x, y)   i.e.   h >= max (d_S - d_G) / 2,

so its area is A = 2*pi*h_min = pi * max_{x,y} (d_S - d_G).  Each A is an UPPER bound on
FillArea within this Jenkins-Strebel family (collar = the boundary cylinder of q, G = its
critical graph).  The conjecture predicts A >= 2*pi; we record min A found per genus.
Genus 0 has no such graph (a disk spine is a tree with leaves), so g = 0 uses the hemisphere
value 2*pi as reference only.

Boundary sampled at M = 64 points (all 2016 pairs).  Run under memguard, <= 2 workers.
"""
import json
import os
import sys
import time

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from concurrent.futures import ProcessPoolExecutor  # noqa: E402

import numpy as np  # noqa: E402
from scipy.optimize import minimize  # noqa: E402
from scipy.sparse import csr_matrix  # noqa: E402
from scipy.sparse.csgraph import dijkstra  # noqa: E402

M = 64
PI = np.pi
OUT = "benchmarks/jenkins_strebel_g0_to_100.json"


def random_one_face_map(g, rng, tries=4000):
    """Glue sides of a 2E-gon in pairs (orientably); keep genus g, valences >= 3."""
    for _ in range(tries):
        E = 2 * g + int(rng.integers(0, 4))
        n = 2 * E
        perm = rng.permutation(n)
        pair = np.empty(n, dtype=int)
        edge_of = np.empty(n, dtype=int)
        for k in range(E):
            a, b = perm[2 * k], perm[2 * k + 1]
            pair[a], pair[b] = b, a
            edge_of[a] = edge_of[b] = k
        # side i runs from corner i to corner i+1; gluing i ~ j (reversed) identifies
        # corner i with corner j+1 and corner i+1 with corner j.
        parent = list(range(n))

        def find(u):
            while parent[u] != u:
                parent[u] = parent[parent[u]]
                u = parent[u]
            return u

        for i in range(n):
            j = pair[i]
            for u, v in ((i, (j + 1) % n), ((i + 1) % n, j)):
                ru, rv = find(u), find(v)
                if ru != rv:
                    parent[ru] = rv
        roots = {}
        corner_v = np.array([roots.setdefault(find(c), len(roots)) for c in range(n)])
        V = len(roots)
        if (E + 1 - V) % 2 or (E + 1 - V) // 2 != g:
            continue
        if np.bincount(corner_v, minlength=V).min() < 3:
            continue
        return E, V, edge_of, corner_v
    return None


def amplitude(lengths, E, V, edge_of, corner_v):
    """pi * max(d_S - d_G) over M boundary samples, with sum(lengths) = pi."""
    l = np.abs(lengths) + 1e-9
    l = l * (PI / l.sum())
    n = len(edge_of)
    side_len = l[edge_of]
    starts = np.concatenate([[0.0], np.cumsum(side_len)[:-1]])
    tot = 2 * PI
    s = np.arange(M) * tot / M
    side = np.searchsorted(starts, s, side="right") - 1
    t = s - starts[side]
    a = corner_v[side]
    b = corner_v[(side + 1) % n]
    rows, cols, w = [], [], []
    for i in range(n):
        rows.append(corner_v[i]); cols.append(corner_v[(i + 1) % n]); w.append(side_len[i])
    Dv = dijkstra(csr_matrix((w, (rows, cols)), shape=(V, V)), directed=False)
    da = np.stack([t, side_len[side] - t], 1)          # to (a, b)
    ends = np.stack([a, b], 1)
    dG = np.full((M, M), np.inf)
    for p in range(2):
        for q in range(2):
            dG = np.minimum(dG, da[:, p, None] + Dv[ends[:, p, None], ends[None, :, q]]
                            + da[None, :, q])
    same = edge_of[side][:, None] == edge_of[side][None, :]
    # same edge, possibly opposite sides: offset along edge measured from a common end
    pos = np.where(True, t, t)
    fwd = side[:, None] == side[None, :]
    direct = np.abs(pos[:, None] - pos[None, :])
    rev = np.abs(pos[:, None] - (side_len[side][None, :] - pos[None, :]))
    dG = np.where(same & fwd, np.minimum(dG, direct), dG)
    dG = np.where(same & ~fwd, np.minimum(dG, rev), dG)
    ds = np.abs(s[:, None] - s[None, :])
    ds = np.minimum(ds, tot - ds)
    return PI * max(0.0, float((ds - dG).max()))


def solve_genus(args):
    g, seed = args
    if g == 0:
        return {"g": 0, "note": "no one-face spine with valence>=3; hemisphere 2pi reference",
                "area_min": 2 * PI}
    rng = np.random.default_rng(seed)
    best = None
    t0 = time.time()
    for restart in range(4):
        G = random_one_face_map(g, rng)
        if G is None:
            continue
        E, V, edge_of, corner_v = G
        f = lambda x: amplitude(x, E, V, edge_of, corner_v)  # noqa: E731
        x0 = np.ones(E) if restart == 0 else rng.uniform(0.3, 1.7, E)
        res = minimize(f, x0, method="Powell",
                       options={"maxfev": 600 if g > 20 else 2500, "xtol": 1e-4})
        cand = {"E": E, "V": V, "area": float(res.fun), "area_uniform": f(np.ones(E))}
        if best is None or cand["area"] < best["area"]:
            best = cand
        time.sleep(0.05)
    out = {"g": g, "seconds": round(time.time() - t0, 2),
           "pants_curves": 3 * g - 2, "cylinders_with_collar": 3 * g - 1,
           "V_bound": 4 * g - 2, "E_bound": 6 * g - 3}
    if best:
        out.update(best)
        out["area_min"] = best["area"]
        out["ratio_to_2pi"] = best["area"] / (2 * PI)
    return out


def main():
    gmax = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    with ProcessPoolExecutor(max_workers=2) as ex:
        rows = list(ex.map(solve_genus, [(g, 1000 + g) for g in range(gmax + 1)]))
    for r in rows:
        print(r["g"], round(r.get("area_min", float("nan")), 4), r.get("E"), r.get("V"))
    json.dump({"model": "collar over one-face ribbon graph, M=64", "two_pi": 2 * PI,
               "rows": rows}, open(OUT, "w"), indent=1)
    print("min ratio:", min(r.get("ratio_to_2pi", 9) for r in rows if r["g"] > 0))


if __name__ == "__main__":
    main()
