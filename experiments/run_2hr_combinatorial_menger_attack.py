#!/usr/bin/env python3
"""Attack #15: combinatorial Menger / min-cut search over discrete fillings of S^1.

Model (heuristic numerics, not a proof):
  * A disk triangulation: Delaunay of N boundary nodes on the unit circle plus V - N random
    interior points. Genus g is modelled by g "handle shortcuts": two distant interior
    triangles are joined by a thin tube (3 edges of small length), so paths may tunnel.
  * Edge weights w_e are scaled so the boundary graph distance satisfies
    d_G(x, y) >= d_{S^1}(x, y) for all boundary pairs (checked by sparse Dijkstra from all N
    boundary nodes), then improved by multiplicative-weight rounds that shrink edges on no
    tight boundary geodesic. Area = sum of Heron areas of triangles with edge lengths w.
  * Menger: unit-capacity max flow (= min edge cut) between antipodal boundary nodes.
  * Gomory-Hu: cut tree of a coarse (V = 400) instance of the same genus (networkx).

Run under the RAM watchdog, at most 2 workers (CLAUDE.md):
  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
      experiments/run_2hr_combinatorial_menger_attack.py --workers 2
"""
import argparse
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra, maximum_flow
from scipy.spatial import Delaunay

OUT = "results/combinatorics_2hr"
N_BND = 256
GENERA = [0, 1, 2, 3, 4, 5]


def build(V, g, rng):
    t = 2 * math.pi * np.arange(N_BND) / N_BND
    bnd = np.c_[np.cos(t), np.sin(t)]
    r = np.sqrt(rng.uniform(0, 0.98, V - N_BND))
    a = rng.uniform(0, 2 * math.pi, V - N_BND)
    pts = np.vstack([bnd, np.c_[r * np.cos(a), r * np.sin(a)]])
    tri = Delaunay(pts).simplices
    edges = np.vstack([tri[:, [0, 1]], tri[:, [1, 2]], tri[:, [2, 0]]])
    edges = np.unique(np.sort(edges, axis=1), axis=0)
    lens = np.linalg.norm(pts[edges[:, 0]] - pts[edges[:, 1]], axis=1)
    extra, extra_len = [], []
    cent = pts[tri].mean(axis=1)
    interior = np.where(np.linalg.norm(cent, axis=1) < 0.8)[0]
    for _ in range(g):  # handle shortcut: tube between two far-apart triangles
        i, j = rng.choice(interior, 2, replace=False)
        for k in range(3):
            extra.append((tri[i, k], tri[j, k]))
            extra_len.append(0.02)
    if extra:
        edges = np.vstack([edges, np.array(extra)])
        lens = np.r_[lens, np.array(extra_len)]
    return pts, tri, edges, lens


def adjacency(V, edges, w):
    rows = np.r_[edges[:, 0], edges[:, 1]]
    cols = np.r_[edges[:, 1], edges[:, 0]]
    return csr_matrix((np.r_[w, w], (rows, cols)), shape=(V, V))


def boundary_ratio(V, edges, w):
    """min over boundary pairs of d_G / d_S1, and per-edge tightness counts."""
    D = dijkstra(adjacency(V, edges, w), indices=np.arange(N_BND), directed=False)
    Db = D[:, :N_BND]
    k = np.arange(N_BND)
    dk = np.abs(k[:, None] - k[None, :])
    ds1 = 2 * math.pi * np.minimum(dk, N_BND - dk) / N_BND
    np.fill_diagonal(ds1, 1.0)
    ratio = Db / ds1
    np.fill_diagonal(ratio, np.inf)
    return float(ratio.min()), D, ratio


def heron_area(tri, edges, w, V):
    lookup = {}
    for idx, (u, v) in enumerate(edges):
        lookup.setdefault((min(u, v), max(u, v)), idx)
    tot = 0.0
    for a, b, c in tri:
        x = w[lookup[(min(a, b), max(a, b))]]
        y = w[lookup[(min(b, c), max(b, c))]]
        z = w[lookup[(min(c, a), max(c, a))]]
        s = (x + y + z) / 2
        tot += math.sqrt(max(s * (s - x) * (s - y) * (s - z), 0.0))
    return tot


def menger(V, edges, pairs, arc=N_BND // 8):
    """Edge-disjoint path count between antipodal boundary arcs (super source / sink)."""
    out = []
    for s, t in pairs:
        A = [(s + k) % N_BND for k in range(-arc // 2, arc // 2)]
        B = [(t + k) % N_BND for k in range(-arc // 2, arc // 2)]
        big = 10 ** 6
        rows = np.r_[edges[:, 0], edges[:, 1], [V] * len(A), B]
        cols = np.r_[edges[:, 1], edges[:, 0], A, [V + 1] * len(B)]
        c = np.r_[np.ones(2 * len(edges)), np.full(len(A) + len(B), big)].astype(np.int32)
        cap = csr_matrix((c, (rows, cols)), shape=(V + 2, V + 2))
        cap.sum_duplicates()
        out.append(int(maximum_flow(cap, V, V + 1).flow_value))
    return out


def gomory_hu_summary(g, seed):
    import networkx as nx
    rng = np.random.default_rng(seed)
    pts, tri, edges, lens = build(400, g, rng)
    G = nx.Graph()
    for (u, v) in edges:
        G.add_edge(int(u), int(v), capacity=1)
    T = nx.gomory_hu_tree(G)
    w = [d["weight"] for _, _, d in T.edges(data=True)]
    return {"gh_min": int(min(w)), "gh_max": int(max(w)), "gh_mean": float(np.mean(w))}


def instance(args):
    V, g, seed, rounds = args
    t0 = time.time()
    rng = np.random.default_rng(seed)
    pts, tri, edges, lens = build(V, g, rng)
    w = lens.copy()
    rmin, _, _ = boundary_ratio(V, edges, w)
    w /= rmin
    area0 = heron_area(tri, edges, w, V)
    best = area0
    for _ in range(rounds):  # multiplicative weights: shrink slack edges
        rmin, D, _ = boundary_ratio(V, edges, w)
        w /= rmin
        # an edge is "tight" if it lies on some near-shortest boundary-rooted path
        D = np.where(np.isfinite(D), D, 1e9)
        slack = np.min(np.abs(D[:, edges[:, 0]] - D[:, edges[:, 1]]) - w[None, :] * 0.999,
                       axis=0)
        tight = slack < 0
        w_new = np.where(tight, w, w * 0.9)
        r2, _, _ = boundary_ratio(V, edges, w_new)
        w_new /= r2
        a = heron_area(tri, edges, w_new, V)
        if a < best:
            best, w = a, w_new
        else:
            break
        del D
    pairs = [(i, i + N_BND // 2) for i in range(0, N_BND // 2, N_BND // 16)]
    flows = menger(V, edges, pairs)
    rec = {"V": V, "g": g, "seed": seed, "area_scaled": area0, "area_best": best,
           "ratio_2pi": best / (2 * math.pi), "menger_min": min(flows),
           "menger_mean": float(np.mean(flows)), "E": int(len(edges)), "F": int(len(tri)),
           "secs": time.time() - t0}
    rec.update(gomory_hu_summary(g, seed))
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--budget", type=float, default=6600.0)
    ap.add_argument("--rounds", type=int, default=6)
    args = ap.parse_args()
    assert args.workers <= 2, "CLAUDE.md: at most 2 workers"
    os.makedirs(OUT, exist_ok=True)
    t0 = time.time()
    last_ck = t0
    recs, seed = [], 0
    sizes = [5000, 6000, 8000]
    jsonl = open(os.path.join(OUT, "instances.jsonl"), "a")
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        while time.time() - t0 < args.budget:
            batch = []
            for g in GENERA:
                batch.append((sizes[seed % len(sizes)], g, 1000 + seed, args.rounds))
                seed += 1
            for rec in ex.map(instance, batch):
                recs.append(rec)
                jsonl.write(json.dumps(rec) + "\n")
                jsonl.flush()
                print(f"[{(time.time()-t0)/60:6.1f} min] g={rec['g']} V={rec['V']} "
                      f"area={rec['area_best']:.4f} (/2pi={rec['ratio_2pi']:.3f}) "
                      f"menger={rec['menger_min']}", flush=True)
            if time.time() - last_ck >= 900:
                last_ck = time.time()
                ck = {"elapsed_s": last_ck - t0, "n": len(recs), "records": recs}
                with open(os.path.join(OUT, f"checkpoint_{int((last_ck-t0)//60):04d}min.json"),
                          "w") as f:
                    json.dump(ck, f)
    write_summary(recs, time.time() - t0)


def write_summary(recs, elapsed):
    with open(os.path.join(OUT, "final.json"), "w") as f:
        json.dump({"elapsed_s": elapsed, "records": recs}, f)
    lines = ["# Attack #15: Combinatorial Menger / min-cut fillings (2 h)", "",
             f"Wall clock {elapsed/3600:.2f} h, {len(recs)} instances, N = {N_BND} boundary "
             "nodes, V in {5000, 6000, 8000}, 2 workers under `scripts/memguard.py`.", "",
             "Heuristic numerics only: genus is modelled by handle shortcuts, weights by a",
             "multiplicative-weight descent, not an exact LP/SDP. Nothing here proves a bound.",
             "", "| g | n | best area | best / 2π | mean / 2π | min Menger | GH min cut |",
             "|---|---|---|---|---|---|---|"]
    for g in GENERA:
        rs = [r for r in recs if r["g"] == g]
        if not rs:
            continue
        b = min(r["area_best"] for r in rs)
        lines.append(f"| {g} | {len(rs)} | {b:.4f} | {b/(2*math.pi):.4f} | "
                     f"{np.mean([r['ratio_2pi'] for r in rs]):.4f} | "
                     f"{min(r['menger_min'] for r in rs)} | {min(r['gh_min'] for r in rs)} |")
    lines += ["", "Lean support: `GromovFillingArea/Combinatorics/MengerCutCapacityFloor.lean`",
              "(weak Menger duality, Cauchy–Schwarz packing floor `(kπ)² ≤ m·A`, Euler counts",
              "`E = 3V - 6 + 6g`, `F = 2V - 4 + 4g`)."]
    with open("docs/reports/COMBINATORIAL_MENGER_2HR_RESULTS.md", "w") as f:
        f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
