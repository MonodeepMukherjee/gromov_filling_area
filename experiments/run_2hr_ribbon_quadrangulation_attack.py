#!/usr/bin/env python3
"""Attack #17: ribbon-graph quadrangulation face-packing search over discrete fillings of S^1.

Model (heuristic numerics, not a proof):
  * Base: Delaunay disk triangulation of N = 256 boundary nodes on the unit circle plus
    interior points, mutated by random 2-2 edge flips and 1-3 stellar insertions.
  * Quadrangulation: each triangle is split into 3 quads (centroid + edge midpoints), giving
    V >= 5000 vertices. The 256 original boundary nodes are the isometry anchors.
  * Genus g is modelled by g "handle shortcuts" (3 short edges joining two far-apart
    interior quads), as in Attack #15; the cellular ribbon structure is not a true genus-g
    surface. Euler / Gauss-Bonnet checks are reported for the underlying disk (chi = 1).
  * Edge weights are scaled so d_G(x, y) >= d_{S^1}(x, y) on all anchor pairs (multi-source
    Dijkstra), then improved by multiplicative-weight rounds shrinking slack edges. Area is
    the sum over quads of the two Heron triangles across a diagonal (a heuristic area).

Run under the RAM watchdog, at most 2 workers (CLAUDE.md):
  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
      experiments/run_2hr_ribbon_quadrangulation_attack.py --workers 2
"""
import argparse
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra
from scipy.spatial import Delaunay

OUT = "results/ribbon_comb_2hr"
N_BND = 256
GENERA = [0, 1, 2, 3, 4, 5]


def base_triangulation(n_int, rng, flips, stellar):
    t = 2 * math.pi * np.arange(N_BND) / N_BND
    bnd = np.c_[np.cos(t), np.sin(t)]
    r = np.sqrt(rng.uniform(0, 0.97, n_int))
    a = rng.uniform(0, 2 * math.pi, n_int)
    pts = np.vstack([bnd, np.c_[r * np.cos(a), r * np.sin(a)]])
    tri = [tuple(s) for s in Delaunay(pts).simplices]
    pts = list(map(tuple, pts))
    # 1-3 stellar moves: insert centroid of random triangles
    for _ in range(stellar):
        i = int(rng.integers(len(tri)))
        a_, b_, c_ = tri[i]
        p = tuple(np.mean([pts[a_], pts[b_], pts[c_]], axis=0))
        pts.append(p)
        m = len(pts) - 1
        tri[i] = (a_, b_, m)
        tri += [(b_, c_, m), (c_, a_, m)]
    # 2-2 flips on random interior edges (only convex quads, keeps an embedding)
    P = np.array(pts)
    done = 0
    for _ in range(flips * 4):
        if done >= flips:
            break
        emap = {}
        for k, T in enumerate(tri):
            for u, v in ((T[0], T[1]), (T[1], T[2]), (T[2], T[0])):
                emap.setdefault((min(u, v), max(u, v)), []).append(k)
        cands = [e for e, ks in emap.items() if len(ks) == 2]
        for e in rng.permutation(len(cands))[: max(1, flips // 4)]:
            u, v = cands[e]
            k1, k2 = emap[(u, v)]
            if k1 >= len(tri) or k2 >= len(tri):
                continue
            x = [w for w in tri[k1] if w not in (u, v)]
            y = [w for w in tri[k2] if w not in (u, v)]
            if len(x) != 1 or len(y) != 1 or set(tri[k1]) & set(tri[k2]) != {u, v}:
                continue
            x, y = x[0], y[0]

            def cr(o, p, q):
                return (P[p][0] - P[o][0]) * (P[q][1] - P[o][1]) - \
                    (P[p][1] - P[o][1]) * (P[q][0] - P[o][0])
            if cr(x, y, u) * cr(x, y, v) >= 0 or cr(u, v, x) * cr(u, v, y) >= 0:
                continue
            tri[k1], tri[k2] = (x, y, u), (x, y, v)
            done += 1
            break
    return P, np.array(tri)


def quadrangulate(P, tri):
    """Each triangle -> 3 quads (vertex, mid, centroid, mid)."""
    nP = len(P)
    mid, pts = {}, [p for p in P]

    def m(u, v):
        k = (min(u, v), max(u, v))
        if k not in mid:
            mid[k] = len(pts)
            pts.append((P[u] + P[v]) / 2)
        return mid[k]
    quads = []
    for a, b, c in tri:
        ab, bc, ca = m(a, b), m(b, c), m(c, a)
        cen = len(pts)
        pts.append((P[a] + P[b] + P[c]) / 3)
        quads += [(a, ab, cen, ca), (b, bc, cen, ab), (c, ca, cen, bc)]
    Q = np.array(quads)
    E = np.vstack([Q[:, [0, 1]], Q[:, [1, 2]], Q[:, [2, 3]], Q[:, [3, 0]]])
    E = np.unique(np.sort(E, axis=1), axis=0)
    return np.array(pts), Q, E, nP


def adjacency(V, edges, w):
    rows = np.r_[edges[:, 0], edges[:, 1]]
    cols = np.r_[edges[:, 1], edges[:, 0]]
    return csr_matrix((np.r_[w, w], (rows, cols)), shape=(V, V))


def boundary_ratio(V, edges, w):
    D = dijkstra(adjacency(V, edges, w), indices=np.arange(N_BND), directed=False)
    Db = D[:, :N_BND]
    k = np.arange(N_BND)
    dk = np.abs(k[:, None] - k[None, :])
    ds1 = 2 * math.pi * np.minimum(dk, N_BND - dk) / N_BND
    np.fill_diagonal(ds1, 1.0)
    ratio = Db / ds1
    np.fill_diagonal(ratio, np.inf)
    return float(ratio.min()), D


def quad_area(Q, eidx, w):
    def L(u, v):
        return w[eidx[(min(u, v), max(u, v))]]
    tot = 0.0
    for a, b, c, d in Q:
        x, y, z, t = L(a, b), L(b, c), L(c, d), L(d, a)
        diag = min(x + y, z + t)  # admissible diagonal a-c length (heuristic)
        for p, q in ((x, y), (z, t)):
            s = (p + q + diag) / 2
            tot += math.sqrt(max(s * (s - p) * (s - q) * (s - diag), 0.0))
    return tot


def gauss_bonnet_disk(pts, Q, nb_mask):
    """Sum of Euclidean angle defects (interior 2pi - sum, boundary pi - sum)."""
    ang = np.zeros(len(pts))
    for f in Q:
        for i in range(4):
            o, p, q = f[i], f[(i + 1) % 4], f[(i - 1) % 4]
            u, v = pts[p] - pts[o], pts[q] - pts[o]
            ang[o] += math.atan2(abs(u[0] * v[1] - u[1] * v[0]), u @ v)
    return float(np.sum(np.where(nb_mask, math.pi, 2 * math.pi) - ang))


def instance(args):
    n_int, g, seed, rounds = args
    t0 = time.time()
    rng = np.random.default_rng(seed)
    P, tri = base_triangulation(n_int, rng, flips=200, stellar=50)
    pts, Q, edges, nP = quadrangulate(P, tri)
    V = len(pts)
    E0 = len(edges)
    chi = V - E0 + len(Q)
    # Gauss-Bonnet on the planar disk: boundary set = vertices on boundary edges of quads
    qcnt = {}
    for f in Q:
        for i in range(4):
            k = (min(f[i], f[(i + 1) % 4]), max(f[i], f[(i + 1) % 4]))
            qcnt[k] = qcnt.get(k, 0) + 1
    qb = np.zeros(V, bool)
    for (u, v), c in qcnt.items():
        if c == 1:
            qb[u] = qb[v] = True
    Bq = sum(1 for c in qcnt.values() if c == 1)
    gb = gauss_bonnet_disk(pts, Q, qb)
    lens = np.linalg.norm(pts[edges[:, 0]] - pts[edges[:, 1]], axis=1)
    cent = pts[Q].mean(axis=1)
    inner = np.where(np.linalg.norm(cent, axis=1) < 0.8)[0]
    extra = []
    for _ in range(g):
        i, j = rng.choice(inner, 2, replace=False)
        extra += [(Q[i, k], Q[j, k]) for k in range(3)]
    if extra:
        edges = np.vstack([edges, np.array(extra)])
        lens = np.r_[lens, np.full(len(extra), 0.02)]
    eidx = {}
    for k, (u, v) in enumerate(edges):
        eidx.setdefault((min(u, v), max(u, v)), k)
    w = lens.copy()
    rmin, _ = boundary_ratio(V, edges, w)
    w /= rmin
    area0 = quad_area(Q, eidx, w)
    best = area0
    for _ in range(rounds):
        rmin, D = boundary_ratio(V, edges, w)
        w /= rmin
        D = np.where(np.isfinite(D), D, 1e9)
        slack = np.full(len(edges), np.inf)
        for s in range(0, len(edges), 4096):  # blocked, never a dense N x E matrix
            sl = slice(s, s + 4096)
            slack[sl] = np.min(np.abs(D[:, edges[sl, 0]] - D[:, edges[sl, 1]])
                               - w[None, sl] * 0.999, axis=0)
        w_new = np.where(slack < 0, w, w * 0.9)
        r2, _ = boundary_ratio(V, edges, w_new)
        w_new /= r2
        a = quad_area(Q, eidx, w_new)
        if a < best:
            best, w = a, w_new
        else:
            break
        del D
    return {"V": int(V), "g": g, "seed": seed, "E": int(E0), "F": int(len(Q)),
            "B": int(Bq), "chi_disk": int(chi),
            "euler_quad_ok": bool(4 * len(Q) + Bq == 2 * E0),
            "gb_defect": gb, "gb_target": 2 * math.pi * chi,
            "area_scaled": area0, "area_best": best, "ratio_2pi": best / (2 * math.pi),
            "secs": time.time() - t0}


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
    sizes = [700, 900, 1200]  # interior base points -> quad V ~ 5k..8.5k
    jsonl = open(os.path.join(OUT, "instances.jsonl"), "a")
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        while time.time() - t0 < args.budget:
            batch = [(sizes[(seed + i) % 3], g, 2000 + seed + i, args.rounds)
                     for i, g in enumerate(GENERA)]
            seed += len(GENERA)
            for rec in ex.map(instance, batch):
                recs.append(rec)
                jsonl.write(json.dumps(rec) + "\n")
                jsonl.flush()
                print(f"[{(time.time()-t0)/60:6.1f} min] g={rec['g']} V={rec['V']} "
                      f"area/2pi={rec['ratio_2pi']:.3f} GB={rec['gb_defect']:.6f}", flush=True)
            if time.time() - last_ck >= 900:
                last_ck = time.time()
                with open(os.path.join(OUT, f"checkpoint_{int((last_ck-t0)//60):04d}min.json"),
                          "w") as f:
                    json.dump({"elapsed_s": last_ck - t0, "n": len(recs), "records": recs}, f)
    write_summary(recs, time.time() - t0)


def write_summary(recs, elapsed):
    with open(os.path.join(OUT, "final.json"), "w") as f:
        json.dump({"elapsed_s": elapsed, "records": recs}, f)
    gb_err = max(abs(r["gb_defect"] - r["gb_target"]) for r in recs)
    lines = ["# Attack #17: Ribbon-graph quadrangulation face-packing (2 h)", "",
             f"Wall clock {elapsed/3600:.2f} h, {len(recs)} instances, N = {N_BND} anchors, "
             f"V in [{min(r['V'] for r in recs)}, {max(r['V'] for r in recs)}], "
             "2 workers under `scripts/memguard.py`.", "",
             "Heuristic numerics only: genus is modelled by handle shortcuts, weights by a",
             "multiplicative-weight descent (not an exact LP/SDP), quad area by a Heron",
             "split. Nothing here proves a bound.", "",
             f"Discrete Gauss-Bonnet on the disk (chi = 1): max |sum defect - 2pi| = "
             f"{gb_err:.2e}. Quadrangulation count 4F + B = 2E held in "
             f"{sum(r['euler_quad_ok'] for r in recs)}/{len(recs)} instances.", "",
             "| g | n | best area | best / 2π | mean / 2π |", "|---|---|---|---|---|"]
    for g in GENERA:
        rs = [r for r in recs if r["g"] == g]
        if rs:
            b = min(r["area_best"] for r in rs)
            lines.append(f"| {g} | {len(rs)} | {b:.4f} | {b/(2*math.pi):.4f} | "
                         f"{np.mean([r['ratio_2pi'] for r in rs]):.4f} |")
    lines += ["", "Lean support: `GromovFillingArea/Combinatorics/"
              "RibbonGraphQuadrangulationFloor.lean`", "(Gauss-Bonnet defect sum = 2π(2-2g-1), "
              "quad count 2F = 2V - 2 + 4g - B, face-sum packing,",
              "hemisphere floor 2π under an explicit isoperimetric hypothesis)."]
    with open("docs/reports/RIBBON_QUADRANGULATION_2HR_RESULTS.md", "w") as f:
        f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
