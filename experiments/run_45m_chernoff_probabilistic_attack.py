#!/usr/bin/env python3
"""Attack #18: Chernoff-Hoeffding antipodal geodesic concentration (45-minute run).

Model. A hemisphere triangulation: V points on the upper unit hemisphere (N = 128 equally
spaced on the equator = boundary circle), triangulated by Delaunay after stereographic
projection to the disk; edge weight = great-circle distance. Genus g in {0,1,2,3} is modelled
by g handles, each a bundle of extra edges between two far patches with weight equal to the
spherical distance of the endpoints. Every edge weight is >= ambient spherical distance, so
(weights inflated by a random factor 1 + Exp(0.25))
graph distance d_g(x, y) >= d_{S^2}(x, y) = d_{S^1}(x, y) for boundary x, y (checked).

Experiments per task (genus g, seed):
  * antipodal chord estimator X = pi * pi / d_g(x, -x) in (0, pi]; sample means of k draws;
    empirical P(|mean - mu| >= t) vs Hoeffding 2 exp(-2 k t^2 / pi^2).
  * random McShane-Whitney potentials f(x) = min_a (h_a + d_g(x, a)) with Rademacher /
    Gaussian anchor heights; check 1-Lipschitz on edges and boundary concentration.
  * random subgraph sparsifiers (spanning tree + each edge kept w.p. p): d_g only grows.
  * area: sum of spherical triangle areas (= 2 pi for the hemisphere) plus handle area >= 0.
These are numerical sanity checks of the Lean inequalities, not a proof of anything.
"""
import argparse
import json
import os
import time
from concurrent.futures import ProcessPoolExecutor, FIRST_COMPLETED, wait

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra, minimum_spanning_tree
from scipy.spatial import Delaunay

OUT = "results/chernoff_45m"
N_B = 128
KS = (4, 8, 16, 32, 64)
TS = np.linspace(0.02, 0.6, 30)


def sph(a, b):
    return np.arccos(np.clip(np.sum(a * b, axis=-1), -1.0, 1.0))


def tri_area(a, b, c):
    num = np.abs(np.einsum("ij,ij->i", a, np.cross(b, c)))
    den = 1 + np.einsum("ij,ij->i", a, b) + np.einsum("ij,ij->i", b, c) \
        + np.einsum("ij,ij->i", c, a)
    return 2 * np.arctan2(num, den)


def build(V, g, rng):
    th = 2 * np.pi * np.arange(N_B) / N_B
    bnd = np.stack([np.cos(th), np.sin(th), np.zeros(N_B)], 1)
    m = V - N_B
    z = rng.uniform(0.0, 1.0, m) * 0.98 + 0.01
    phi = rng.uniform(0, 2 * np.pi, m)
    r = np.sqrt(1 - z * z)
    inner = np.stack([r * np.cos(phi), r * np.sin(phi), z], 1)
    P = np.vstack([bnd, inner])
    proj = P[:, :2] / (1 + P[:, 2:3])
    tri = Delaunay(proj).simplices
    e = np.vstack([tri[:, [0, 1]], tri[:, [1, 2]], tri[:, [2, 0]]])
    e = np.unique(np.sort(e, 1), axis=0)
    area = float(tri_area(P[tri[:, 0]], P[tri[:, 1]], P[tri[:, 2]]).sum())
    handle_area = 0.0
    for _ in range(g):
        i, j = rng.choice(np.arange(N_B, V), 2, replace=False)
        ni = np.argsort(sph(P, P[i]))[:6]
        nj = np.argsort(sph(P, P[j]))[:6]
        extra = np.array([[a, b] for a in ni for b in nj if a != b])
        e = np.vstack([e, np.sort(extra, 1)])
        # a tube of circumference ~ patch diameter and length ~ handle edge length
        handle_area += float(np.mean(sph(P[extra[:, 0]], P[extra[:, 1]]))
                             * 2 * np.max(sph(P[ni], P[i])))
    e = np.unique(e, axis=0)
    # random inflation >= 1 keeps every weight >= spherical distance
    w = sph(P[e[:, 0]], P[e[:, 1]]) * (1 + rng.exponential(0.25, len(e))) + 1e-12
    return P, e, w, area, handle_area


def graph(V, e, w):
    return coo_matrix((np.r_[w, w], (np.r_[e[:, 0], e[:, 1]], np.r_[e[:, 1], e[:, 0]])),
                      shape=(V, V)).tocsr()


def task(args):
    g, seed, V, trials = args
    rng = np.random.default_rng(seed)
    t_start = time.time()
    P, e, w, area, harea = build(V, g, rng)
    G = graph(V, e, w)
    D = dijkstra(G, indices=np.arange(N_B))  # N_B x V, blockwise-small
    DB = D[:, :N_B]
    th = 2 * np.pi * np.arange(N_B) / N_B
    arc = np.abs(th[:, None] - th[None, :])
    arc = np.minimum(arc, 2 * np.pi - arc)
    viol = float(np.max(arc - DB))
    anti = np.array([DB[i, (i + N_B // 2) % N_B] for i in range(N_B)])
    X = np.pi * np.pi / anti  # (0, pi]
    mu = float(X.mean())
    dev = {}
    for k in KS:
        idx = rng.integers(0, N_B, (trials, k))
        means = X[idx].mean(1)
        dev[k] = [float(np.mean(np.abs(means - mu) >= t)) for t in TS]
    # McShane-Whitney potentials from 8 random anchors among all vertices
    lip = 0.0
    pot = {}
    for kind in ("rademacher", "gaussian"):
        sds = []
        for _ in range(8):
            A = rng.choice(N_B, 8, replace=False)
            h = rng.choice([-1.0, 1.0], 8) if kind == "rademacher" else rng.normal(0, 1, 8)
            f = np.min(h[:, None] + D[A], 0)
            lip = max(lip, float(np.max(np.abs(f[e[:, 0]] - f[e[:, 1]]) / w)))
            sds.append(float(np.std(f[:N_B])))
        pot[kind] = float(np.mean(sds))
    # sparsifiers
    sp = {}
    T = minimum_spanning_tree(G).tocoo()
    tree = set(zip(np.minimum(T.row, T.col), np.maximum(T.row, T.col)))
    for p in (0.5, 0.75, 0.9):
        keep = rng.random(len(e)) < p
        keep |= np.array([(a, b) in tree for a, b in e])
        Ds = dijkstra(graph(V, e[keep], w[keep]), indices=np.arange(N_B))[:, :N_B]
        sp[str(p)] = {"min_ratio": float(np.min((Ds + 1e-15) / (DB + 1e-15))),
                      "viol": float(np.max(arc - Ds)),
                      "anti_mean": float(np.mean([Ds[i, (i + N_B // 2) % N_B]
                                                  for i in range(N_B)]))}
    return {"g": g, "seed": seed, "V": V, "E": int(len(e)), "viol": viol,
            "anti_min": float(anti.min()), "anti_mean": float(anti.mean()), "mu": mu,
            "dev": {str(k): v for k, v in dev.items()}, "lip_max": lip, "pot_sd": pot,
            "sparsifier": sp, "area": area, "handle_area": harea,
            "area_total": area + harea, "secs": time.time() - t_start}


def summarize(rows):
    out = {"n": len(rows), "by_genus": {}}
    for g in range(4):
        R = [r for r in rows if r["g"] == g]
        if not R:
            continue
        dev = {k: np.mean([r["dev"][k] for r in R], 0).tolist() for k in map(str, KS)}
        hoeff = {k: np.minimum(1, 2 * np.exp(-2 * int(k) * TS ** 2 / np.pi ** 2)).tolist()
                 for k in map(str, KS)}
        out["by_genus"][g] = {
            "count": len(R), "max_viol": max(r["viol"] for r in R),
            "anti_min": min(r["anti_min"] for r in R),
            "anti_mean": float(np.mean([r["anti_mean"] for r in R])),
            "lip_max": max(r["lip_max"] for r in R),
            "area_min": min(r["area_total"] for r in R),
            "area_hemi_min": min(r["area"] for r in R),
            "sparsifier_min_ratio": min(min(s["min_ratio"] for s in r["sparsifier"].values())
                                        for r in R),
            "sparsifier_max_viol": max(max(s["viol"] for s in r["sparsifier"].values())
                                       for r in R),
            "dev": dev, "hoeffding": hoeff,
            "hoeffding_exceed": int(sum(np.sum(np.array(dev[k]) > np.array(hoeff[k]) + 1e-12)
                                        for k in dev)),
            "pot_sd": {k: float(np.mean([r["pot_sd"][k] for r in R]))
                       for k in ("rademacher", "gaussian")}}
    out["ts"] = TS.tolist()
    out["ks"] = list(KS)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--budget", type=float, default=2300.0)
    ap.add_argument("--V", type=int, default=3000)
    ap.add_argument("--trials", type=int, default=4000)
    a = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    t0 = time.time()
    rows, seed, last_ck = [], 0, t0
    fh = open(os.path.join(OUT, "instances.jsonl"), "w")
    with ProcessPoolExecutor(max_workers=a.workers) as ex:
        pend = set()
        while time.time() - t0 < a.budget:
            while len(pend) < a.workers:
                pend.add(ex.submit(task, (seed % 4, seed, a.V + (seed // 4) % 3 * 500,
                                          a.trials)))
                seed += 1
            done, pend = wait(pend, timeout=30, return_when=FIRST_COMPLETED)
            for f in done:
                r = f.result()
                rows.append(r)
                fh.write(json.dumps(r) + "\n")
                fh.flush()
            if time.time() - last_ck > 300:
                last_ck = time.time()
                ck = f"checkpoint_{int((last_ck - t0) // 60):04d}min.json"
                with open(os.path.join(OUT, ck), "w") as c:
                    json.dump(summarize(rows), c)
                print(f"[{(last_ck - t0) / 60:.1f} min] {len(rows)} instances", flush=True)
        for f in pend:
            r = f.result()
            rows.append(r)
            fh.write(json.dumps(r) + "\n")
    fh.close()
    S = summarize(rows)
    S["elapsed_s"] = time.time() - t0
    with open(os.path.join(OUT, "summary.json"), "w") as c:
        json.dump(S, c, indent=1)
    write_md(S)
    print("done", len(rows), f"{S['elapsed_s']:.0f}s")


def write_md(S):
    L = ["# Attack #18 — Chernoff–Hoeffding antipodal geodesic concentration (45 min)", "",
         f"Instances: {S['n']} triangulated hemispheres (V ∈ {{3000, 3500, 4000}}, "
         f"N = {N_B} boundary nodes), genus g = 0..3 via handle edge bundles. "
         f"Wall clock {S['elapsed_s']:.0f} s.", "",
         "Numerical checks only; no claim about Gromov's conjecture is made.", "",
         "| g | inst | max(d_S1 − d_g) | min d_g(x,−x) | max edge Lip | min area | "
         "sparsifier max viol | emp > Hoeffding |", "|---|---|---|---|---|---|---|---|"]
    for g, s in S["by_genus"].items():
        L.append(f"| {g} | {s['count']} | {s['max_viol']:.2e} | {s['anti_min']:.4f} | "
                 f"{s['lip_max']:.4f} | {s['area_min']:.4f} | "
                 f"{s['sparsifier_max_viol']:.2e} | {s['hoeffding_exceed']} |")
    L += ["", f"2π = {2 * np.pi:.4f}. `max(d_S1 − d_g) ≤ 0` confirms d_g ≥ d_S1; "
          "`emp > Hoeffding` counts (k, t) grid points where the empirical deviation "
          "frequency exceeded 2exp(−2kt²/π²) (expected 0). Edge Lipschitz ≤ 1 checks the "
          "McShane–Whitney lemma. Area = spherical-excess sum (hemisphere 2π) plus handles.",
          "", "Lean: `GromovFillingArea/Combinatorics/ChernoffGeodesicConcentration.lean`."]
    open("docs/reports/CHERNOFF_PROBABILISTIC_45M_RESULTS.md", "w").write("\n".join(L) + "\n")


if __name__ == "__main__":
    main()
