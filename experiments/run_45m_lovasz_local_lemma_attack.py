#!/usr/bin/env python3
"""Attack #19: Lovasz Local Lemma / Moser-Tardos geodesic tube packing (45-minute run).

Model (same hemisphere triangulation as Attack #18): V points on the upper unit hemisphere,
N = 128 equally spaced on the equator, Delaunay after stereographic projection, edge weight =
great-circle length times a random factor >= 1, so d_g(x, y) >= d_{S^1}(x, y) on the boundary
(checked). Genus g in {0..4}: g handles = bundles of extra edges between far patches.

Per instance: K tube "slots"; slot k owns a pool of candidate boundary-to-boundary shortest
paths (endpoints >= pi/4 apart on the circle). A tube = triangles incident to path vertices.
Bad event A_{kl}: the tubes chosen in slots k, l share a triangle. We estimate
p = max P(A_{kl}), d = 2(K-2) (events sharing a slot), test e p (d+1) <= 1, and run
Moser-Tardos (resample both slots of a violated event) recording resamplings vs K(K-1)/2/d.
Packed area of disjoint tubes is reported; by disjointness it is <= the total triangle area
(2 pi up to discretisation) -- the Lean lemma `disjoint_tube_area_le` -- so it is an upper
rather than a lower bound. Numerical sanity checks only, not a proof.
"""
import argparse
import json
import os
import time
from concurrent.futures import ProcessPoolExecutor, FIRST_COMPLETED, wait

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra
from scipy.spatial import Delaunay

OUT = "results/lll_45m"
N_B = 128
GENERA = (0, 1, 2, 3, 4)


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
    z = rng.uniform(0.01, 0.99, m)
    phi = rng.uniform(0, 2 * np.pi, m)
    r = np.sqrt(1 - z * z)
    P = np.vstack([bnd, np.stack([r * np.cos(phi), r * np.sin(phi), z], 1)])
    tri = Delaunay(P[:, :2] / (1 + P[:, 2:3])).simplices
    e = np.vstack([tri[:, [0, 1]], tri[:, [1, 2]], tri[:, [2, 0]]])
    e = np.unique(np.sort(e, 1), axis=0)
    tarea = tri_area(P[tri[:, 0]], P[tri[:, 1]], P[tri[:, 2]])
    for _ in range(g):
        i, j = rng.choice(np.arange(N_B, V), 2, replace=False)
        ni = np.argsort(sph(P, P[i]))[:6]
        nj = np.argsort(sph(P, P[j]))[:6]
        extra = np.array([[a, b] for a in ni for b in nj if a != b])
        e = np.vstack([e, np.sort(extra, 1)])
    e = np.unique(e, axis=0)
    w = sph(P[e[:, 0]], P[e[:, 1]]) * (1 + rng.exponential(0.25, len(e))) + 1e-12
    G = coo_matrix((np.r_[w, w], (np.r_[e[:, 0], e[:, 1]], np.r_[e[:, 1], e[:, 0]])),
                   shape=(V, V)).tocsr()
    return P, tri, tarea, G


def vert_tris(V, tri):
    vt = [[] for _ in range(V)]
    for t, (a, b, c) in enumerate(tri):
        vt[a].append(t)
        vt[b].append(t)
        vt[c].append(t)
    return vt


def candidates(G, vt, rng, n_src, per_src):
    src = rng.choice(N_B, n_src, replace=False)
    D, pred = dijkstra(G, indices=src, return_predecessors=True)
    out, min_ratio = [], np.inf
    for r, s in enumerate(src):
        gap = np.minimum(np.abs(np.arange(N_B) - s), N_B - np.abs(np.arange(N_B) - s))
        circ = 2 * np.pi * gap / N_B
        ok = gap > 0
        min_ratio = min(min_ratio, float(np.min(D[r, :N_B][ok] / circ[ok])))
        far = np.where(gap >= N_B // 8)[0]
        for t in rng.choice(far, min(per_src, len(far)), replace=False):
            path, v = [], t
            while v != s and v >= 0:
                path.append(v)
                v = pred[r, v]
            path.append(s)
            tubes = set()
            for v in path:
                tubes.update(vt[v])
            out.append(frozenset(tubes))
    return out, min_ratio


def task(args):
    g, seed, V, K = args
    rng = np.random.default_rng(seed)
    P, tri, tarea, G = build(V, g, rng)
    vt = vert_tris(V, tri)
    cands, min_ratio = candidates(G, vt, rng, 24, 12)
    pools = [list(rng.choice(len(cands), max(4, len(cands) // K), replace=False))
             for _ in range(K)]
    # estimate p = max_{k<l} P(A_kl) by Monte Carlo
    pmax, S = 0.0, 200
    for k in range(K):
        for l in range(k + 1, K):
            hits = 0
            for _ in range(S):
                a = cands[pools[k][rng.integers(len(pools[k]))]]
                b = cands[pools[l][rng.integers(len(pools[l]))]]
                hits += not a.isdisjoint(b)
            pmax = max(pmax, hits / S)
    d = 2 * (K - 2)
    lll_ok = bool(np.e * pmax * (d + 1) <= 1)
    # Moser-Tardos
    choice = [pools[k][rng.integers(len(pools[k]))] for k in range(K)]
    resamples, cap = 0, 20000
    while resamples < cap:
        bad = None
        for k in range(K):
            for l in range(k + 1, K):
                if not cands[choice[k]].isdisjoint(cands[choice[l]]):
                    bad = (k, l)
                    break
            if bad:
                break
        if bad is None:
            break
        for k in bad:
            choice[k] = pools[k][rng.integers(len(pools[k]))]
        resamples += 1
    done = resamples < cap
    packed = float(sum(tarea[list(cands[c])].sum() for c in choice)) if done else 0.0
    return {"g": g, "seed": seed, "V": V, "K": K, "p": pmax, "d": d,
            "e_p_d1": float(np.e * pmax * (d + 1)), "lll_ok": lll_ok,
            "resamples": resamples, "mt_bound": K * (K - 1) / 2 / max(d, 1),
            "terminated": done, "packed_area": packed, "total_area": float(tarea.sum()),
            "min_dg_over_dS1": min_ratio}


def summarize(rows):
    S = {}
    for g in GENERA:
        R = [r for r in rows if r["g"] == g]
        if not R:
            continue
        T = [r for r in R if r["terminated"]]
        S[str(g)] = {
            "n": len(R), "terminated": len(T),
            "lll_ok": sum(r["lll_ok"] for r in R),
            "mean_e_p_d1": float(np.mean([r["e_p_d1"] for r in R])),
            "mean_resamples": float(np.mean([r["resamples"] for r in T])) if T else None,
            "max_packed_area": max((r["packed_area"] for r in T), default=0.0),
            "mean_packed_area": float(np.mean([r["packed_area"] for r in T])) if T else 0.0,
            "frac_packed_gt_2pi": float(np.mean([r["packed_area"] > 2 * np.pi for r in T]))
            if T else 0.0,
            "max_packed_over_total": max((r["packed_area"] / r["total_area"] for r in T),
                                         default=0.0),
            "min_dg_over_dS1": float(min(r["min_dg_over_dS1"] for r in R)),
        }
    return S


def write_md(S, n, elapsed):
    L = ["# Attack #19 — Lovász Local Lemma / Moser–Tardos tube packing (45 min)", "",
         f"{n} instances in {elapsed / 60:.1f} min (V ≥ 3500, N = {N_B}, genus 0–4, "
         "run under `scripts/memguard.py --max-gb 3`, 2 workers).", "",
         "| g | n | MT terminated | LLL e·p·(d+1) ≤ 1 | mean e·p·(d+1) | mean resamples "
         "| mean packed area | max packed area | frac > 2π | max packed/total "
         "| min d_g/d_S¹ |",
         "|---|---|---|---|---|---|---|---|---|---|---|"]
    for g, s in S.items():
        mr = "—" if s["mean_resamples"] is None else f"{s['mean_resamples']:.1f}"
        L.append(f"| {g} | {s['n']} | {s['terminated']} | {s['lll_ok']} | "
                 f"{s['mean_e_p_d1']:.2f} | {mr} | {s['mean_packed_area']:.3f} | "
                 f"{s['max_packed_area']:.3f} | {s['frac_packed_gt_2pi']:.2f} | "
                 f"{s['max_packed_over_total']:.3f} | {s['min_dg_over_dS1']:.3f} |")
    L += ["", "## Reading", "",
          "Disjoint tubes cannot carry more area than the triangulation holds "
          "(`disjoint_tube_area_le`): packed area ≤ total ≈ 2π, plus nothing from handles "
          "here since handle edges add no triangles. So the packed area is an *upper*-bound "
          "quantity; this run gives no lower bound on filling area. Rows where "
          "e·p·(d+1) > 1 mean the symmetric LLL hypothesis fails for these dependency "
          "graphs; Moser–Tardos may still terminate empirically.",
          "", "Lean: `GromovFillingArea/Combinatorics/LovaszLocalTubePacking.lean`."]
    open("docs/reports/LOVASZ_LOCAL_LEMMA_45M_RESULTS.md", "w").write("\n".join(L) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--budget", type=float, default=2300)
    a = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    t0, last_ck, rows, seed = time.time(), time.time(), [], 0
    fh = open(os.path.join(OUT, "instances.jsonl"), "w")

    def nxt():
        nonlocal seed
        seed += 1
        return (GENERA[seed % 5], seed, int(3500 + 500 * ((seed // 5) % 3)),
                int(4 + (seed // 15) % 5))

    with ProcessPoolExecutor(max_workers=a.workers) as ex:
        pend = set()
        while time.time() - t0 < a.budget:
            while len(pend) < a.workers:
                pend.add(ex.submit(task, nxt()))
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
    with open(os.path.join(OUT, "summary.json"), "w") as c:
        json.dump(S, c, indent=1)
    write_md(S, len(rows), time.time() - t0)
    print(json.dumps(S, indent=1))


if __name__ == "__main__":
    main()
