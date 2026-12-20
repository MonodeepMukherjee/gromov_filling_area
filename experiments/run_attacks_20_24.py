#!/usr/bin/env python3
"""Attacks #20-#24: adversarial area descent on discrete fillings of the round circle.

Model. A filling is a triangulated surface embedded piecewise-linearly in R^d whose boundary is
the fixed equator (N vertices, length ~2*pi). Its metric is approximated by the edge graph
(graph distance >= intrinsic PL distance). We minimise total PL area with Adam on interior
vertex positions, penalising every boundary pair (i, j) whose graph distance falls below the
circle distance c_ij. Final meshes are re-checked on a 4x midpoint subdivision (closer to the
intrinsic metric); r_min = min_ij d_refined/c_ij. A run is only a counterexample *candidate*
if area/2pi < 1 AND r_min >= 0.999. FAC predicts area >= 2pi for every filling. These are
numerical explorations, not proofs.

  #20 disk      genus-0 disks from a hemisphere start, d=4
  #21 handles   orientable genus 1-3 (hole pairs joined by zipper tubes), d=5
  #22 mobius    non-orientable: 1-2 cross-caps (zipper strip onto doubled core), d=5
  #23 crumpled  genus 0-1 from random high-codimension crumpled starts, d=7
  #24 rigidity  hemisphere + small noise: does descent stay at >= 2pi? (local minimality)
"""
import argparse
import json
import os
import time

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra
from scipy.spatial import Delaunay

OUT = "results/attacks_20_24_steiner"
N_B = 48


def hemisphere(V, d, rng):
    th = 2 * np.pi * np.arange(N_B) / N_B
    m = V - N_B
    z = rng.uniform(0.02, 0.99, m)
    ph = rng.uniform(0, 2 * np.pi, m)
    r = np.sqrt(1 - z * z)
    P3 = np.vstack([np.stack([np.cos(th), np.sin(th), 0 * th], 1),
                    np.stack([r * np.cos(ph), r * np.sin(ph), z], 1)])
    tri = Delaunay(P3[:, :2] / (1 + P3[:, 2:3])).simplices
    P = np.zeros((V, d))
    P[:, :3] = P3
    return P, [list(t) for t in tri]


def tri_edges(tris):
    e = np.vstack([tris[:, [0, 1]], tris[:, [1, 2]], tris[:, [2, 0]]])
    return np.unique(np.sort(e, 1), axis=0)


def cut_hole(tris, center, rad, rng):
    """Remove the BFS ball of triangles around vertex `center`; return tris, ordered hole."""
    T = np.array(tris)
    ball = {center}
    for _ in range(rad):
        hit = np.any(np.isin(T, list(ball)), 1)
        ball |= set(T[hit].ravel().tolist())
        ball.discard(-1)
    hit = np.all(np.isin(T, list(ball)), 1)
    if not hit.any():
        return None
    rem = T[hit]
    e = np.sort(np.vstack([rem[:, [0, 1]], rem[:, [1, 2]], rem[:, [2, 0]]]), 1)
    u, cnt = np.unique(e, axis=0, return_counts=True)
    be = u[cnt == 1]
    if np.any(be < N_B):
        return None
    adj = {}
    for a, b in be:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    if any(len(v) != 2 for v in adj.values()):
        return None
    cyc = [be[0][0]]
    prev = -1
    while True:
        nx = [w for w in adj[cyc[-1]] if w != prev][0]
        if nx == cyc[0]:
            break
        prev = cyc[-1]
        cyc.append(nx)
    if len(cyc) != len(adj):
        return None
    keep = T[~hit]
    # interior vertices of the ball become unused: fine (isolated, zero area, no edges)
    return [list(t) for t in keep], cyc


def zipper(A, B):
    """Triangulate the annulus between cycles A and B (any lengths)."""
    out, i, j = [], 0, 0
    la, lb = len(A), len(B)
    while i < la or j < lb:
        if j >= lb or (i < la and i * lb <= j * la):
            out.append([A[i % la], A[(i + 1) % la], B[j % lb]])
            i += 1
        else:
            out.append([A[i % la], B[(j + 1) % lb], B[j % lb]])
            j += 1
    return out


def add_handles(P, tris, g, cross, rng, d):
    """Attach g tubes (pairs of holes) and `cross` cross-caps. Returns P, tris or None."""
    P = list(P)
    V = len(P)
    for kind in ["h"] * g + ["c"] * cross:
        holes = []
        tries = 0
        while len(holes) < (2 if kind == "h" else 1) and tries < 200:
            tries += 1
            c = int(rng.integers(N_B, V))
            used = {v for t in tris for v in t}
            if c not in used or any(c in h for h in holes):
                continue
            res = cut_hole(tris, c, 1, rng)
            if res is None:
                continue
            tris, cyc = res
            holes.append(cyc)
        if len(holes) < (2 if kind == "h" else 1):
            return None
        if kind == "h":
            A, B = holes[0], holes[1][::-1]
            # two intermediate rings, pushed off along a fresh direction
            ca, cb = np.mean([P[v] for v in A], 0), np.mean([P[v] for v in B], 0)
            off = np.zeros(d)
            off[3 + int(rng.integers(0, d - 3))] = 0.3
            rings = [A]
            for s in (1 / 3, 2 / 3):
                k = max(len(A), len(B))
                ids = list(range(len(P), len(P) + k))
                for t in range(k):
                    pa = P[A[int(t * len(A) / k)]] - ca
                    pb = P[B[int(t * len(B) / k)]] - cb
                    P.append((1 - s) * (ca + pa) + s * (cb + pb) + off)
                rings.append(ids)
            rings.append(B)
            for r0, r1 in zip(rings[:-1], rings[1:]):
                tris += zipper(r0, r1)
        else:
            A = holes[0]
            k = max(3, len(A) // 2)
            ca = np.mean([P[v] for v in A], 0)
            ids = list(range(len(P), len(P) + k))
            for t in range(k):
                q = ca.copy()
                q[3 + int(rng.integers(0, d - 3))] += 0.15 * np.cos(2 * np.pi * t / k)
                q[3] += 0.15 * np.sin(2 * np.pi * t / k)
                P.append(q)
            tris += zipper(A, ids + ids)
    return np.array(P), tris


def area_grad(P, T):
    a, b, c = P[T[:, 0]], P[T[:, 1]], P[T[:, 2]]
    u, v = b - a, c - a
    uu, vv, uv = (u * u).sum(1), (v * v).sum(1), (u * v).sum(1)
    G = np.maximum(uu * vv - uv * uv, 1e-18)
    A = 0.5 * np.sqrt(G)
    du = (vv[:, None] * u - uv[:, None] * v) / (4 * A[:, None])
    dv = (uu[:, None] * v - uv[:, None] * u) / (4 * A[:, None])
    g = np.zeros_like(P)
    np.add.at(g, T[:, 1], du)
    np.add.at(g, T[:, 2], dv)
    np.add.at(g, T[:, 0], -du - dv)
    return A.sum(), g


def bdist(P, E, V):
    w = np.linalg.norm(P[E[:, 0]] - P[E[:, 1]], axis=1)
    M = coo_matrix((np.r_[w, w], (np.r_[E[:, 0], E[:, 1]], np.r_[E[:, 1], E[:, 0]])),
                   shape=(V, V)).tocsr()
    return dijkstra(M, indices=np.arange(N_B), return_predecessors=True)


CIRC = None


def circ():
    global CIRC
    if CIRC is None:
        i = np.arange(N_B)
        k = np.abs(i[:, None] - i[None, :])
        CIRC = 2 * np.pi / N_B * np.minimum(k, N_B - k)
    return CIRC


def steiner_struct(T, V, k):
    """Sparse B (points x vertices) placing k points per edge, and all within-triangle pairs."""
    E = tri_edges(T)
    eid = {(a, b): i for i, (a, b) in enumerate(E)}
    t = np.arange(1, k + 1) / (k + 1)
    n = V + len(E) * k
    rr = np.r_[np.arange(V), V + np.repeat(np.arange(len(E) * k), 2)]
    cc = np.r_[np.arange(V), np.stack([np.repeat(E[:, 0], k), np.repeat(E[:, 1], k)], 1).ravel()]
    vv = np.r_[np.ones(V), np.stack([np.tile(1 - t, len(E)), np.tile(t, len(E))], 1).ravel()]
    B = coo_matrix((vv, (rr, cc)), shape=(n, V)).tocsr()
    rows, cols = [], []
    for tri in T:
        ids = list(tri)
        for a, b in ((tri[0], tri[1]), (tri[1], tri[2]), (tri[2], tri[0])):
            e = eid[(min(a, b), max(a, b))]
            ids += list(V + e * k + np.arange(k))
        ids = np.array(ids)
        i, j = np.triu_indices(len(ids), 1)
        rows.append(ids[i])
        cols.append(ids[j])
    return B, np.unique(np.sort(np.stack([np.concatenate(rows), np.concatenate(cols)], 1), 1),
                        axis=0)


def penalty_grad(P, E, V, mu, ST=None):
    if ST is not None:
        B, SE = ST
        _, gX, vm = penalty_grad(B @ P, SE, B.shape[0], mu)
        return 0.0, B.T @ gX, vm
    D, pred = bdist(P, E, V)
    C = circ()
    viol = np.maximum(C - D[:, :N_B], 0.0)
    np.fill_diagonal(viol, 0)
    g = np.zeros_like(P)
    for s in range(N_B):
        w = np.zeros(V)
        w[:N_B] = 2 * mu * viol[s]
        if not w.any():
            continue
        order = np.argsort(-D[s])
        acc = w.copy()
        pr = pred[s]
        for v in order:
            p = pr[v]
            if p < 0 or acc[v] == 0:
                continue
            acc[p] += acc[v]
            dvec = P[v] - P[p]
            dvec /= max(np.linalg.norm(dvec), 1e-12)
            g[v] -= acc[v] * dvec
            g[p] += acc[v] * dvec
    return mu * (viol ** 2).sum() / 2, g, viol.max()


def steiner_check(P, T, k=6):
    B, SE = steiner_struct(np.asarray(T), len(P), k)
    D, _ = bdist(B @ P, SE, B.shape[0])
    C = circ()
    n = np.arange(N_B)
    kk = np.abs(n[:, None] - n)
    far = np.minimum(kk, N_B - kk) >= 3
    return float((D[:, :N_B] / np.where(C > 0, C, 1))[far].min())


KS = 2


def refine_check(P, T):
    """4x midpoint subdivision; min ratio of refined boundary distance to circle distance."""
    E = tri_edges(T)
    V = len(P)
    mid = {(a, b): V + k for k, (a, b) in enumerate(E)}
    P2 = np.vstack([P, 0.5 * (P[E[:, 0]] + P[E[:, 1]])])
    m = lambda a, b: mid[(min(a, b), max(a, b))]
    T2 = []
    for a, b, c in T:
        ab, bc, ca = m(a, b), m(b, c), m(c, a)
        T2 += [[a, ab, ca], [ab, b, bc], [ca, bc, c], [ab, bc, ca]]
    T2 = np.array(T2)
    E2 = tri_edges(T2)
    # add the third-side "diagonals" inside each refined triangle are already edges; fine
    D, _ = bdist(P2, E2, len(P2))
    # boundary midpoints sit on the equator chords; compare original boundary vertices only
    C = circ()
    R = D[:, :N_B] / np.where(C > 0, C, 1)
    np.fill_diagonal(R, np.inf)
    return float(R.min())


def descend(P, T, iters, rng, lr=0.01):
    T = np.array(T)
    E = tri_edges(T)
    V = len(P)
    free = np.ones(V, bool)
    free[:N_B] = False
    m1 = np.zeros_like(P)
    m2 = np.zeros_like(P)
    pg = np.zeros_like(P)
    vmax = 0.0
    ST = steiner_struct(T, V, KS) if KS else None
    hist = []
    for it in range(iters):
        mu = 5.0 * (1 + 20 * it / iters)
        A, ga = area_grad(P, T)
        if it % 4 == 0:
            pen, pg, vmax = penalty_grad(P, E, V, mu, ST)
        g = ga + pg
        g[~free] = 0
        m1 = 0.9 * m1 + 0.1 * g
        m2 = 0.999 * m2 + 0.001 * g * g
        step = lr * (m1 / (1 - 0.9 ** (it + 1))) / (np.sqrt(m2 / (1 - 0.999 ** (it + 1))) + 1e-9)
        P = P - step
        if it % 100 == 0:
            hist.append((it, float(A / (2 * np.pi)), float(vmax)))
    A, _ = area_grad(P, T)
    return P, T, float(A), hist


def task(kind, seed, V, iters):
    rng = np.random.default_rng(seed)
    d = {"disk": 4, "handles": 5, "mobius": 5, "crumpled": 7, "rigidity": 4}[kind]
    P, tris = hemisphere(V, d, rng)
    g = cross = 0
    if kind == "handles":
        g = int(rng.integers(1, 4))
    if kind == "mobius":
        cross = int(rng.integers(1, 3))
    if kind == "crumpled":
        g = int(rng.integers(0, 2))
    if g or cross:
        res = add_handles(P, tris, g, cross, rng, d)
        if res is None:
            return None
        P, tris = res
    if kind == "crumpled":
        P[N_B:] += rng.normal(0, 0.35, (len(P) - N_B, d))
    elif kind == "rigidity":
        P[N_B:] += rng.normal(0, 0.03, (len(P) - N_B, d))
    else:
        P[N_B:, 3:] += rng.normal(0, 0.05, (len(P) - N_B, d - 3))
        if kind == "disk":
            P[N_B:, 2] *= rng.uniform(0.3, 1.0)  # flattened start: tempt the optimiser
    P, T, A, hist = descend(P, tris, iters, rng)
    r = steiner_check(P, T, 6)
    _, pred = None, None
    Dc, _ = bdist(P, tri_edges(T), len(P))
    C = circ()
    R = Dc[:, :N_B] / np.where(C > 0, C, 1)
    np.fill_diagonal(R, np.inf)
    ratio = A / (2 * np.pi)
    # scale-invariant certified-ish quantity: area / (2 pi r^2) with r = min distance ratio
    return dict(kind=kind, seed=seed, V=len(P), genus=g, crosscaps=cross, d=d,
                area_over_2pi=ratio, r_graph=float(R.min()), r_refined=r,
                normalized=ratio / max(min(r, 1.0), 1e-9) ** 2,
                candidate=bool(ratio < 1 and r >= 0.999), hist=hist)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--attack", required=True,
                    choices=["disk", "handles", "mobius", "crumpled", "rigidity"])
    ap.add_argument("--minutes", type=float, default=20)
    ap.add_argument("--iters", type=int, default=1200)
    ap.add_argument("--seed0", type=int, default=0)
    a = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    path = f"{OUT}/{a.attack}.jsonl"
    t0 = time.time()
    seed = a.seed0
    best = None
    while time.time() - t0 < 60 * a.minutes:
        V = int(np.random.default_rng(seed).choice([300, 450, 600]))
        r = task(a.attack, seed, V, a.iters)
        seed += 1
        if r is None:
            continue
        with open(path, "a") as f:
            f.write(json.dumps(r) + "\n")
        if best is None or r["normalized"] < best["normalized"]:
            best = r
        print(f"[{(time.time()-t0)/60:6.1f} min] #{a.attack} seed={r['seed']} V={r['V']} "
              f"g={r['genus']} cc={r['crosscaps']} A/2pi={r['area_over_2pi']:.4f} "
              f"r_ref={r['r_refined']:.4f} norm={r['normalized']:.4f} "
              f"{'CANDIDATE' if r['candidate'] else ''}", flush=True)
    if best:
        print("BEST", json.dumps({k: v for k, v in best.items() if k != "hist"}), flush=True)


if __name__ == "__main__":
    main()
