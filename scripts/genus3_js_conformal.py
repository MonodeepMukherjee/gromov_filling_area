#!/usr/bin/env python3
"""Genus-3, one-boundary fillings of the circle of length 2*pi: convex conformal search.

Surface model (Jenkins-Strebel / ribbon-graph type).  A one-vertex chord diagram
sigma on 2n = 12 half-edges whose face permutation h -> sigma(h) - 1 is one 12-cycle
gives a ribbon graph of genus 3 with ONE boundary component.  Thicken it: each edge is
a flat strip [0, L_e] x [0, W] (the horizontal cylinders/strips of a Jenkins-Strebel
differential), the vertex is a flat disk (polar mesh) whose outer ring carries the
12 strip ends in cyclic order.  The strip lengths L_e (and the chord diagram) are the
moduli; asymmetric L_e break every ribbon-graph automorphism, in particular any
hyperelliptic-type involution.

On each fixed conformal surface we solve the CONVEX problem
    minimise  Area(rho) = sum_v A_v rho_v^2
    s.t.      len_rho(path) >= d_S1(p, q)  for all boundary pairs p, q and all paths,
              each boundary edge has rho-length 2*pi / N_b (uniform parametrisation),
by cutting planes (shortest paths found by Dijkstra, violated ones added).
Every cutting-plane iterate solves a relaxation, so its area is a rigorous LOWER
bound for the discrete optimum on that mesh even when the iteration cap is hit.
The same discretisation applied to a disk (n = 0) calibrates the grid bias: Gromov's
filling area for the disk is 2*pi (hemisphere), so the decisive number is
    ratio = Area(genus 3) / Area(disk, same mesh).
ratio < 1 would be a discrete counterexample signal to the filling area conjecture.
"""
import argparse
import json
import math
import time

import cvxpy as cp
import numpy as np
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.csgraph import dijkstra

TWO_PI = 2 * math.pi


# ---------------------------------------------------------------- chord diagrams
def one_face(sigma):
    m = len(sigma)
    h, seen = 0, 0
    while True:
        h = (sigma[h] - 1) % m
        seen += 1
        if h == 0:
            return seen == m


def random_one_face(n, rng):
    while True:
        perm = rng.permutation(2 * n)
        sigma = [0] * (2 * n)
        for a, b in zip(perm[::2], perm[1::2]):
            sigma[a], sigma[b] = int(b), int(a)
        if one_face(sigma):
            return sigma


def diagram_symmetries(sigma, lengths):
    """Rotations/reflections of the 2n-gon preserving pairing and edge lengths."""
    m = len(sigma)
    eid = {a: e for e, a in enumerate(sorted(h for h in range(m) if h < sigma[h]))}
    lab = {h: lengths[eid[min(h, sigma[h])]] for h in range(m)}
    count = 0
    for s in range(m):
        for refl in (False, True):
            f = (lambda h: (-h + s) % m) if refl else (lambda h: (h + s) % m)
            if all(f(sigma[h]) == sigma[f(h)] and lab[f(h)] == lab[h] for h in range(m)):
                count += 1
    return count  # includes identity


# ---------------------------------------------------------------- mesh
class Mesh:
    def __init__(self):
        self.area = []
        self.edges = {}  # (u, v) -> reference length

    def node(self, a):
        self.area.append(a)
        return len(self.area) - 1

    def edge(self, u, v, h):
        if u != v:
            self.edges[(min(u, v), max(u, v))] = h


def build(sigma, lengths, W, rings, ring_nodes=None):
    """Return mesh, ordered boundary node cycle, node coordinates for plotting."""
    n = len(sigma) // 2
    N = ring_nodes or 2 * n * W
    M = Mesh()
    meta = {}
    R = N / TWO_PI
    dth = TWO_PI / N
    radii = [R * math.exp(-dth * (rings - k)) for k in range(rings + 1)]
    ring = []
    for k, r in enumerate(radii):
        dr = (radii[k] - radii[k - 1]) if k else r
        a = r * dth * (dr if k < rings else dr / 2)
        ids = [M.node(a) for _ in range(N)]
        for t, v in enumerate(ids):
            meta[v] = ("disk", k, t)
        ring.append(ids)
    c = M.node(math.pi * (radii[0] / 2) ** 2)
    meta[c] = ("center",)
    for k in range(rings + 1):
        for t in range(N):
            M.edge(ring[k][t], ring[k][(t + 1) % N], radii[k] * dth)
            if k:
                dr = radii[k] - radii[k - 1]
                M.edge(ring[k][t], ring[k - 1][t], dr)
                dg = math.hypot(dr, radii[k] * dth)
                M.edge(ring[k][t], ring[k - 1][(t + 1) % N], dg)
                M.edge(ring[k][(t + 1) % N], ring[k - 1][t], dg)
        if k == 0:
            for t in range(N):
                M.edge(c, ring[0][t], radii[0])
    outer = ring[-1]
    if n == 0:
        return M, list(outer), meta
    # strips: edge e between half-edges a < b, nodes (i, j), i = 0..L, j = 0..W-1
    strips = {}
    for e, a in enumerate(sorted(h for h in range(2 * n) if h < sigma[h])):
        b, L = sigma[a], lengths[e]
        g = {}
        for i in range(L + 1):
            for j in range(W):
                if i == 0:
                    g[i, j] = outer[a * W + j]
                elif i == L:
                    g[i, j] = outer[b * W + (W - 1 - j)]
                else:
                    g[i, j] = M.node(1.0)
                    meta[g[i, j]] = ("strip", e, i, j)
        for i in range(L + 1):
            for j in range(W):
                if i < L:
                    M.edge(g[i, j], g[i + 1, j], 1.0)
                if j < W - 1:
                    if 0 < i < L:
                        M.edge(g[i, j], g[i, j + 1], 1.0)
                    if i < L:
                        M.edge(g[i, j], g[i + 1, j + 1], math.sqrt(2))
                        M.edge(g[i, j + 1], g[i + 1, j], math.sqrt(2))
        strips[a] = (g, L, False)
        strips[b] = (g, L, True)
    # boundary walk: from half-edge h along side with outer index hW + W - 1
    bd, h = [], 0
    for _ in range(2 * n):
        g, L, rev = strips[h]
        if not rev:
            bd += [g[i, W - 1] for i in range(L + 1)]
        else:
            bd += [g[i, 0] for i in range(L, -1, -1)]
        h = (sigma[h] - 1) % (2 * n)
    return M, bd, meta


# ---------------------------------------------------------------- convex solve
def solve(M, bd, iters=40, per_iter=800, tol=1e-3, log=None):
    nv = len(M.area)
    E = np.array(list(M.edges.keys()))
    hE = np.array(list(M.edges.values()))
    nb = len(bd)
    seg = TWO_PI / nb
    d_bd = lambda i, j: seg * min(abs(i - j), nb - abs(i - j))
    eidx = {tuple(e): k for k, e in enumerate(E)}
    rho = cp.Variable(nv, nonneg=True)
    A = np.array(M.area)
    # boundary edges: fixed rho-length
    beq = []
    for i in range(nb):
        u, v = bd[i], bd[(i + 1) % nb]
        k = eidx[(min(u, v), max(u, v))]
        beq.append((u, v, hE[k]))
    rows, cols, vals, rhs = [], [], [], []
    for r, (u, v, h) in enumerate(beq):
        rows += [r, r]
        cols += [u, v]
        vals += [h / 2, h / 2]
    Beq = csr_matrix((vals, (rows, cols)), shape=(nb, nv))
    cons_rows, cons_rhs = [], []
    src = sorted(set(range(0, nb, max(1, nb // 64))))
    hist = []
    rho_v = np.ones(nv) * (TWO_PI / nb)
    for it in range(iters):
        if cons_rows:
            C = coo_matrix(
                (np.concatenate([r[2] for r in cons_rows]),
                 (np.concatenate([np.full(len(r[1]), i) for i, r in enumerate(cons_rows)]),
                  np.concatenate([r[1] for r in cons_rows]))),
                shape=(len(cons_rows), nv)).tocsr()
            cons = [Beq @ rho == seg, C @ rho >= np.array(cons_rhs)]
        else:
            cons = [Beq @ rho == seg]
        prob = cp.Problem(cp.Minimize(cp.sum(cp.multiply(A, cp.square(rho)))), cons)
        prob.solve(solver=cp.CLARABEL)
        rho_v = np.maximum(rho.value, 0)
        w = hE * (rho_v[E[:, 0]] + rho_v[E[:, 1]]) / 2 + 1e-12
        G = csr_matrix((np.r_[w, w], (np.r_[E[:, 0], E[:, 1]], np.r_[E[:, 1], E[:, 0]])),
                       shape=(nv, nv))
        srcn = [bd[i] for i in src]
        D, P = dijkstra(G, indices=srcn, return_predecessors=True)
        viol = []
        worst = 0.0
        for si, i in enumerate(src):
            for j in range(nb):
                need = d_bd(i, j)
                gap = need - D[si, bd[j]]
                worst = max(worst, gap / TWO_PI)
                if gap > tol * need:
                    viol.append((gap, si, j))
        area = float(prob.value)
        hist.append({"iter": it, "area": area, "worst_rel_violation": worst,
                     "n_cons": len(cons_rows), "n_viol": len(viol)})
        if log:
            log(f"  it {it:2d} area {area:.4f} worst {worst:.2e} viol {len(viol)}")
        if not viol:
            break
        viol.sort(reverse=True)
        for gap, si, j in viol[:per_iter]:
            path, v, s = [], bd[j], srcn[si]
            while v != s:
                path.append((P[si, v], v))
                v = P[si, v]
            coef = {}
            for u, v in path:
                k = eidx[(min(u, v), max(u, v))]
                coef[u] = coef.get(u, 0) + hE[k] / 2
                coef[v] = coef.get(v, 0) + hE[k] / 2
            ks = np.array(list(coef.keys()))
            cons_rows.append((None, ks, np.array([coef[k] for k in ks])))
            cons_rhs.append(d_bd(src[si], j))
    # final distance matrix on sources for plotting
    return {"area": hist[-1]["area"], "rho": rho_v, "hist": hist, "src": src,
            "D": D[:, bd], "nb": nb, "converged": not viol}


# ---------------------------------------------------------------- driver
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--W", type=int, default=4)
    ap.add_argument("--rings", type=int, default=12)
    ap.add_argument("--trials", type=int, default=24)
    ap.add_argument("--Lbar", type=int, default=4)
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--out", default="results/genus3_js_conformal")
    a = ap.parse_args()
    rng = np.random.default_rng(a.seed)
    import os
    os.makedirs(a.out, exist_ok=True)
    say = lambda s: print(s, flush=True)
    runs = []

    def run(tag, sigma, lengths, N=None):
        t0 = time.time()
        M, bd, meta = build(sigma, lengths, a.W, a.rings, ring_nodes=N)
        say(f"[{tag}] nodes {len(M.area)} boundary {len(bd)} lengths {lengths}")
        r = solve(M, bd, log=say)
        sym = diagram_symmetries(sigma, lengths) if sigma else None
        rec = {"tag": tag, "sigma": sigma, "lengths": lengths, "area": r["area"],
               "symmetries": sym, "nb": r["nb"], "nodes": len(M.area),
               "converged": r["converged"], "hist": r["hist"],
               "secs": round(time.time() - t0, 1)}
        np.savez_compressed(f"{a.out}/{tag}.npz", rho=r["rho"], D=r["D"],
                            src=np.array(r["src"]), bd=np.array(bd),
                            area=np.array(M.area),
                            meta=np.array([json.dumps(meta[k]) if k in meta else "[]"
                                           for k in range(len(M.area))]))
        runs.append(rec)
        say(f"[{tag}] area {r['area']:.4f}  ({r['area'] / TWO_PI:.4f} x 2pi) "
            f"sym {sym} {rec['secs']}s")
        return rec

    # calibration disks: same angular resolution as genus-3 boundaries
    disk = run("disk", [], [], N=2 * 6 * a.W)
    # genus-3: symmetric seeds (regular 12-gon gluing a b a^-1 b^-1 ..., equal lengths)
    sym_sigma = [None] * 12
    for blk in range(3):  # commutator blocks: half-edges 4k..4k+3 pair (0,2),(1,3)
        o = 4 * blk
        sym_sigma[o], sym_sigma[o + 2] = o + 2, o
        sym_sigma[o + 1], sym_sigma[o + 3] = o + 3, o + 1
    assert one_face(sym_sigma), "commutator diagram should be one-face"
    Lbar = a.Lbar
    run("g3_symmetric_eq", sym_sigma, [Lbar] * 6)
    for t in range(a.trials):
        sigma = random_one_face(6, rng)
        lengths = [int(x) for x in rng.integers(2, 2 * Lbar, size=6)]
        run(f"g3_rand{t:02d}", sigma, lengths)
    best = min((r for r in runs if r["tag"] != "disk"), key=lambda r: r["area"])
    summary = {"W": a.W, "rings": a.rings, "disk_area": disk["area"],
               "disk_over_2pi": disk["area"] / TWO_PI, "best": best["tag"],
               "best_area": best["area"], "best_ratio_to_disk": best["area"] / disk["area"],
               "runs": runs}
    with open(f"{a.out}/summary.json", "w") as f:
        json.dump(summary, f, indent=1)
    say(f"BEST {best['tag']} ratio to disk {best['area'] / disk['area']:.4f}")


if __name__ == "__main__":
    main()
