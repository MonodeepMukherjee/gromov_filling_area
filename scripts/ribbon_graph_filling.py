#!/usr/bin/env python3
"""Ribbon-graph (fat-graph) fillings of the circle of length 2*pi.

Test of the proposal: thicken a one-face ribbon graph G (genus g) to a surface of
width eps; its boundary is a single cycle of length 2*L(G) = 2*pi, its area is
~ eps*pi -> 0.  It is a *filling* only if d_G(x, y) >= d_S1(x, y) for boundary
points.  Since the boundary-to-graph map is a quotient, d_G <= d_S1 always, so
the relevant quantity is the isometry deficit

    delta(G, l) = max_{x,y in S1} d_S1(x, y) - d_G(pi(x), pi(y))   (>= 0),

minimised over edge lengths l.  delta = 0 would be an isometric filling of area
-> 0, contradicting Gromov's lower bound, so we expect delta > 0 for every genus;
the experiment measures how much handles (genus >= 1) reduce it.

One-face maps with n edges <-> orientable side pairings of a 2n-gon.
"""
import argparse
import json
import math
import os

import numpy as np
from scipy.optimize import minimize
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import shortest_path

TWO_PI = 2 * math.pi


def pairings(m):
    """All perfect matchings of range(m) as tuples p with p[p[i]] = i."""
    def rec(rest):
        if not rest:
            yield []
            return
        a = rest[0]
        for j in range(1, len(rest)):
            b = rest[j]
            for tail in rec(rest[1:j] + rest[j + 1:]):
                yield [(a, b)] + tail
    for match in rec(list(range(m))):
        p = [0] * m
        for a, b in match:
            p[a], p[b] = b, a
        yield tuple(p)


def vertex_classes(p):
    """Glue side i to side p[i] reversed: polygon vertex i ~ p[i]+1, i+1 ~ p[i]."""
    m = len(p)
    parent = list(range(m))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for i in range(m):
        j = p[i]
        for a, b in ((i, (j + 1) % m), ((i + 1) % m, j)):
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb
    roots = sorted({find(i) for i in range(m)})
    idx = {r: k for k, r in enumerate(roots)}
    return [idx[find(i)] for i in range(m)], len(roots)


class RibbonMap:
    def __init__(self, p, k):
        self.p, self.k, self.m = p, k, len(p)
        self.n = self.m // 2
        self.vcls, self.V = vertex_classes(p)
        self.genus = (self.n + 1 - self.V) // 2
        canon = [i for i in range(self.m) if i < p[i]]
        self.edge_of = [0] * self.m
        for e, i in enumerate(canon):
            self.edge_of[i] = self.edge_of[p[i]] = e
        self.canon = canon
        # node ids: graph vertices 0..V-1, then (k-1) interior nodes per edge
        self.N = self.V + self.n * (k - 1)
        # boundary sample s = i*k + t (t=0..k-1): fraction t/k along side i
        bnode = []
        for i in range(self.m):
            e, forward = self.edge_of[i], i < p[i]
            for t in range(k):
                tt = t if forward else k - t
                if tt == 0:
                    bnode.append(self.vcls[i] if forward else self.vcls[p[i]])
                elif tt == k:
                    bnode.append(self.vcls[(i + 1) % self.m] if forward
                                 else self.vcls[(p[i] + 1) % self.m])
                else:
                    bnode.append(self.V + e * (k - 1) + tt - 1)
        self.bnode = np.array(bnode)
        rows, cols, which = [], [], []
        for e, i in enumerate(canon):
            chain = ([self.vcls[i]] + [self.V + e * (k - 1) + t for t in range(k - 1)]
                     + [self.vcls[(i + 1) % self.m]])
            for a, b in zip(chain, chain[1:]):
                rows.append(a)
                cols.append(b)
                which.append(e)
        self.rows, self.cols = np.array(rows), np.array(cols)
        self.which = np.array(which)

    def deficit_matrix(self, lengths):
        lengths = np.asarray(lengths)
        w = lengths[self.which] / self.k
        # parallel edges / loops: keep min weight via dense build (N is small)
        dense = np.full((self.N, self.N), np.inf)
        for a, b, x in zip(self.rows, self.cols, w):
            if a != b and x < dense[a, b]:
                dense[a, b] = dense[b, a] = x
        dense[~np.isfinite(dense)] = 0
        D = shortest_path(coo_matrix(dense).tocsr(), directed=False)
        side_len = lengths[self.edge_of]
        pos = np.concatenate([np.cumsum(np.r_[0, side_len[:-1]])[i] + side_len[i]
                              * np.arange(self.k) / self.k for i in range(self.m)])
        diff = np.abs(pos[:, None] - pos[None, :])
        ds1 = np.minimum(diff, TWO_PI - diff)
        dg = D[np.ix_(self.bnode, self.bnode)]
        return ds1 - dg, pos

    def deficit(self, lengths):
        return float(self.deficit_matrix(lengths)[0].max())


def lengths_from(z):
    w = np.exp(z - z.max())
    return math.pi * w / w.sum()


def optimise(rm, starts, rng):
    best = (rm.deficit(np.full(rm.n, math.pi / rm.n)), np.full(rm.n, math.pi / rm.n))
    for s in range(starts):
        z0 = np.zeros(rm.n) if s == 0 else rng.normal(0, 0.7, rm.n)
        res = minimize(lambda z: rm.deficit(lengths_from(z)), z0, method="Nelder-Mead",
                       options={"maxiter": 400 * rm.n, "xatol": 1e-5, "fatol": 1e-7})
        if res.fun < best[0]:
            best = (float(res.fun), lengths_from(res.x))
    return best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nmax", type=int, default=6)
    ap.add_argument("--k", type=int, default=10)
    ap.add_argument("--top", type=int, default=12)
    ap.add_argument("--starts", type=int, default=6)
    ap.add_argument("--out", default="results/ribbon_graph")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    rng = np.random.default_rng(0)
    summary, best_maps = [], {}
    for n in range(1, a.nmax + 1):
        by_genus = {}
        for p in pairings(2 * n):
            rm = RibbonMap(p, a.k)
            if rm.V == 0:
                continue
            d0 = rm.deficit(np.full(n, math.pi / n))
            by_genus.setdefault(rm.genus, []).append((d0, p))
        for g, lst in sorted(by_genus.items()):
            lst.sort()
            opt = []
            for d0, p in lst[:a.top]:
                rm = RibbonMap(p, a.k)
                d, L = optimise(rm, a.starts, rng)
                opt.append((d, p, L, d0))
            opt.sort(key=lambda r: r[0])
            d, p, L, d0 = opt[0]
            rec = {"n_edges": n, "genus": g, "count": len(lst),
                   "best_equal_weight_deficit": lst[0][0],
                   "median_equal_weight_deficit": float(np.median([x[0] for x in lst])),
                   "best_opt_deficit": d, "pairing": list(p),
                   "lengths": [float(x) for x in L],
                   "thickened_area_per_eps": math.pi}
            summary.append(rec)
            key = (g, n)
            best_maps[key] = rec
            print(f"n={n} g={g} maps={len(lst):6d} eq-best={lst[0][0]:.4f} "
                  f"opt={d:.4f}  (delta/pi={d / math.pi:.4f})", flush=True)
    with open(os.path.join(a.out, "summary.json"), "w") as f:
        json.dump({"k": a.k, "records": summary}, f, indent=1)


if __name__ == "__main__":
    main()
