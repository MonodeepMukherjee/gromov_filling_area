#!/usr/bin/env python3
"""Direction 5: least number of triangles filling the cycle C_n without shortcuts, any genus.

Let H be the Helly hull of C_n: integer functions f on C_n, f(i)+f(j) >= d(i,j), pointwise
minimal; f ~ g when max|f-g| <= 1.  H contains C_n isometrically and every graph map
C_n -> H that does not increase distances extends to any graph containing C_n isometrically
(Helly graphs are absolute retracts).  So a triangulated filling K maps to H, and the image is a
2-chain of triangles with boundary C_n and at most as many triangles.  Conversely an integer
(mod 2) chain glues to an oriented (possibly non-orientable) surface without shortcuts.  Hence
    T_Z(n), T_2(n) = least l1 norm of an integer / size of a mod 2 chain  = exact minima
over all oriented / all surfaces of every genus.  T_Q is the LP relaxation.
"""
import argparse
import itertools
import json
import time
from pathlib import Path

import networkx as nx
import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

OUT = Path(__file__).resolve().parents[2] / "results" / "directions"


def hull(n):
    d = np.array([[min(abs(i - j), n - abs(i - j)) for j in range(n)] for i in range(n)])
    out = []

    def rec(f):
        k = len(f)
        if k == n:
            if abs(f[0] - f[-1]) <= 1:
                g = np.array(f)
                M = g[:, None] + g[None] - d
                if (M == 0).any(1).all():
                    out.append(tuple(f))
            return
        lo = max([0] + [d[i, k] - f[i] for i in range(k)])
        for v in range(max(lo, f[-1] - 1) if f else 0, min(n // 2, f[-1] + 1) + 1 if f
                       else n // 2 + 1):
            rec(f + [v])

    rec([])
    V = np.array(out)
    idx = {v: i for i, v in enumerate(out)}
    return V, [idx[tuple(d[i].tolist())] for i in range(n)]


def complex_(V):
    m = len(V)
    adj = [set() for _ in range(m)]
    for i in range(m):
        for j in np.flatnonzero(np.abs(V[i + 1:] - V[i]).max(1) <= 1) + i + 1:
            adj[i].add(int(j))
            adj[int(j)].add(i)
    E = [(i, j) for i in range(m) for j in adj[i] if i < j]
    T = [(i, j, k) for i, j in E for k in adj[i] & adj[j] if k > j]
    return E, T


def solve(n, limit):
    t0 = time.time()
    V, rim = hull(n)
    E, T = complex_(V)
    eid = {e: k for k, e in enumerate(E)}
    b = np.zeros(len(E), int)
    for i in range(n):
        p, q = rim[i], rim[(i + 1) % n]
        b[eid[min(p, q), max(p, q)]] += 1 if p < q else -1
    r, c, s = [], [], []
    for t, (i, j, k) in enumerate(T):
        for e, sg in (((i, j), 1), ((j, k), 1), ((i, k), -1)):
            r.append(eid[e]), c.append(t), s.append(sg)
    D = csr_matrix((s, (r, c)), shape=(len(E), len(T)))
    row = dict(n=n, hull=len(V), edges=len(E), triangles=len(T))
    A = csr_matrix(np.hstack([D.toarray(), -D.toarray()])) if len(T) < 4000 else None
    if A is None:
        from scipy.sparse import hstack
        A = hstack([D, -D]).tocsr()
    lp = linprog(np.ones(2 * len(T)), A_eq=A, b_eq=b, method="highs")
    row["T_Q"] = lp.fun
    inc = [[] for _ in E]
    for x, y, z in zip(r, c, s):
        inc[x].append((y, z))
    for mode in ("Z", "2"):
        m = cp_model.CpModel()
        if mode == "Z":
            pos = [m.new_int_var(0, 60, "") for _ in T]
            neg = [m.new_int_var(0, 60, "") for _ in T]
            for e in range(len(E)):
                m.add(sum(z * (pos[y] - neg[y]) for y, z in inc[e]) == int(b[e]))
            m.minimize(sum(pos) + sum(neg))
            m.add(sum(pos) + sum(neg) >= int(np.ceil(lp.fun - 1e-6)))
        else:
            pos = [m.new_bool_var("") for _ in T]
            for e in range(len(E)):
                k = m.new_int_var(0, len(inc[e]) // 2 + 1, "")
                m.add(sum(pos[y] for y, _ in inc[e]) == 2 * k + abs(int(b[e])))
            m.minimize(sum(pos))
        sol = cp_model.CpSolver()
        sol.parameters.max_time_in_seconds = limit
        sol.parameters.num_workers = 2
        st = sol.solve(m)
        row["T_" + mode] = [int(np.ceil(sol.best_objective_bound - 1e-6)),
                            int(sol.objective_value)] if st in (2, 4) else None
        if st in (2, 4):
            ch = [(T[t], sol.value(pos[t]) - (sol.value(neg[t]) if mode == "Z" else 0))
                  for t in range(len(T))]
            ch = [(t, v) for t, v in ch if v]
            row["chain_" + mode] = [[*t, v] for t, v in ch]
            row["surface_" + mode] = topology(ch, rim, V)
    row["seconds"] = round(time.time() - t0, 1)
    return row


def topology(ch, rim, V):
    """Euler characteristic of the support when it is a surface; re-check of the rim distances."""
    tri = [t for t, v in ch for _ in range(abs(v))]
    G = nx.Graph(e for t in tri for e in itertools.combinations(t, 2))
    n = len(rim)
    d = dict(nx.all_pairs_shortest_path_length(G))
    iso = all(d[rim[i]][rim[j]] == min(abs(i - j), n - abs(i - j))
              for i in range(n) for j in range(n))
    deg = {}
    for t in tri:
        for e in itertools.combinations(sorted(t), 2):
            deg[e] = deg.get(e, 0) + 1
    return dict(V=len(G), E=G.number_of_edges(), F=len(tri), isometric=iso,
                chi=len(G) - G.number_of_edges() + len(tri),
                surface_edges=max(deg.values()) <= 2)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, nargs="+", default=[3, 4, 5, 6, 7, 8])
    ap.add_argument("--limit", type=float, default=20)
    a = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    for n in a.n:
        r = solve(n, a.limit)
        (OUT / f"triangles_n{n}.json").write_text(json.dumps(r))
        print({k: v for k, v in r.items() if not k.startswith("chain")}, flush=True)


if __name__ == "__main__":
    main()
