"""NOT VALIDATED: the LP does not converge. The comass violation stays near 25 and the value near
8.1, above the proven upper bound 5.12447, so the cut generation still has a fault. Its output
is not recorded.

Calibration LP in four dimensions with a batched comass oracle (comass4.bh_z).

Same LP as calib_dim.solve: omega = d(alpha) on a Kuhn triangulation of [-1, 1]^4, constraints
|omega_S(u, v)| <= bh(u, v) for every simplex S and every 2-plane, objective = integral over the
octagon. Planes come from a shared random sample (bh is independent of the simplex) and are
refined by batched hill-climbing; the worst ones enter the LP as cutting planes.
Usage: lower4b.py N [N ...]
"""
import itertools
import json
import os
import sys
import time

import numpy as np
from calib_dim import kuhn, simplex_forms
from comass4 import bh_z
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

OCT = [(-1, -1, -1, -1), (1, -1, -1, -1), (1, 1, -1, -1), (1, 1, 1, -1),
       (1, 1, 1, 1), (-1, 1, 1, 1), (-1, -1, 1, 1), (-1, -1, -1, 1)]
PAIRS = list(itertools.combinations(range(5), 2))


def cycle_objective(grid, index, edges, cycle, N, ne, d=4):
    c = np.zeros(ne)
    for A, B in zip(cycle, cycle[1:] + cycle[:1]):
        A, B = np.array(A), np.array(B)
        k = int(np.flatnonzero(A != B)[0])
        step = 1 if B[k] > A[k] else -1
        p = A.copy()
        while p[k] != B[k]:
            q = p.copy()
            q[k] += step
            lo, hi = (p, q) if step == 1 else (q, p)
            c[edges[(index[tuple(lo)], index[tuple(hi)])]] += step
            p = q
    return c


def orth(U, V):
    """Orthonormal basis of the plane spanned by U, V (batched). The comass ratio depends only on
    the plane, so this avoids the cancellation in omega(U, V) when U is nearly parallel to V."""
    Q, _ = np.linalg.qr(np.stack([U, V], 2))
    return Q[:, :, 0], Q[:, :, 1]


def ratios(Om, U, V, B):
    """Om: (nS, 4, 4); U, V: (K, 4); B: (K,). Returns (nS, K) |u Om v| / bh."""
    W = np.einsum("ski,nij->nkj", U[None].repeat(len(Om), 0), Om)
    return np.abs(np.einsum("nkj,kj->nk", W, V)) / B[None]


def solve(N, cycle, rounds=40, K=60000, polish=150, top=4, tol=1e-4, seed=0, log=True):
    rng = np.random.default_rng(seed)
    grid, index, simplices, edges = kuhn(4, N)
    ne = len(edges)
    c = cycle_objective(grid, index, edges, cycle, N, ne)
    forms = [simplex_forms(grid, S, 4, N) for S in simplices]
    sim_edges = [[edges[(S[i], S[j])] for i, j in PAIRS] for S in simplices]
    nS = len(simplices)
    # M[s][p] for the 10 edges of each simplex
    Mstack = np.array([[forms[s][p] for p in PAIRS] for s in range(nS)])   # (nS, 10, 4, 4)
    cut_rows, cut_rhs = [], []

    def add_cuts(s, U, V):
        U, V = orth(U, V)
        B = bh_z(U, V)
        for u, v, b in zip(U, V, B):
            r = np.einsum("i,pij,j->p", u, Mstack[s], v)
            cut_rows.append((s, r, b))

    U0, V0 = rng.normal(size=(2, 400, 4))
    for s in range(nS):
        add_cuts(s, U0, V0)
    best = None
    for rd in range(rounds):
        ri, ci, vals, rhs = [], [], [], []
        m = 0
        for s, r, b in cut_rows:
            for sgn in (1, -1):
                ri += [m] * 10
                ci += sim_edges[s]
                vals += list(sgn * r)
                rhs.append(b)
                m += 1
        Amat = csr_matrix((vals, (ri, ci)), shape=(m, ne))
        res = linprog(-c, A_ub=Amat, b_ub=np.array(rhs), bounds=(None, None), method="highs")
        a = res.x
        value = float(c @ a)
        # comass oracle: shared sample, then per-simplex hill-climb of the best few
        U, V = orth(*rng.normal(size=(2, K, 4)))
        B = bh_z(U, V)
        Om = np.einsum("nk,nkij->nij", a[np.array(sim_edges)], Mstack)   # (nS, 4, 4)
        R = np.zeros((nS, K))
        for s0 in range(0, nS, 64):
            sl = slice(s0, min(s0 + 64, nS))
            R[sl] = ratios(Om[sl], U, V, B)
        mx = R.max()
        cand = []
        for s in range(nS):
            for t in np.argsort(-R[s])[:top]:
                cand.append((s, U[t].copy(), V[t].copy(), R[s, t]))
        # batched hill-climb of all candidates
        CS = np.array([x[0] for x in cand])
        CU = np.array([x[1] for x in cand])
        CV = np.array([x[2] for x in cand])
        CR = np.array([x[3] for x in cand])
        for it in range(polish):
            scale = 0.1 * 0.97**it
            U2, V2 = orth(CU + scale * rng.normal(size=CU.shape),
                          CV + scale * rng.normal(size=CV.shape))
            B2 = bh_z(U2, V2)
            Om2 = Om[CS]
            r2 = np.abs(np.einsum("ki,kij,kj->k", U2, Om2, V2)) / B2
            up = r2 > CR
            CU[up], CV[up], CR[up] = U2[up], V2[up], r2[up]
        mx = max(mx, CR.max())
        if log:
            print(f"  round {rd}: LP value {value:.6f} max ratio {mx:.6f}", flush=True)
        if best is None or value / mx > best[0]:
            best = (value / mx, rd + 1, value, mx)
        if mx < 1 + tol:
            break
        order = np.argsort(-CR)
        added = 0
        for k in order:
            if CR[k] > 1 + tol / 2 and added < max(40, nS):
                add_cuts(int(CS[k]), CU[k:k + 1], CV[k:k + 1])
                added += 1
    return dict(lower=best[0], rounds=best[1], value=best[2], maxratio=best[3],
                simplices=nS, edges=ne, a=a, cut_rows=cut_rows, Mstack=Mstack, sim_edges=sim_edges)


if __name__ == "__main__":
    OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "results",
                       "tight_span", "lower4b.json")
    rec = []
    for N in map(int, sys.argv[1:]):
        cyc = [tuple(0 if x < 0 else N for x in p) for p in OCT]
        t = time.time()
        r = solve(N, cyc, rounds=120, K=100000, polish=200, top=10, log=True)
        r.update(N=N, seconds=round(time.time() - t))
        rec.append(r)
        print({k: (float(v) if isinstance(v, np.floating) else v) for k, v in r.items()},
              flush=True)
        json.dump(rec, open(OUT, "w"), indent=1, default=float)
