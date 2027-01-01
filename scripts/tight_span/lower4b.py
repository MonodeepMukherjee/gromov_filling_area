"""Calibration LP in four dimensions with a batched comass oracle (comass4.bh_z).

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
CUT_CAP = int(os.environ.get("CUT_CAP", "60"))  # cuts added per round
PROFILE = os.environ.get("PROFILE") == "1"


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
    W = np.einsum("nki,nij->nkj", np.broadcast_to(U[None], (len(Om),) + U.shape), Om)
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
    cut_rows, cut_rows_in = [], []

    def add_cuts(s, U, V):
        U, V = orth(U, V)
        B = bh_z(U, V)
        for u, v, b in zip(U, V, B):
            r = np.einsum("i,pij,j->p", u, Mstack[s], v)
            cut_rows.append((s, r, b))

    U0, V0 = orth(*rng.normal(size=(2, int(os.environ.get("INIT", "40")), 4)))
    for s in range(nS):
        add_cuts(s, U0, V0)
    import highspy
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    if os.environ.get("SOLVER"):
        h.setOptionValue("solver", os.environ["SOLVER"])
        h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf
    lp = highspy.HighsLp()
    lp.num_col_, lp.num_row_ = ne, 0
    lp.col_cost_ = -c
    BOUND = float(os.environ.get("BOUND", "0"))
    lp.col_lower_ = np.full(ne, -BOUND if BOUND > 0 else -inf)
    lp.col_upper_ = np.full(ne, BOUND if BOUND > 0 else inf)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    lp.a_matrix_.start_ = np.zeros(1, dtype=np.int32)
    lp.a_matrix_.index_ = np.zeros(0, dtype=np.int32)
    lp.a_matrix_.value_ = np.zeros(0)
    h.passModel(lp)
    best = None
    for rd in range(rounds):
        # add the cut rows created since the last round, both signs, with warm start
        pending = cut_rows[len(cut_rows_in):]
        if pending:
            starts, idx, vals, lo, up = [], [], [], [], []
            for s_, r_, b_ in pending:
                for sgn in (1, -1):
                    starts.append(len(idx))
                    idx += sim_edges[s_]
                    vals += list(sgn * r_)
                    lo.append(-inf)
                    up.append(b_)
            h.addRows(len(lo), np.array(lo), np.array(up), len(idx),
                      np.array(starts, dtype=np.int32), np.array(idx, dtype=np.int32),
                      np.array(vals))
            cut_rows_in.extend(pending)
        if os.environ.get("RESET") == "1" and rd > 0:
            # rebuild the whole LP from scratch (warm start stalls for three dimensions)
            h = highspy.Highs()
            h.setOptionValue("output_flag", False)
            if os.environ.get("SOLVER"):
                h.setOptionValue("solver", os.environ["SOLVER"])
                h.setOptionValue("run_crossover", "off")
            lp2 = highspy.HighsLp()
            allc = [(s_, r_, b_, sg) for s_, r_, b_ in cut_rows for sg in (1, -1)]
            starts, idx, vals, lo, up = [], [], [], [], []
            for s_, r_, b_, sg in allc:
                starts.append(len(idx))
                idx += sim_edges[s_]
                vals += list(sg * r_)
                lo.append(-inf)
                up.append(b_)
            lp2.num_col_, lp2.num_row_ = ne, len(lo)
            lp2.col_cost_ = -c
            BND = float(os.environ.get("BOUND", "0"))
            lp2.col_lower_ = np.full(ne, -BND if BND > 0 else -inf)
            lp2.col_upper_ = np.full(ne, BND if BND > 0 else inf)
            lp2.row_lower_ = np.array(lo)
            lp2.row_upper_ = np.array(up)
            lp2.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
            lp2.a_matrix_.start_ = np.r_[np.array(starts, dtype=np.int32), len(idx)].astype(np.int32)
            lp2.a_matrix_.index_ = np.array(idx, dtype=np.int32)
            lp2.a_matrix_.value_ = np.array(vals)
            h.passModel(lp2)
        t_lp = time.time()
        h.run()
        t_lp = time.time() - t_lp
        a = np.array(h.getSolution().col_value)
        value = float(c @ a)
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
            print(f"  round {rd}: LP value {value:.6f} max ratio {mx:.6f}"
                  + (f" [lp {t_lp:.1f}s, rows {len(cut_rows_in) * 2}]" if PROFILE else ""),
                  flush=True)
        if best is None or value / mx > best[0]:
            best = (value / mx, rd + 1, value, mx)
        if mx < 1 + tol:
            break
        order = np.argsort(-CR)
        added = 0
        for k in order:
            if CR[k] > 1 + tol / 2 and added < CUT_CAP:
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
        top, polish = (10, 200) if N == 1 else (2, 100)
        top = int(os.environ.get("TOP", top))
        polish = int(os.environ.get("POLISH", polish))
        K = int(os.environ.get("K", "100000"))
        r = solve(N, cyc, rounds=int(os.environ.get("ROUNDS", "120")), K=K, polish=polish, top=top,
                  log=True)
        r = {k: v for k, v in r.items() if isinstance(v, (int, float, np.floating, np.integer))}
        r.update(N=N, seconds=round(time.time() - t))
        rec.append(r)
        print(r, flush=True)
        json.dump(rec, open(OUT, "w"), indent=1, default=float)
