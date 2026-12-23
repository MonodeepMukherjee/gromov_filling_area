"""Can an even square-celled surface fill C_{2n} with at most T squares?

Integer version of ``rational_filling.py``: whole numbers of oriented squares of the hull whose
boundary is C_{2n}. A filling with at most T squares only uses squares whose slack ``1 - flux`` is
at most ``T - value`` for every feasible dual, so many duals discard almost all squares. This
pruning is done with rational duals in exact integer arithmetic. What is left is decided by two
independent integer solvers (OR-Tools CP-SAT and the HiGHS branch-and-bound code).

The explicit filling by n (n - 1) / 2 squares (the round hemisphere) is passed through the same
pruning and the same linear system as a control.

    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/finsler/integer_filling.py 8 27
"""

from __future__ import annotations

import json
import sys
import time
from fractions import Fraction
from pathlib import Path

import highspy
import numba as nb
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hull import edge_code  # noqa: E402
from rational_filling import FillingLP, separate  # noqa: E402

OUT = Path(__file__).resolve().parents[2] / "results" / "finsler"
DEN = 5 * 10**6  # common denominator of the rounded duals


@nb.njit(cache=True)
def oriented_squares(N, ptr, adj, val, least, cap):
    """All oriented squares (u, m, v, w), listed once with u the least corner, flux >= least."""
    out = np.empty((cap, 4), np.int32)
    k = 0
    into = [[(np.int64(0), np.int64(0)) for _ in range(0)] for _ in range(N)]
    for u in range(N):
        touched = [np.int64(0) for _ in range(0)]
        for t in range(ptr[u], ptr[u + 1]):
            m = np.int64(adj[t])
            if m < u:
                continue
            for w in range(ptr[m], ptr[m + 1]):
                v = np.int64(adj[w])
                if v > u:
                    if len(into[v]) == 0:
                        touched.append(v)
                    into[v].append((m, np.int64(val[t] + val[w])))
        for v in touched:
            row = into[v]
            for a, x in row:
                for b, y in row:
                    if a != b and x - y >= least:
                        if k < cap:
                            out[k, 0], out[k, 1], out[k, 2], out[k, 3] = u, a, v, b
                        k += 1
            into[v].clear()
    return out[:min(k, cap)], k


@nb.njit(cache=True)
def fluxes(C, idx, sgn, tern, x):
    out = np.zeros(len(C), np.int64)
    for q in range(len(C)):
        for i in range(4):
            c, s = edge_code(tern, np.int64(C[q, i]), np.int64(C[q, (i + 1) % 4]))
            if idx[c] >= 0:
                out[q] += s * sgn[c] * x[idx[c]]
    return out


def exact_dual(lp, x):
    """Integer edge values X with flux <= DEN on every square, and the dual value as a fraction."""
    X = np.round(np.asarray(x) * DEN).astype(np.int64)
    top = int(separate(lp.R, lp.ptr, lp.adj, lp.directed(X), 2**60, 1 << lp.n)[0])
    return X, top, Fraction(int(lp.ob @ X), top)


def optimal_duals(lp, seconds, most=300, seed=0):
    """Vertices of the optimal dual face in random directions."""
    n, k = lp.n, lp.H.k
    x, _, rows = lp.solve()
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.addVars(k, np.full(k, -2.0 * n), np.full(k, 2.0 * n))
    known = set()

    def add(key):
        known.add(key)
        h.addRow(-highspy.kHighsInf, 1.0, len(key), np.array([i for i, _ in key], np.int32),
                 np.array([float(w) for _, w in key]))

    for key, _ in rows:
        add(key)
    h.addRow(float(lp.ob @ x) - 1e-9, highspy.kHighsInf, k, np.arange(k, dtype=np.int32),
             lp.ob.astype(float))
    rng, out, t0 = np.random.default_rng(seed), [x], time.time()
    while time.time() - t0 < seconds and len(out) < most:
        h.changeColsCost(k, np.arange(k, dtype=np.int32), rng.standard_normal(k))
        for _ in range(60):
            h.run()
            y = np.array(h.getSolution().col_value)
            best, bad = separate(lp.R, lp.ptr, lp.adj, lp.directed(y), 1 + 1e-9, 1 << n)
            if best <= 1 + 1e-7:
                out.append(y)
                break
            bad.sort(key=lambda r: -r[0])
            for _, u, m, v, w in bad[:4000]:
                key = lp.row([int(u), int(m), int(v), int(w)])
                if key and key not in known:
                    add(key)
    return out


def hemisphere(n):
    """The rhombus tiling of the 2n-gon: one square for each pair of walls i < j."""
    full = (1 << n) - 1
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            s = full & ~sum(1 << k for k in range(i + 1, j))
            out.append([s, s & ~(1 << i), s & ~(1 << i) & ~(1 << j), s & ~(1 << j)])
    return np.array(out, np.int32)


def system(n, C, cycle):
    eid, I, J, V = {}, [], [], []

    def edge(a, b):
        return eid.setdefault((min(a, b), max(a, b)), len(eid)), (1 if a < b else -1)

    for j, c in enumerate(C.tolist()):
        for a, b in zip(c, c[1:] + c[:1]):
            i, s = edge(a, b)
            I.append(i), J.append(j), V.append(s)
    rhs = {}
    for a, b in zip(cycle, cycle[1:] + cycle[:1]):
        i, s = edge(a, b)
        rhs[i] = rhs.get(i, 0) + s
    b = np.zeros(len(eid), np.int64)
    for i, s in rhs.items():
        b[i] = s
    return coo_matrix((V, (I, J)), shape=(len(eid), len(C)), dtype=np.int64).tocsr(), b


def cp_sat(A, b, T, seconds, workers):
    from ortools.sat.python import cp_model
    m = cp_model.CpModel()
    x = [m.NewIntVar(0, T, "") for _ in range(A.shape[1])]
    for i in range(A.shape[0]):
        s, t = A.indptr[i], A.indptr[i + 1]
        m.Add(sum(int(w) * x[j] for j, w in zip(A.indices[s:t], A.data[s:t])) == int(b[i]))
    m.Add(sum(x) <= T)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = seconds
    s.parameters.num_workers = workers
    st = s.StatusName(s.Solve(m))
    return st, [s.Value(v) for v in x] if st in ("OPTIMAL", "FEASIBLE") else None


def branch_and_bound(A, b, T, seconds):
    k = A.shape[1]
    r = milp(np.ones(k), integrality=np.ones(k), bounds=Bounds(0, T),
             constraints=[LinearConstraint(A.astype(float), b, b),
                          LinearConstraint(np.ones((1, k)), -np.inf, T)],
             options={"time_limit": seconds})
    return {0: "FEASIBLE", 2: "INFEASIBLE"}.get(r.status, "UNKNOWN")


def exact_tree(A, b, T, seconds):
    """Branch and bound in which floating point only proposes duals.

    A node fixes lower bounds l on some squares and forbids others. For any integer edge vector y,
    write r_c = DEN - (A^T y)_c. Every solution with at most T squares satisfies

        DEN * sum x = b.y + sum r_c x_c >= b.y + sum r_c l_c - T * max(0, max_c -r_c),

    so the node is closed as soon as the right side exceeds DEN * T (integers only). Returns the
    number of closed leaves, or None if a feasible point is met or time runs out."""
    m, k = A.shape
    At, Af = A.T.tocsr(), A.tocsc().astype(float)
    stack, leaves, t0 = [(np.zeros(k, np.int64), np.ones(k, bool))], 0, time.time()
    while stack:
        if time.time() - t0 > seconds:
            return None
        low, ok = stack.pop()
        lp = _node_lp(Af, b, low, ok, T, 40.0)
        lp.run()
        sol = lp.getSolution()
        x, y = np.array(sol.col_value)[:k], np.array(sol.row_dual)
        Y = np.round(y * DEN).astype(np.int64)
        r = DEN - At @ Y
        bound = int(b @ Y) + int(r @ low) - T * max(0, int(-r[ok].min(initial=0)))
        if bound > DEN * T:
            leaves += 1
            continue
        frac = np.abs(x - np.round(x))
        j = int(np.argmax(frac))
        if frac[j] < 1e-6:
            return None
        up, down = low.copy(), ok.copy()
        up[j] = int(np.ceil(x[j]))
        if up[j] > 1 or low[j] > 0:  # keep the two branches complementary: x_j <= low_j, or more
            return None
        down[j] = False
        stack += [(low, down), (up, ok)]
    return leaves


def _node_lp(A, b, low, ok, T, big):
    """min sum x + big * |defect|, A x + defect = b."""
    m, k = A.shape
    M = highspy.HighsLp()
    M.num_col_, M.num_row_ = k + 2 * m, m
    M.col_cost_ = np.concatenate([np.ones(k), np.full(2 * m, big)])
    M.col_lower_ = np.concatenate([low.astype(float), np.zeros(2 * m)])
    M.col_upper_ = np.concatenate([np.where(ok, float(T), 0.0), np.full(2 * m, highspy.kHighsInf)])
    M.row_lower_ = M.row_upper_ = b.astype(float)
    M.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    M.a_matrix_.start_ = np.concatenate([A.indptr, A.indptr[-1] + 1 + np.arange(2 * m)])
    M.a_matrix_.index_ = np.concatenate([A.indices, np.arange(m), np.arange(m)])
    M.a_matrix_.value_ = np.concatenate([A.data, np.ones(m), -np.ones(m)])
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.passModel(M)
    return h


def save(n, T, total, first, C, duals, a, c, leaves):
    OUT.mkdir(parents=True, exist_ok=True)
    rec = {"n": n, "max_squares": T, "conjectured": n * (n - 1) // 2, "oriented_squares": int(total),
           "after_one_dual": int(first), "after_all_duals": len(C), "duals": len(duals),
           "cp_sat": a, "highs": c, "exact_tree_leaves": leaves}
    (OUT / f"integer_filling_n{n}_T{T}.json").write_text(json.dumps(rec, indent=1) + "\n")


def main():
    n, T = int(sys.argv[1]), int(sys.argv[2])
    sampling = float(sys.argv[3]) if len(sys.argv) > 3 else 30.0
    seconds = float(sys.argv[4]) if len(sys.argv) > 4 else 60.0
    t0 = time.time()
    lp = FillingLP(n)
    duals = [exact_dual(lp, x) for x in optimal_duals(lp, sampling)]
    H, hemi = lp.H, hemisphere(n)
    cut = lambda top, value: top - int((T - value) * top)  # noqa: E731  least admissible flux
    X, top, value = max(duals, key=lambda d: d[2])
    total = oriented_squares(1 << n, lp.ptr, lp.adj, lp.directed(X), -(2**60), 1)[1]
    C, found = oriented_squares(1 << n, lp.ptr, lp.adj, lp.directed(X), cut(top, value), 6_000_000)
    assert found == len(C)
    first = found
    for X, top, value in duals:
        C = C[fluxes(C, H.idx, H.sgn, H.tern, X) >= cut(top, value)]
    print(f"n={n} T={T}: {total} oriented squares, {first} after one dual, {len(C)} after "
          f"{len(duals)} duals  ({time.time()-t0:.0f}s)", flush=True)
    A, b = system(n, C, H.cycle())
    # control: the hemisphere solves the system, and survives the pruning when T allows it
    Ah, bh = system(n, hemi, H.cycle())
    sign = 1 if (Ah @ np.ones(len(hemi), np.int64) == bh).all() else -1
    assert (Ah @ np.full(len(hemi), sign) == bh).all()
    if sign < 0:
        hemi = hemi[:, ::-1]
    kept = all((fluxes(hemi, H.idx, H.sgn, H.tern, X) >= cut(top, value)).all()
               for X, top, value in duals)
    if T >= len(hemi):
        assert kept
    print(f"control: the hemisphere filling has {len(hemi)} squares, boundary C_{2*n}: OK; "
          f"survives the pruning: {kept}", flush=True)
    t1 = time.time()
    if len(C) == 0:  # nothing left, and the boundary is not zero
        a = c = "INFEASIBLE"
        sol = None
        print("no square survives: INFEASIBLE", flush=True)
        return save(n, T, total, first, C, duals, a, c, 1)
    a, sol = cp_sat(A, b, T, seconds, 4)
    t2 = time.time()
    print(f"CP-SAT: {a} ({t2-t1:.1f}s)", flush=True)
    c = branch_and_bound(A, b, T, seconds)
    t3 = time.time()
    print(f"HiGHS branch and bound: {c} ({t3-t2:.1f}s)", flush=True)
    leaves = exact_tree(A, b, T, seconds) if a == c == "INFEASIBLE" else None
    if leaves:
        print(f"exact branch and bound: INFEASIBLE, {leaves} leaves closed in integer arithmetic "
              f"({time.time()-t3:.1f}s)", flush=True)
    if sol is not None:
        assert (A @ np.array(sol) == b).all() and sum(sol) <= T
    save(n, T, total, first, C, duals, a, c, leaves)


if __name__ == "__main__":
    main()
