"""Lower bound: position-dependent calibrations of E(X_6), one constant 2-form per cell.

The cube is cut into 6 N^3 tetrahedra.  A 2-form that is constant on every cell is closed exactly
when its restrictions to shared faces agree, i.e. when the face fluxes match.  Averaging over the
12 symmetries of X_6 loses nothing, so only one cell per orbit is kept.  Maximising the integral
over the hexagon subject to comass <= 1 is a convex programme; comass is imposed by cutting planes
and the final form is divided by its measured comass.
"""
from itertools import permutations

import highspy
import numpy as np
from scipy.sparse import coo_matrix, csr_matrix, vstack
from common import comass, phi, sphere

PERMS = list(permutations(range(3)))


def grid(N, kind="uniform"):
    t = np.linspace(-1, 1, N + 1)
    return t if kind == "uniform" else np.sin(np.pi / 2 * t)


def build(N, kind="uniform"):
    x = grid(N, kind)
    E = np.eye(3, dtype=int)
    reps, seen = [], set()
    for c in np.ndindex(N, N, N):
        for p in PERMS:
            t = [np.array(c)]
            for k in p:
                t.append(t[-1] + E[k])
            t = np.array(t)
            key = canon_cell(t, N)
            if key not in seen:
                seen.add(key)
                reps.append(t)
    faces, rows, cols, vals, obj = {}, [], [], [], {}
    INV = np.empty((len(reps), 3, 4))
    F = np.empty((len(reps), 4), int)
    sg = np.empty((len(reps), 4))
    zero = set()
    for r, t in enumerate(reps):
        X = x[t]
        cen = X.mean(0)
        A = []
        for k in range(4):
            q = np.delete(t, k, 0)
            y = x[q]
            a = 0.5 * np.cross(y[1] - y[0], y[2] - y[0])
            if a @ (y[0] - cen) < 0:
                a = -a
            A.append(a)
            key, s, amb = canon_face(q, a, N)
            j = faces.setdefault(key, len(faces))
            if amb:
                zero.add(j)
            F[r, k], sg[r, k] = j, s
        A = np.array(A)
        INV[r] = np.linalg.pinv(A)
    # integral over the hexagon = flux out of the three faces z_k = -1
    q = np.zeros(len(faces))
    for c in np.ndindex(N, N):
        for ax in range(3):
            u, v = [k for k in range(3) if k != ax]
            o = np.zeros(3, int)
            o[u], o[v] = c
            for w in (u, v):
                f = np.array([o, o + E[w], o + E[u] + E[v]])
                y = x[f]
                a = -E[ax] * 0.5 * abs(np.cross(y[1] - y[0], y[2] - y[0])[ax])
                key, s, _ = canon_face(f, a, N)
                q[faces[key]] += s
    return dict(N=N, reps=np.array(reps), F=F, sg=sg, INV=INV, q=q, zero=sorted(zero), x=x)


def canon_cell(t, N):
    out = []
    for p in PERMS:
        for g in (t[:, p], N - t[:, p]):
            out.append(tuple(sorted(map(tuple, g.tolist()))))
    return min(out)


def canon_face(q, a, N):
    """Orbit key of an oriented face, its sign, and whether symmetry forces zero flux."""
    best, signs = None, set()
    for p in PERMS:
        for g in (q[:, p], N - q[:, p]):   # inversion reverses the flow: area vector unchanged
            key = tuple(sorted(map(tuple, g.tolist())))
            b = a[list(p)]
            s = 1 if b[np.flatnonzero(np.abs(b) > 1e-12)[0]] > 0 else -1
            if best is None or key < best:
                best, signs = key, {s}
            elif key == best:
                signs.add(s)
    return best, max(signs), len(signs) > 1


def solve(N, kind="uniform", rounds=12, tol=2e-4, log=False):
    D = build(N, kind)
    R, nf = len(D["reps"]), len(D["q"])
    # B[r] = sum_k INV[r,:,k] sg[r,k] flux[F[r,k]]
    coef = D["INV"] * D["sg"][:, None, :]
    div = csr_matrix((D["sg"].ravel(), (np.repeat(np.arange(R), 4), D["F"].ravel())), (R, nf))
    Bmap = coo_matrix((coef.ravel(), (np.repeat(np.arange(3 * R), 4),
                                      np.repeat(D["F"], 3, 0).ravel())), (3 * R, nf)).tocsr()

    def rows(r, n):
        n = n / phi(n)[:, None]
        P = csr_matrix((n.ravel(), (np.repeat(np.arange(len(r)), 3),
                                    (3 * r[:, None] + np.arange(3)).ravel())), (len(r), 3 * R))
        return (P @ Bmap).tocsr()

    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm")
    h.setOptionValue("run_crossover", "off")
    lo, hi = np.full(nf, -1e3), np.full(nf, 1e3)
    lo[D["zero"]] = hi[D["zero"]] = 0
    n0 = sphere(60)
    G = rows(np.repeat(np.arange(R), len(n0)), np.tile(n0, (R, 1)))
    base, extra = G, G[:0]
    best = None
    for it in range(rounds):
        G = vstack([base, extra]).tocsr()
        A = vstack([div, G]).tocsr()
        lp = highspy.HighsLp()
        lp.num_col_, lp.num_row_ = nf, A.shape[0]
        lp.col_cost_, lp.col_lower_, lp.col_upper_ = -D["q"], lo, hi
        lp.row_lower_ = np.r_[np.zeros(R), np.full(G.shape[0], -1e30)]
        lp.row_upper_ = np.r_[np.zeros(R), np.ones(G.shape[0])]
        lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
        lp.a_matrix_.start_, lp.a_matrix_.index_, lp.a_matrix_.value_ = A.indptr, A.indices, A.data
        h.passModel(lp)
        h.run()
        x = np.array(h.getSolution().col_value)
        B = (Bmap @ x).reshape(-1, 3)
        c, n = comass(B, 1500, 25)
        val = D["q"] @ x
        good = val / c.max()
        if best is None or good > best[0]:
            best = good, x / c.max(), B / c.max()
        if log:
            print(f"   round {it}: relaxed {val:.6f} comass {c.max():.5f} certified {good:.6f}",
                  flush=True)
        if c.max() < 1 + tol:
            break
        k = np.flatnonzero(c > 1 + tol / 4)
        near = []
        for d in np.vstack([np.zeros(3), 0.05 * np.eye(3), -0.05 * np.eye(3)]):
            near.append(n[k] + d)
        # the starting cuts stay (they bound the forms); later ones go once far from tight
        act = np.array(h.getSolution().row_value)[R + base.shape[0]:] > 0.9
        extra = vstack([extra[act], rows(np.tile(k, len(near)), np.vstack(near))]).tocsr()
    g, x, B = best
    c, _ = comass(B, 8000, 40)
    return dict(value=g / c.max(), B=B / c.max(), flux=x / c.max(), relaxed=val, D=D,
                divergence=abs(div @ x).max(), cells=6 * N**3, orbits=R)


if __name__ == "__main__":
    import sys
    import time
    kind = sys.argv[1]
    for N in map(int, sys.argv[2:]):
        t = time.time()
        r = solve(N, kind)
        print(N, r["cells"], r["orbits"], r["value"], r["relaxed"], r["divergence"],
              f"{time.time()-t:.1f}s", flush=True)
