"""Lower bound for the least filling area of a boundary cycle in the cube-shaped tight span.

Calibrations are exact: omega = d(alpha) with alpha a Whitney 1-form on a Kuhn triangulation of
the cube [-1, 1]^d (N steps per side). Each edge (x -> y) carries one number a_e = integral of
alpha along the edge. On a simplex with vertices v_0 < ... < v_d (product order),
  omega(u, v) = 2 sum_{i<j} a_{ij} (dl_i(u) dl_j(v) - dl_i(v) dl_j(u)),
closed by construction, and for any surface S with boundary cycle C in the cube
  area(S) >= int_S omega = sum over C of a_e  (Stokes).
Comass <= 1 means |omega(u, v)| <= bh(u, v) for all 2-planes, bh the parallelogram area.
Maximising sum over C of a_e subject to comass <= 1 gives the lower bound.

bh(U, V) must accept arrays (K, d) of tangent vectors in the cube's coordinates.
"""
import itertools

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def kuhn(d, N):
    """Vertices (grid coordinates), simplices (vertex index chains), and edge index map."""
    grid = list(itertools.product(range(N + 1), repeat=d))
    index = {p: k for k, p in enumerate(grid)}
    simplices = set()
    for x0 in itertools.product(range(N), repeat=d):
        for perm in itertools.permutations(range(d)):
            chain = [x0]
            for k in perm:
                y = list(chain[-1])
                y[k] += 1
                chain.append(tuple(y))
            simplices.add(tuple(index[p] for p in chain))
    simplices = sorted(simplices)
    edges = {}
    for S in simplices:
        for i, j in itertools.combinations(range(d + 1), 2):
            e = (S[i], S[j])
            if e not in edges:
                edges[e] = len(edges)
    return grid, index, simplices, edges


def simplex_forms(grid, S, d, N):
    """For a simplex: the matrices M_ij with omega(u, v) = u^T (sum a_ij M_ij) v."""
    X = np.array([grid[k] for k in S], float) * 2.0 / N - 1.0  # cube coordinates
    E = (X[1:] - X[0]).T                       # columns v_i - v_0
    Einv = np.linalg.inv(E)
    G = np.zeros((d + 1, d))
    G[1:] = Einv                                # grad lambda_i for i >= 1 (rows of E^-1)
    G[0] = -G[1:].sum(0)
    mats = {}
    for i, j in itertools.combinations(range(d + 1), 2):
        M = 2 * (np.outer(G[i], G[j]) - np.outer(G[j], G[i]))
        mats[(i, j)] = M
    return mats


def bh_vec(bh, U, V):
    return bh(U, V)


def solve(d, N, bh, cycle, rounds=30, samples=300, polish=40, tol=1e-4, seed=0, log=True, top=3):
    """cycle: list of cube vertices (entries 0 or N in grid coordinates), consecutive ones
    differing in one coordinate. Returns the certified lower bound and its data."""
    grid, index, simplices, edges = kuhn(d, N)
    ne = len(edges)
    rng = np.random.default_rng(seed)
    # objective: integral of alpha along the cycle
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
    sim_forms = [simplex_forms(grid, S, d, N) for S in simplices]
    sim_edges = [[edges[(S[i], S[j])] for i, j in itertools.combinations(range(d + 1), 2)]
                 for S in simplices]
    pairs = list(itertools.combinations(range(d + 1), 2))
    rows, rhs = [], []

    def add_plane(si, u, v):
        """Constraint |omega(u,v)| <= bh(u,v) for simplex si as two rows."""
        b = bh(u[None], v[None])[0]
        r = np.array([u @ sim_forms[si][p] @ v for p in pairs])
        rows.append((si, r, b))

    def ratio(si, a_local, U, V):
        Om = sum(a_local[k] * sim_forms[si][p] for k, p in enumerate(pairs))
        return np.abs(np.einsum("ki,ij,kj->k", U, Om, V)) / bh(U, V)

    # initial planes: random pairs in every simplex
    for si in range(len(simplices)):
        for _ in range(samples // 3):
            u, v = rng.normal(size=(2, d))
            add_plane(si, u, v)

    best = None
    for rd in range(rounds):
        A_ub = []
        b_ub = []
        for si, r, b in rows:
            idx = sim_edges[si]
            A_ub.append((idx, r, +1))
            A_ub.append((idx, r, -1))
            b_ub += [b, b]
        ri, ci, vals, bvec = [], [], [], []
        for m, (idx, r, sgn) in enumerate(A_ub):
            ri += [m] * len(idx)
            ci += list(idx)
            vals += list(sgn * r)
        Amat = csr_matrix((vals, (ri, ci)), shape=(len(A_ub), ne))
        res = linprog(-c, A_ub=Amat, b_ub=np.array(b_ub), bounds=(None, None), method="highs")
        a = res.x
        value = c @ a
        worst = []
        mx = 0.0
        for si in range(len(simplices)):
            al = a[sim_edges[si]]
            U, V = rng.normal(size=(2, samples, d))
            R = ratio(si, al, U, V)
            best_t = np.argsort(-R)[:top]
            for t in best_t:
                u, v = U[t].copy(), V[t].copy()
                cur = R[t]
                for _ in range(polish):
                    u2 = u + 0.05 * rng.normal(size=d) * (0.97 ** _)
                    v2 = v + 0.05 * rng.normal(size=d) * (0.97 ** _)
                    r2 = ratio(si, al, u2[None], v2[None])[0]
                    if r2 > cur:
                        u, v, cur = u2, v2, r2
                worst.append((cur, si, u, v))
                mx = max(mx, cur)
        if log:
            print(f"  round {rd}: LP value {value:.6f} max ratio {mx:.6f}", flush=True)
        certified = value / mx
        if best is None or certified > best[0]:
            best = (certified, a / mx, mx)
        if mx < 1 + tol:
            break
        worst.sort(key=lambda w: -w[0])
        for cur, si, u, v in worst[: max(20, len(simplices) // 2)]:
            if cur > 1 + tol / 2:
                add_plane(si, u, v)
    return dict(lower=best[0], a=best[1], rounds=rd + 1, edges=ne, simplices=len(simplices))


def bh3(U, V):
    from common import phi
    return phi(np.cross(U, V))


if __name__ == "__main__":
    import sys
    d = 3
    for N in map(int, sys.argv[1:] or ("1", "2")):
        N = int(N)
        # the six corners of common.HEXAGON (all corners except the antipodal pair +-(1,1,1))
        hexa = [(0, N, 0), (N, N, 0), (N, 0, 0), (N, 0, N), (0, 0, N), (0, N, N)]
        # the hexagon of the 3-cube: vertices with exactly the cycle structure of common.HEXAGON
        r = solve(3, N, bh3, hexa, log=True)
        print("d=3 N", N, "lower", r["lower"], "rounds", r["rounds"], flush=True)
