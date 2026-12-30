"""Filling radius of the circle of length 2pi in Banach spaces: data for visualizations/filling_radius.

FillRad(C in V) is the least circumradius, in V, of three points of C whose arcs are all at most pi
(README, section 2).  Computed here by linear programmes for three spaces that contain C isometrically:
  sup   L^inf(C), points d(., u)
  L1    L^1(C) with half the norm, points = indicators of half circles
  free  the Lipschitz-free space of C (transport distance between measures), points = Dirac masses.
Also: the least length of a loop that stays within t of C in L^inf and is homologous to C there.
"""
import json
import os

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

OUT = os.path.join(os.path.dirname(__file__), "..", "..", "results", "filling_radius")
PI = np.pi


def dist(x, y):
    return np.abs((x - y + PI) % (2 * PI) - PI)


def solve(c, A, b, E=None, e=None, bounds=None):
    r = linprog(c, A_ub=A, b_ub=b, A_eq=E, b_eq=e, bounds=bounds, method="highs")
    assert r.status == 0, r.message
    return r


def radius_sup(N, idx):
    """L^inf is injective: the circumradius is half the largest distance."""
    u = 2 * PI * np.array(idx) / N
    return max(dist(u[i], u[j]) for i in range(3) for j in range(3)) / 2


def radius_l1(N, idx):
    """min R with (1/2) h sum_k |m_k - chi_i(k)| <= R; chi_i is the half circle that starts at u_i."""
    h, n = 2 * PI / N, 4 * N + 1             # m (N), s_i (3N), R
    chi = np.array([((np.arange(N) - i) % N < N // 2).astype(float) for i in idx])
    r, c, v, b = [], [], [], []
    for i in range(3):
        for k in range(N):
            for sg in (1, -1):
                q = len(b)
                r += [q, q]
                c += [k, N + i * N + k]
                v += [sg, -1]
                b.append(sg * chi[i, k])
        q = len(b)
        r += [q] * (N + 1)
        c += list(range(N + i * N, 2 * N + i * N)) + [n - 1]
        v += [h / 2] * N + [-1]
        b.append(0)
    cost = np.zeros(n)
    cost[-1] = 1
    return solve(cost, coo_matrix((v, (r, c)), (len(b), n)).tocsr(), b, bounds=[(None, None)] * n).fun


def radius_free(N, idx):
    """min R with W1(m, delta_i) <= R for a signed measure m of mass 1, on the grid of N points."""
    h, n = 2 * PI / N, 7 * N + 1             # m (N), flow_i (3N), |flow_i| (3N), R
    r, c, v, b = [], [], [], []
    er, ec, ev, e = [], [], [], []
    for i in range(3):
        F, G = N + i * N, 4 * N + i * N
        for k in range(N):                   # divergence of the flow on edges k -> k+1
            q = len(e)
            er += [q, q, q]
            ec += [F + k, F + (k - 1) % N, k]
            ev += [1, -1, 1]
            e.append(1.0 if k == idx[i] else 0.0)
            for sg in (1, -1):
                q = len(b)
                r += [q, q]
                c += [F + k, G + k]
                v += [sg, -1]
                b.append(0)
        q = len(b)
        r += [q] * (N + 1)
        c += list(range(G, G + N)) + [n - 1]
        v += [h] * N + [-1]
        b.append(0)
    cost = np.zeros(n)
    cost[-1] = 1
    s = solve(cost, coo_matrix((v, (r, c)), (len(b), n)).tocsr(), b,
              coo_matrix((ev, (er, ec)), (len(e), n)).tocsr(), e, [(None, None)] * n)
    return s.fun


def triples(N):
    H = N // 2
    for a in range(1, H + 1):
        for b in range(1, H + 1):
            if 1 <= N - a - b <= H:
                yield a, b, N - a - b


def loop_length(gaps, t):
    """Least length of a loop q_1..q_m in L^inf with q_i within t of the rim points i and i+1.

    L^inf is injective, so only the distances matter: the part of the loop from q_i to q_j is at least
    (largest distance between their rim points) - 2t, and these conditions suffice.
    """
    m, th = len(gaps), np.cumsum(gaps)
    A, b = [], []
    for i in range(m):
        for k in range(1, m):
            j = i + k
            row = np.zeros(m)
            row[[(i + n) % m for n in range(k)]] = -1
            A.append(row)
            b.append(2 * t - max(dist(th[p % m], th[q % m]) for p in (i, i + 1) for q in (j, j + 1)))
    return solve(np.ones(m), np.array(A), b).fun


def short_loops(ts, seconds=1.6, seed=0):
    """Short loops for each t, by random search over the rim points. Upper bounds for the least length."""
    import time
    out, carry = [], []
    for n, t in enumerate(ts):
        rng, best, arg = np.random.default_rng([seed, n]), 2 * PI, None
        k = int(np.ceil(PI / t - 1e-9)) | 1
        starts = [g for g in carry]
        for big in range(k, min(k + 4, 13), 2):          # odd number of long gaps, short gaps between
            w = 2 * PI / big
            starts += [np.full(big, w)] + [np.tile([(1 - s) * w, s * w], big) for s in (.03, .1, .2)]
        pool = []
        for g in starts:
            if g.max() <= 2 * t + 1e-12:
                pool.append((loop_length(g, t), g))
        end = time.time() + seconds
        pool.sort(key=lambda p: p[0])
        pool = pool[:3]
        while pool and time.time() < end:
            v, g = pool[rng.integers(len(pool))]
            h = g * np.exp(rng.normal(0, rng.choice([.02, .1, .4]), len(g)))
            h *= 2 * PI / h.sum()
            if h.max() > 2 * t:
                continue
            w = loop_length(h, t)
            if w < pool[-1][0]:
                pool = sorted(pool + [(w, h)], key=lambda p: p[0])[:3]
        if pool and pool[0][0] < best:
            best, arg = pool[0]
        carry = [p[1] for p in pool]
        if out:
            best = min(best, out[-1])                    # staying within t is weaker for larger t
        out.append(float(best))
    return np.array(out)


def main():
    os.makedirs(OUT, exist_ok=True)
    N = 36
    rows = [dict(a=a, b=b, c=c, sup=radius_sup(N, (0, a, a + b)), l1=radius_l1(N, (0, a, a + b)),
                 free=radius_free(N, (0, a, a + b))) for a, b, c in triples(N) if a <= b <= c]
    least = {k: min(rows, key=lambda r: r[k]) for k in ("sup", "l1", "free")}
    for k, r in least.items():
        print(k, r[k] / PI, "pi at", (r["a"], r["b"], r["c"]))
    refine = {n: radius_free(n, (0, n // 3, 2 * n // 3)) / PI for n in (36, 72, 144)}
    print("free, equilateral", refine)
    ts = np.linspace(.02, 1, 25) * PI / 3
    up = short_loops(ts)
    x = np.r_[0, ts]
    # The least length is non-increasing in t, so left end values bound the integral from above.
    ceiling = float(np.sum(np.diff(x) * np.r_[2 * PI, up[:-1]]))
    print("area forced by filling radius:", PI**2 / 3, " ceiling of the method:", ceiling)
    json.dump(dict(N=N, rows=rows, least=least, free_equilateral={str(k): v for k, v in refine.items()},
                   t=ts.tolist(), short_loops=up.tolist(), area_from_radius=PI**2 / 3,
                   area_ceiling=ceiling), open(os.path.join(OUT, "radius.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
