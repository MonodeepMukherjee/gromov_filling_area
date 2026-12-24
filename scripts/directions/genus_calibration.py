#!/usr/bin/env python3
"""Direction 2: what does the genus of M say about the gradient directions at one point?

Order the N boundary points by the directions of their shortest paths at x: a cyclic
permutation sigma.  Star + rim is a ribbon graph in M, so its genus is <= genus(M).
 (a) genus(sigma) = (N - #inner faces)/2 is the block-interchange distance of sigma to the
     identity (Christie 1996), so sigma is an interval exchange with at most 4g blocks.
 (b) Constant weights e_d with the genus-g constant.  LP duality: a probability measure on
     admissible direction maps whose mean moments are m times those of the round boundary shows
     that NO constant weights on these N anchors can prove more than 1/m in genus g.

    python3 scripts/directions/genus_calibration.py --seconds 50
"""
import argparse
import itertools
import json
import math
import time
from pathlib import Path

import numba as nb
import numpy as np
from scipy.optimize import linprog

OUT = Path(__file__).resolve().parents[2] / "results" / "directions"
TAU = 2 * math.pi


def genus(sigma):
    """(N - inner faces)/2 of star(sigma) + rim; faces follow i -> next direction -> rim step."""
    N = len(sigma)
    nxt = {sigma[i]: sigma[(i + 1) % N] for i in range(N)}
    # a corner between directions a, b=nxt[a]: walk out along b, along the rim to b-1, back in
    seen, faces = set(), 0
    for a in range(N):
        if a in seen:
            continue
        faces += 1
        while a not in seen:
            seen.add(a)
            a = (nxt[a] - 1) % N
    # each face is a cycle of a -> nxt[a]-1; identity gives N fixed points
    assert (N - faces) % 2 == 0
    return (N - faces) // 2


def blocks(sigma):
    N = len(sigma)
    return max(1, sum((sigma[i] + 1) % N != sigma[(i + 1) % N] for i in range(N)))


def interchange_distance(N):
    """BFS over cyclic orders under swaps of two disjoint blocks (one block may be fixed)."""
    start = tuple(range(N))
    dist, layer = {start: 0}, [start]
    while layer:
        new = []
        for s in layer:
            for r in range(N):
                t = s[r:] + s[:r]
                for a, b, c in itertools.combinations(range(1, N + 1), 3):
                    # A|B|C|D -> C|B|A|D
                    q = t[b:c] + t[a:b] + t[:a] + t[c:]
                    i = q.index(0)
                    q = q[i:] + q[:i]
                    if q not in dist:
                        dist[q] = dist[s] + 1
                        new.append(q)
        layer = new
    return dist


def census(nmax=8):
    rows = []
    for N in range(3, nmax + 1):
        cnt, maxb = {}, {}
        for p in itertools.permutations(range(1, N)):
            s = (0,) + p
            g = genus(s)
            cnt[g] = cnt.get(g, 0) + 1
            maxb[g] = max(maxb.get(g, 0), blocks(s))
        ok = None
        if N <= 7:
            dist = interchange_distance(N)
            ok = len(dist) == math.factorial(N - 1) and all(genus(s) == d for s, d in dist.items())
        rows.append(dict(N=N, count={str(k): v for k, v in sorted(cnt.items())},
                         max_blocks={str(k): v for k, v in sorted(maxb.items())},
                         equals_interchange_distance=ok))
        print(rows[-1], flush=True)
    return rows


def area_pair(s):
    """oint f_0 df_s on the round rim, 0 <= s <= pi."""
    return 2 * s * (math.pi - s)


@nb.njit(cache=True)
def ascend(sigma, e, th, sweeps):
    """Maximise V = sum_{i,d} e_d sin(th[i+d]-th[i]) with th monotone (one turn) along sigma.

    Moves single points and maximal clusters of equal angles; each move is optimal."""
    N, D = len(sigma), len(e)
    K = np.zeros(N)
    for d in range(1, D + 1):
        K[d] += e[d - 1]
        K[N - d] -= e[d - 1]
    z = np.exp(1j * th)
    a = np.empty(N)          # angles along sigma, nondecreasing, a[-1] <= a[0]+tau
    for i in range(N):
        a[i] = th[sigma[i]]
    old = -1e300
    for it in range(sweeps):
        for mode in range(2):
            i = 0
            while i < N:
                j = i
                if mode == 1:
                    while j + 1 < N and a[j + 1] - a[i] < 1e-12:
                        j += 1
                lo = a[i - 1] if i > 0 else a[N - 1] - TAU
                hi = a[j + 1] if j + 1 < N else a[0] + TAU
                if i == 0 and j == N - 1:
                    break
                h = 0j
                for t in range(i, j + 1):
                    p = sigma[t]
                    for q in range(N):
                        k = (q - p) % N
                        if K[k] != 0.0:
                            h += K[k] * z[q]
                    # contributions inside the cluster vanish by antisymmetry
                # V part = Im(conj(z_p) h) summed = |h| sin(arg h - x)
                x = math.atan2(h.imag, h.real) - math.pi / 2
                x += TAU * math.ceil((lo - x) / TAU)
                if x > hi:
                    x = lo if math.cos(x - lo) >= math.cos(x - hi) else hi
                for t in range(i, j + 1):
                    a[t] = x
                    z[sigma[t]] = complex(math.cos(x), math.sin(x))
                i = j + 1
        v = 0.0
        for p in range(N):
            for d in range(1, D + 1):
                v += e[d - 1] * (z[p].conjugate() * z[(p + d) % N]).imag
        if v - old < 1e-12:
            break
        old = v
    for i in range(N):
        th[sigma[i]] = a[i]
    return v


def random_sigma(N, g, rng):
    """A cyclic order of genus <= g: apply g random block interchanges."""
    s = np.arange(N)
    for _ in range(g):
        a, b, c = np.sort(rng.choice(np.arange(1, N + 1), 3, replace=False))
        s = np.roll(s, -int(rng.integers(N)))
        s = np.concatenate([s[b:c], s[a:b], s[:a], s[c:]])
    return s


def method_value(N, g, seconds, seed=0, warm=()):
    """Column generation.  Returns (upper bound for the method with its measure, value found)."""
    rng = np.random.default_rng([seed, N, 99 if g is None else g])
    D = N // 2 - 1
    d = np.arange(1, D + 1)
    b = N * area_pair(TAU * d / N)
    idx = (np.arange(N)[None] + d[:, None]) % N
    feat = lambda th: np.sin(th[idx] - th[None]).sum(1)  # noqa: E731
    base = TAU * np.arange(N) / N
    cols = [(np.arange(N), base.copy())]
    for k in range(3, N, 2):  # wrapped maps p -> k p, whenever their order has genus <= g
        o = np.lexsort((np.arange(N), (k * np.arange(N)) % N))
        if g is None or genus(o.tolist()) <= g:
            cols.append((o, (k * base) % TAU))
    cols += list(warm)  # columns of lower genus stay admissible
    F = [feat(t) for _, t in cols]
    t0, stall, found = time.time(), 0, 0.0
    while time.time() - t0 < seconds:
        r = linprog(-b, A_ub=np.array(F), b_ub=np.ones(len(F)), bounds=[(-40, 40)] * D,
                    method="highs")
        e, up = r.x, -r.fun
        support = np.argsort(r.ineqlin.marginals)[:30]
        vmax, new = 1.0, 0
        for t in range(260):
            if t < 2 * len(support):
                s, th = cols[support[t // 2]]
                th = th + 0.0
                if t % 2 and g:  # mutate the order by one more random draw at the same genus
                    s = random_sigma(N, g, rng)
                    th = np.empty(N)
                    th[s] = base
            else:
                s = rng.permutation(N) if g is None else random_sigma(N, g, rng)
                th = np.empty(N)
                th[s] = np.concatenate([[0], np.cumsum(rng.dirichlet(np.full(N, 1.)))[:-1]]) * TAU
            v = ascend(s, e, th, 400)
            vmax = max(vmax, v)
            if v > 1 + 1e-6:
                F.append(feat(th))
                cols.append((s, th))
                new += 1
        found = max(found, up / vmax)
        stall = stall + 1 if vmax < 1 + 2e-5 else 0
        if stall >= 3:
            break
    # dual measure: minimal mass with moments exactly b
    A = np.array(F).T
    q = linprog(np.ones(A.shape[1]), A_eq=A, b_eq=b, method="highs")
    mass = q.fun if q.status == 0 else None
    sup = np.flatnonzero(q.x > 1e-9) if q.status == 0 else []
    if g is not None:
        assert all(genus(list(map(int, cols[i][0]))) <= g for i in sup)
    return dict(N=N, genus=g, method_upper=mass, found=found, support=[
        dict(mass=float(q.x[i]), sigma=cols[i][0].tolist(), theta=cols[i][1].tolist())
        for i in sup], columns=len(F), residual=float(np.abs(A @ q.x - b).max()),
        converged=stall >= 3), [cols[i] for i in sup]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seconds", type=float, default=4)
    ap.add_argument("--N", type=int, nargs="+", default=[8, 12, 16, 24])
    a = ap.parse_args()
    rows = census() if 8 in a.N else []
    res = []
    for N in a.N:
        warm = []
        for g in (0, 1, 2, 3, 4, None):
            r, warm = method_value(N, g, a.seconds, warm=warm)
            res.append(r)
            print(N, g, r["method_upper"], round(r["found"], 5), r["columns"], r["converged"],
                  flush=True)
    OUT.mkdir(parents=True, exist_ok=True)
    tag = "_".join(map(str, a.N))
    (OUT / f"genus_N{tag}.json").write_text(json.dumps(dict(census=rows, method=res)))


if __name__ == "__main__":
    main()
