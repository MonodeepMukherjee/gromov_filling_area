"""Pseudo-Anosov attack on Gromov's filling area conjecture: numerical test.

Setup.  A square-tiled translation surface X0 (unit torus, or the 3-square L,
genus 2, one cone point of angle 6*pi = a zero of order 2 of q = w^2) carries
a pseudo-Anosov affine map phi whose derivative M lies in its Veech group.
The Teichmueller axis of phi is X_t = g_t P X0, g_t = diag(e^t, e^-t), where P
sends the eigenlines of M to the coordinate axes.  Since P M P^-1 =
diag(lam, 1/lam) and M X0 = X0, X_{t + ln lam} is isometric to X_t: the axis
is a CLOSED geodesic in moduli space (period ln lam).  Iterating phi never
reaches the thin part.

Candidate filling.  M_{t,r} = X_t minus the open flat ball of radius r about
the cone point (the "boundary zero").  Its boundary has length L = Theta r
(Theta = cone angle).  With d_bd the intrinsic boundary distance and d_M the
interior distance, rho = max d_bd / d_M >= 1 and
    F(t, r) = Area(M) * (2 pi rho / L)^2
is the area of the smallest rescaling of M that is a genuine filling of the
circle of length 2 pi.  The conjecture says F >= 2 pi.

d_M: Dijkstra on an N x N-per-square grid, 48-neighbour stencil, edge lengths
in the flat metric of X_t.  Grid paths are slightly longer than geodesics, so
rho and F are slightly UNDER-estimated (biased toward fake counterexamples).
"""
import argparse
import json
import math

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra

SURFACES = {
    # squares: (right neighbour, top neighbour)
    "torus": dict(sq=[(0, 0)], M=[[2, 1], [1, 1]], genus=1,
                  veech=[[[1, 1], [0, 1]], [[1, 0], [1, 1]]]),
    # L: square 0 at (0,0), 1 at (1,0), 2 at (0,1)
    "L3": dict(sq=[(1, 2), (0, 1), (2, 0)], M=[[5, 2], [2, 1]], genus=2,
               veech=[[[1, 2], [0, 1]], [[1, 0], [2, 1]]]),
}


def nbrs(sq):
    S = len(sq)
    left, bot = [0] * S, [0] * S
    for s, (r, t) in enumerate(sq):
        left[r], bot[t] = s, s
    return left, bot


def axis_matrix(M):
    M = np.array(M, float)
    w, V = np.linalg.eig(M)
    o = np.argsort(-np.abs(w))
    P = np.linalg.inv(V[:, o].real)
    P /= math.sqrt(abs(np.linalg.det(P)))
    if np.linalg.det(P) < 0:
        P[1] *= -1
    return P, float(abs(w[o[0]]))


def systole(A):
    """min |A v| over primitive v in Z^2 (Lagrange-Gauss reduction): the
    shortest saddle connection of a square-tiled surface with one vertex."""
    u, v = A[:, 0].astype(float), A[:, 1].astype(float)
    while True:
        if u @ u > v @ v:
            u, v = v, u
        m = round((u @ v) / (u @ u))
        if m == 0:
            return float(np.linalg.norm(u))
        v = v - m * u


class Grid:
    def __init__(self, surf, N):
        sq = surf["sq"]
        S = len(sq)
        left, bot = nbrs(sq)
        self.S, self.N = S, N

        def norm(s, i, j, order):
            for ax in order:
                if ax == 0:
                    while i >= N:
                        s, i = sq[s][0], i - N
                    while i < 0:
                        s, i = left[s], i + N
                else:
                    while j >= N:
                        s, j = sq[s][1], j - N
                    while j < 0:
                        s, j = bot[s], j + N
            return s, i, j

        def nid(s, i, j):
            return 0 if (i == 0 and j == 0) else 1 + (s * N + i) * N + j - s

        # node 0 = cone point; others (s,i,j) != corner; ids compacted below
        ids = {}
        coords = [(-1, 0, 0)]
        for s in range(S):
            for i in range(N):
                for j in range(N):
                    if i == 0 and j == 0:
                        continue
                    ids[(s, i, j)] = len(coords)
                    coords.append((s, i, j))
        for s in range(S):
            ids[(s, 0, 0)] = 0
        self.coords = coords
        offs = [(a, b) for a in range(-3, 4) for b in range(-3, 4)
                if (a, b) != (0, 0) and math.gcd(abs(a), abs(b)) == 1]
        src, dst, dv = [], [], []
        starts = [(s, i, j) for s in range(S) for i in range(N)
                  for j in range(N)]
        seen = set()
        for (s, i, j) in starts:
            u = ids[(s, i, j)]
            for a, b in offs:
                e1 = norm(*norm(s, i + a, j, (0,)), (1,))
                e1 = norm(e1[0], e1[1], e1[2] + b, (1,))
                t1 = norm(s, i, j + b, (1,))
                e2 = norm(t1[0], t1[1] + a, t1[2], (0,))
                v1, v2 = ids[e1], ids[e2]
                if v1 != v2 or v1 == u:
                    continue  # straddles the cone point: skip
                if (u, v1) in seen:
                    continue
                seen.add((u, v1))
                src.append(u)
                dst.append(v1)
                dv.append((a / N, b / N))
        self.n = len(coords)
        self.src, self.dst = np.array(src), np.array(dst)
        self.dv = np.array(dv)
        self.ids = ids


def reduce_chart(A, gens):
    """X0 is invariant under its Veech group, so the flat surface (A, X0) is
    isometric to (A g, X0) for g in it.  Greedily minimise |A|_F so that the
    grid metric is as isotropic as possible (exact, no approximation)."""
    G = [np.array(g, float) for g in gens]
    G += [np.linalg.inv(g) for g in G]
    while True:
        cand = min((A @ g for g in G), key=np.linalg.norm)
        if np.linalg.norm(cand) >= np.linalg.norm(A) - 1e-12:
            return A
        A = cand


def run_t(surf, grid, P, t, rfracs, nsrc):
    A = reduce_chart(np.diag([math.exp(t), math.exp(-t)]) @ P, surf["veech"])
    hol = grid.dv @ A.T
    w = np.linalg.norm(hol, axis=1)
    n, src, dst = grid.n, grid.src, grid.dst
    G = csr_matrix((w, (src, dst)), shape=(n, n))
    dist, pred = dijkstra(G, indices=0, return_predecessors=True)
    # exact developed displacement from the cone point along the tree
    best = {}
    for e in np.argsort(-w):
        best[(src[e], dst[e])] = e
    order = np.argsort(dist)
    dev = np.zeros((n, 2))
    phi0 = np.zeros(n)  # sector-start angle of the first tree edge
    ref = np.zeros(n)   # X_t-angle of that sector's start ray
    # angular widths of the 4 quadrants in X_t, and the sector cycle
    e = [A @ np.array(v, float) for v in [(1, 0), (0, 1), (-1, 0), (0, -1)]]
    arg = [math.atan2(x[1], x[0]) for x in e]
    width = [(arg[(k + 1) % 4] - arg[k]) % (2 * math.pi) for k in range(4)]
    sq = surf["sq"]
    left, bot = nbrs(sq)
    start = {}
    s, k, ang = 0, 0, 0.0
    for _ in range(4 * len(sq)):
        start[(s, k)] = ang
        ang += width[k]
        s, k = [(left[s], 1), (bot[s], 2), (sq[s][0], 3), (sq[s][1], 0)][k]
    theta = ang
    N = grid.N
    for v in order[1:]:
        p = pred[v]
        if p < 0:
            continue
        ed = best[(p, v)]
        dev[v] = dev[p] + hol[ed]
        if p == 0:
            s, i, j = grid.coords[v]
            a, b = grid.dv[ed]
            # corner of square s the step left from (in square coords)
            ci = 0 if a > 0 else 1
            cj = 0 if b > 0 else 1
            if a == 0:
                ci = 0 if i < N // 2 else 1
            if b == 0:
                cj = 0 if j < N // 2 else 1
            k = {(0, 0): 0, (1, 0): 1, (1, 1): 2, (0, 1): 3}[(ci, cj)]
            phi0[v], ref[v] = start[(s, k)], arg[k]
        else:
            phi0[v], ref[v] = phi0[p], ref[p]
    rad = np.linalg.norm(dev, axis=1)
    rel = (np.arctan2(dev[:, 1], dev[:, 0]) - ref + math.pi) % (2 * math.pi)
    phi = (phi0 + rel - math.pi) % theta
    sys_t = systole(A)
    area_X = len(sq)
    rows = []
    for f in rfracs:
        r = f * sys_t
        hole = rad < r
        hole[0] = True
        ring = np.zeros(n, bool)
        unit = np.abs(grid.dv).sum(1) * N == 1  # 4-neighbour steps only
        ring[src[unit & hole[dst] & ~hole[src]]] = True
        ids = np.where(ring)[0]
        ids = ids[np.argsort(phi[ids])]
        sel = ids[np.linspace(0, len(ids) - 1, min(nsrc, len(ids))).astype(int)]
        km = ~hole[src] & ~hole[dst]
        H = csr_matrix((w[km], (src[km], dst[km])), shape=(n, n))
        D = dijkstra(H, indices=sel)[:, sel]
        dp = np.abs(phi[sel][:, None] - phi[sel][None, :])
        rr = r  # arc on the true circle
        dbd = rr * np.minimum(dp, theta - dp)
        ratio = np.where(D > 0, dbd / np.maximum(D, 1e-12), 0)
        a, b = np.unravel_index(np.argmax(ratio), ratio.shape)
        rho = max(1.0, float(ratio[a, b]))
        L = theta * r
        areaM = area_X - theta * r * r / 2
        F = areaM * (2 * math.pi * rho / L) ** 2
        rows.append(dict(t=t, chart=A.tolist(), rfrac=f, r=r, F=F, rho=rho, L=L, areaM=areaM,
                         systole=sys_t, theta=theta,
                         worst=[dev[sel[a]].tolist(), dev[sel[b]].tolist()],
                         worst_phi=[float(phi[sel[a]]), float(phi[sel[b]])]))
    return rows


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--surface", default="torus")
    ap.add_argument("--N", type=int, default=60)
    ap.add_argument("--nt", type=int, default=12)
    ap.add_argument("--nr", type=int, default=10)
    ap.add_argument("--nsrc", type=int, default=64)
    ap.add_argument("--periods", type=float, default=1.0)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    surf = SURFACES[a.surface]
    P, lam = axis_matrix(surf["M"])
    T = math.log(lam)
    grid = Grid(surf, a.N)
    res = dict(surface=a.surface, lam=lam, period=T, N=a.N, rows=[])
    rf = np.linspace(0.06, 0.49, a.nr)
    for t in np.linspace(0, a.periods * T, a.nt, endpoint=False):
        rows = run_t(surf, grid, P, float(t), rf, a.nsrc)
        res["rows"] += rows
        m = min(rows, key=lambda x: x["F"])
        print(f"t={t:.3f} sys={m['systole']:.3f} minF={m['F']:.3f} "
              f"(r/sys={m['rfrac']:.2f}, rho={m['rho']:.3f}) "
              f"theta/pi={m['theta']/math.pi:.2f}", flush=True)
    json.dump(res, open(a.out, "w"), indent=1)
