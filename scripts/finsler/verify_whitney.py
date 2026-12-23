"""Independent exact check of the Whitney-form certificates (integer arithmetic throughout).

Shares no code with ``whitney_calibration.py``. The certificate gives an integer A(u -> v) on one
representative of each edge orbit. This script

1. lists all integer points of E = {|F_{p+1} - F_p| <= k, F_n = nk - F_0} as height vectors,
2. spreads A over all edges with the dihedral group (orientation character +1 / -1) and checks
   that the values are consistent,
3. runs through the simplices ``v_0, v_0 + e_1 x_{s(1)}, ...`` of the alcoved triangulation and
   finds the largest cut norm max_{p,r in {-1,1}^n} p^T W r of the constant 2-forms W = d(alpha),
4. evaluates A on the boundary circle and prints the exact rational

       L = flux / (k^2 max ||W||),     HT(M) >= 4 pi L / n^2,     #squares(C_{2nk}) >= k^2 L.

With ``--all`` step 3 visits every simplex of E; without it, only simplices whose first vertex is
the least in its orbit (enough, because step 2 makes A equivariant).

    .venv/bin/python3 scripts/finsler/verify_whitney.py results/finsler/whitney_n8_k1.txt.gz
"""

from __future__ import annotations

import argparse
import gzip
import json
import time
from fractions import Fraction
from math import pi
from pathlib import Path

import numba as nb
import numpy as np


def lattice(n, k):
    """All integer points of E, as rows (F_0, ..., F_{n-1}), in lexicographic order."""
    pts = np.arange(0, n * k + 1)[:, None]
    for _ in range(n - 1):
        pts = np.concatenate([np.column_stack([pts, pts[:, -1] + d]) for d in range(-k, k + 1)])
    last = n * k - pts[:, 0] - pts[:, -1]
    pts = pts[np.abs(last) <= k]
    return pts[np.lexsort(pts.T[::-1])]


class Index:
    def __init__(self, pts, n, k):
        self.w = (n * k + 1) ** np.arange(n - 1, -1, -1, dtype=np.int64)
        self.top, self.keys = n * k, pts @ self.w

    def __call__(self, F):
        """Row numbers of integer points; -1 outside E."""
        inside = ((F >= 0) & (F <= self.top)).all(1)
        key = np.where(inside[:, None], F, 0) @ self.w
        pos = np.minimum(np.searchsorted(self.keys, key), len(self.keys) - 1)
        return np.where(inside & (self.keys[pos] == key), pos, -1)


def neighbour_table(pts, idx, n):
    """nb[u, m] = index of u + (vector with digits m in base 3, digit 2 = -1), or -1."""
    dig = np.array([[(m // 3**p) % 3 for p in range(n)] for m in range(3**n)])
    dig[dig == 2] = -1
    out = np.empty((len(pts), 3**n), np.int32)
    for m in range(3**n):
        out[:, m] = idx(pts + dig[m])
    return out


@nb.njit(parallel=True, cache=True)
def largest_cut_norm(starts, nbr, val, n):
    """max over simplices of max_r ||W r||_1, and the number of simplices visited."""
    m = len(starts)
    best, count = np.zeros(m, np.int64), np.zeros(m, np.int64)
    pw = np.ones(n + 1, np.int64)
    for i in range(1, n + 1):
        pw[i] = 3 * pw[i - 1]
    for q in nb.prange(m):
        v = np.zeros(n + 1, np.int64)
        dg = np.zeros(n + 1, np.int64)  # dg[i]: digits of v_i - v_0
        used, pos = np.zeros(n + 1, np.int64), np.zeros(n + 1, np.int64)
        a = np.zeros((n + 1, n + 1), np.int64)
        W, y = np.zeros((n, n), np.int64), np.zeros(n, np.int64)
        v[0], d = starts[q], 0
        while d >= 0:
            if d == n:
                count[q] += 1
                for i in range(n):
                    for j in range(i + 1, n):
                        mid = a[i + 1, j] if i + 1 < j else 0
                        W[i, j] = 2 * (a[i + 1, j + 1] - a[i, j + 1] - mid + a[i, j])
                        W[j, i] = -W[i, j]
                s = 0
                for i in range(n):
                    y[i] = 0
                    for j in range(n):
                        y[i] += W[i, j]
                    s += abs(y[i])
                top, r = s, 0
                for g in range(1, 1 << (n - 1)):
                    c = 1
                    while not (g >> (c - 1)) & 1:
                        c += 1
                    r ^= 1 << c
                    t = -2 if (r >> c) & 1 else 2
                    s = 0
                    for i in range(n):
                        y[i] += t * W[i, c]
                        s += abs(y[i])
                    top = max(top, s)
                best[q] = max(best[q], top)
                d -= 1
                continue
            if pos[d] == 2 * n:
                d -= 1
                continue
            p, neg = pos[d] >> 1, pos[d] & 1
            pos[d] += 1
            if (used[d] >> p) & 1:
                continue
            dig = dg[d] + (2 if neg else 1) * pw[p]
            w = nbr[v[0], dig]
            if w < 0:
                continue
            v[d + 1], dg[d + 1] = w, dig
            for i in range(d + 1):
                a[i, d + 1] = val[v[i], dig - dg[i]]
            used[d + 1], pos[d + 1] = used[d] | (1 << p), 0
            d += 1
    return best.max(), count.sum()


class Certificate:
    """The certificate spread over all edges: ``val[u, m]`` is A on the edge from lattice point u
    in the direction with digits m, ``nbr[u, m]`` the other end (-1: outside E)."""

    def __init__(self, path):
        with gzip.open(path, "rt") as f:
            head = json.loads(f.readline())
            rows = [line.split() for line in f]
        n, k = self.n, self.k = head["n"], head["k"]
        self.pts = pts = lattice(n, k)
        self.idx = idx = Index(pts, n, k)
        assert (idx(pts) == np.arange(len(pts))).all()
        self.nbr = neighbour_table(pts, idx, n)
        U = np.array([[int(t) for t in r[0].split(".")] for r in rows])
        V = np.array([[int(t) for t in r[1].split(".")] for r in rows])
        A = np.array([int(r[2]) for r in rows], np.int64)
        assert abs(A).max() < 2**31
        self.val = np.zeros(self.nbr.shape, np.int32)
        known = np.zeros(self.nbr.shape, bool)
        for chi in (1, -1):
            for _ in range(2 * n):
                for X, Y, w in ((U, V, chi * A), (V, U, -chi * A)):
                    u, m = idx(X), self.digits(Y - X)
                    assert (u >= 0).all() and (idx(Y) >= 0).all()
                    same = ~known[u, m] | (self.val[u, m] == w)
                    assert same.all(), "certificate is not equivariant"
                    known[u, m], self.val[u, m] = True, w
                U, V = self.turn(U), self.turn(V)
            U, V = self.flip(U), self.flip(V)

    def digits(self, D):
        assert (np.abs(D) <= 1).all() and D.any(1).all()
        return np.where(D < 0, 2, D) @ 3 ** np.arange(self.n)

    def turn(self, X):
        return np.column_stack([X[:, 1:], self.n * self.k - X[:, :1]])

    def flip(self, X):
        return np.column_stack([X[:, :1], self.n * self.k - X[:, :0:-1]])

    def starts(self, everything=False):
        """First vertices of simplices: F_p = kp mod 2. By default one per orbit of the group."""
        pts, m = self.pts, len(self.pts)
        even = ((pts - self.k * np.arange(self.n)) % 2 == 0).all(1)
        if everything:
            return np.nonzero(even)[0]
        low, img = np.full(m, m), pts
        for _ in range(2):
            for _ in range(2 * self.n):
                j = self.idx(img)
                low = np.minimum(low, np.where(even[j], j, m))
                img = self.turn(img)
            img = self.flip(img)
        return np.nonzero(even & (low == np.arange(m)))[0]

    def flux(self):
        """A summed along the distance functions of the boundary circle, one unit step at a time."""
        N = self.n * self.k
        s = np.arange(2 * N + 1)[:, None] - self.k * np.arange(self.n)[None, :]
        F = np.minimum(s % (2 * N), (-s) % (2 * N))
        return int(self.val[self.idx(F[:-1]), self.digits(np.diff(F, axis=0))].sum(dtype=np.int64))


def check(path, everything=False, verbose=True):
    t0 = time.time()
    c = Certificate(path)
    n, k, flux = c.n, c.k, c.flux()
    top, count = largest_cut_norm(c.starts(everything), c.nbr, c.val, n)
    L = Fraction(flux, k * k * int(top))
    rec = {"n": n, "k": k, "L": str(L), "L_float": float(L), "fraction_of_2pi": float(2*L/n**2),
           "holmes_thompson_lower_bound": 4 * pi * float(L) / n**2, "simplices": int(count),
           "all_simplices": bool(everything), "lattice_points": len(c.pts)}
    if verbose:
        print(f"n={n} k={k}: L = {flux}/{k*k*int(top)} = {float(L):.7f}   HT >= "
              f"{rec['holmes_thompson_lower_bound']:.6f} = {rec['fraction_of_2pi']:.6f} * 2 pi   "
              f"[{count} simplices{' (all)' if everything else ''}, {time.time()-t0:.0f}s]", flush=True)
    return rec


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("files", nargs="+", type=Path)
    ap.add_argument("--all", action="store_true", help="visit every simplex, not one per orbit")
    ap.add_argument("--json", type=Path, help="write the exact results to this file")
    a = ap.parse_args()
    out = [check(f, a.all) for f in a.files]
    if a.json:
        a.json.write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
