"""Genus-free lower bounds for the Holmes-Thompson filling area of the circle.

Setting. Put 2n equally spaced points on a circle of length 2nk (integer units). For a filling M
with a reversible Finsler metric let ``g_p = (d(x, p) - d(x, p + n) + nk) / 2`` for p in Z/2n. The
map ``G = (g_0, ..., g_{n-1})`` is 1-Lipschitz from M to l^infty_n, takes values in the polytope

    E = {F in R^n : |F_{p+1} - F_p| <= k, F_n = nk - F_0},

and restricts to the distance functions on the boundary circle. If ``alpha`` is a 1-form on E, then

    boundary flux of alpha = int_M G^* d(alpha) <= HT-comass(d alpha) * HT(M),

for every oriented M, whatever its genus. For a constant 2-form K the HT-comass on l^infty_n equals
(pi/4) max_{p, r in {-1,1}^n} p^T K r (a cut norm). We take alpha to be a Whitney 1-form on the
alcoved triangulation of E (simplices ``v_0, v_0 + e_1 x_{s(1)}, v_0 + e_1 x_{s(1)} + e_2
x_{s(2)}, ...`` with signs e and a permutation s, starting at points congruent to (0, k, 2k, ...)
mod 2). Then d(alpha) is constant on each simplex, and maximising the flux is a linear program:

    maximise  flux(alpha)   subject to   p^T K_t(alpha) r <= 1   for all simplices t, signs p, r,

    HT(M) >= 4 pi L / n^2,   L = flux / (k^2 max_t ||K_t||).

Any alpha gives a valid bound after dividing by its largest cut norm, so solver tolerances do not
matter; ``verify_whitney.py`` checks the saved integer certificate exactly.

Restricting alpha to sums of forms that depend on s <= 3 anchors only (``--subsets 3``) loses
little and keeps the program small for n = 8, 9.

    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
        scripts/finsler/whitney_calibration.py 8 1 --subsets 3 --time 600
"""

from __future__ import annotations

import argparse
import gzip
import itertools
import json
import sys
import time
from pathlib import Path

import numba as nb
import numpy as np
import scipy.linalg as sla
import scipy.sparse as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from constant_calibration import best_constant  # noqa: E402

OUT = Path(__file__).resolve().parents[2] / "results" / "finsler"
SCALE = 1 << 24  # certificates store alpha as integer multiples of 1 / SCALE


# ---------------------------------------------------------------- the triangulated polytope


class Polytope:
    """Integer points of E, coded by their slopes ``F_{p+1} - F_p`` in base 2k + 1."""

    def __init__(self, n, k):
        self.n, self.k = n, k
        b, M = 2 * k + 1, (2 * k + 1) ** n
        c, dg = np.arange(M), np.zeros((M, n), np.int64)
        for p in range(n):
            dg[:, p], c = c % b - k, c // b
        ok = (dg.sum(1) - n * k) % 2 == 0
        self.index = np.where(ok, np.cumsum(ok) - 1, -1)
        self.pw, D = b ** np.arange(n), dg[ok]
        F0 = (n * k - D.sum(1)) // 2
        self.F = F0[:, None] + np.concatenate([np.zeros((len(D), 1), int), np.cumsum(D[:, :-1], 1)],
                                              1)
        self.size = len(D)
        self.rot = self.find(np.concatenate([D[:, 1:], -D[:, :1]], 1))
        self.ref = self.find(D[:, ::-1])
        # type of a point: the set of coordinates p with F_p - kp odd
        self.type = (((self.F - k * np.arange(n)) % 2) << np.arange(n)).sum(1)
        self.step = np.full((self.size, n, 2), -1)
        for p in range(n):
            for s, e in enumerate((1, -1)):
                E = D.copy()
                E[:, p] -= e
                E[:, p - 1] += e if p else -e
                good = (np.abs(E) <= k).all(1)
                self.step[good, p, s] = self.find(E[good])
        mn, a = np.full(self.size, self.size), np.arange(self.size)
        for _ in range(2):
            for _ in range(2 * n):
                mn = np.minimum(mn, np.where(self.type[a] == 0, a, self.size))
                a = self.rot[a]
            a = self.ref[a]
        self.orbit = mn
        even = np.nonzero(self.type == 0)[0]
        self.starts = even[mn[even] == even]

    def find(self, D):
        return self.index[((D + self.k) * self.pw).sum(1)]

    def boundary(self):
        """Lattice points of the boundary circle, one per unit step."""
        n, k, N = self.n, self.k, self.n * self.k
        P = []
        for x in range(2 * N + 1):
            f = [min((x - k * p) % (2 * N), (k * p - x) % (2 * N)) for p in range(n)]
            f.append(N - f[0])
            P.append(np.diff(f))
        return self.find(np.array(P))


@nb.njit(cache=True)
def flags(start, step, n, cap):
    """All simplices with first vertex ``start``: chains adding +-e_p, one coordinate at a time."""
    out = np.empty((cap, n + 1), np.int32)
    v = np.zeros(n + 1, np.int64)
    used = np.zeros(n + 1, np.int64)
    pos = np.zeros(n + 1, np.int64)
    v[0], c, d = start, 0, 0
    while d >= 0:
        if d == n:
            if c < cap:
                out[c] = v
            c += 1
            d -= 1
            continue
        q = pos[d]
        if q == 2 * n:
            d -= 1
            continue
        pos[d] += 1
        p = q >> 1
        w = step[v[d], p, q & 1]
        if (used[d] >> p) & 1 or w < 0:
            continue
        d += 1
        v[d], used[d], pos[d] = w, used[d - 1] | (1 << p), 0
    return out[:min(c, cap)], c


@nb.njit(parallel=True, cache=True)
def encode(alc, size, keys, code, E, off):
    m, w = alc.shape
    for t in nb.prange(m):
        h = 0
        for i in range(w):
            for j in range(i + 1, w):
                key = np.int64(alc[t, i]) * size + alc[t, j]
                lo, hi = 0, len(keys)
                while lo < hi:
                    mid = (lo + hi) >> 1
                    if keys[mid] < key:
                        lo = mid + 1
                    else:
                        hi = mid
                E[off + t, h] = code[lo]
                h += 1


class Problem:
    """Edge orbits, simplices (one per orbit) and the boundary functional."""

    def __init__(self, n, k):
        P = self.P = Polytope(n, k)
        self.n, self.k = n, k
        blocks, keys = [], np.zeros(0, np.int64)
        for s in P.starts:
            _, c = flags(s, P.step, n, 1)
            alc, _ = flags(s, P.step, n, c)
            if k % 2:  # for odd k a rotation reverses simplices: keep one of each pair
                alc = alc[P.orbit[s] <= P.orbit[P.rot[alc[:, n]]]]
            for i, j in itertools.combinations(range(n + 1), 2):
                keys = np.union1d(keys, np.unique(alc[:, i].astype(np.int64) * P.size + alc[:, j]))
            blocks.append(alc)
        best, sg, zero = self.canon(keys // P.size, keys % P.size)
        self.edges, inv = np.unique(best, return_inverse=True)
        self.nv = len(self.edges)
        self.zero = np.zeros(self.nv, bool)
        np.logical_or.at(self.zero, inv, zero)
        code = ((inv + 1) * sg).astype(np.int32)
        self.E = np.empty((sum(map(len, blocks)), n * (n + 1) // 2), np.int32)
        off = 0
        while blocks:
            b = blocks.pop()
            encode(b, P.size, keys, code, self.E, off)
            off += len(b)
        path = P.boundary()
        a, b = path[:-1], path[1:]
        low = (P.type[a] & P.type[b]) == P.type[a]
        c, s, _ = self.canon(np.where(low, a, b), np.where(low, b, a))
        self.o = np.zeros(self.nv)
        np.add.at(self.o, np.searchsorted(self.edges, c), s * np.where(low, 1.0, -1.0))

    def canon(self, u, v):
        """Smallest image of each edge under the dihedral group, with sign; edges run from the
        smaller to the larger type. ``zero`` marks edges that the symmetry forces to 0."""
        P = self.P
        best = np.full(len(u), np.iinfo(np.int64).max)
        sg, zero = np.zeros(len(u), np.int8), np.zeros(len(u), bool)
        a, b = u, v
        for r in (1, -1):
            for _ in range(2 * self.n):
                low = (P.type[a] & P.type[b]) == P.type[a]
                key = np.where(low, a * P.size + b, b * P.size + a)
                s = np.where(low, r, -r)
                zero = (zero | ((key == best) & (sg != s))) & ~(key < best)
                sg = np.where(key < best, s, sg).astype(np.int8)
                best = np.minimum(best, key)
                a, b = P.rot[a], P.rot[b]
            a, b = P.ref[a], P.ref[b]
        return best, sg, zero


# ---------------------------------------------------------------- cut norms


@nb.njit(inline="always")
def curvature(e, x, n, W):
    """The constant 2-form d(alpha) on a simplex, in the basis of its edge steps."""
    a = np.zeros((n + 1, n + 1))
    h = 0
    for i in range(n + 1):
        for j in range(i + 1, n + 1):
            c = e[h]
            a[i, j] = x[c - 1] if c > 0 else -x[-c - 1]
            h += 1
    for i in range(n):
        W[i, i] = 0
        for j in range(i + 1, n):
            mid = a[i + 1, j] if i + 1 < j else 0.0
            W[i, j] = 2 * (a[i + 1, j + 1] - a[i, j + 1] - mid + a[i, j])
            W[j, i] = -W[i, j]


@nb.njit(parallel=True, cache=True, fastmath=True)
def cut_norms(E, x, n):
    """max_{p, r} p^T K r for every simplex, and a maximising r (bit i set: r_i = -1)."""
    m = E.shape[0]
    val, arg = np.empty(m), np.empty(m, np.int64)
    for t in nb.prange(m):
        W, y = np.zeros((n, n)), np.zeros(n)
        curvature(E[t], x, n, W)
        s = 0.0
        for i in range(n):
            for j in range(n):
                y[i] += W[i, j]
            s += abs(y[i])
        best, bits, r = s, 0, 0
        for g in range(1, 1 << (n - 1)):
            c, q = 1, g
            while q & 1 == 0:
                c, q = c + 1, q >> 1
            r ^= 1 << c
            sg = -2.0 if (r >> c) & 1 else 2.0
            s = 0.0
            for i in range(n):
                y[i] += sg * W[i, c]
                s += abs(y[i])
            if s > best:
                best, bits = s, r
        val[t], arg[t] = best, bits
    return val, arg


@nb.njit(cache=True)
def cut_rows(ts, args, E, x, n, nv):
    """Coefficients of x -> p^T K_t(x) r for the maximising p, r of each listed simplex."""
    m = len(ts)
    I, C = np.zeros((m, 2 * n * (n - 1)), np.int64), np.zeros((m, 2 * n * (n - 1)))
    L, dense = np.zeros(m, np.int64), np.zeros(nv)
    pid, h = np.zeros((n + 1, n + 1), np.int64), 0
    for i in range(n + 1):
        for j in range(i + 1, n + 1):
            pid[i, j] = h
            h += 1
    W, touched = np.zeros((n, n)), np.empty(4 * n * n, np.int64)
    for z in range(m):
        e, r, y, nt = E[ts[z]], args[z], np.zeros(n), 0
        curvature(e, x, n, W)
        for i in range(n):
            for j in range(n):
                y[i] += W[i, j] * (-1.0 if (r >> j) & 1 else 1.0)
        for i in range(n):
            pi, ri = (1.0 if y[i] >= 0 else -1.0), (-1.0 if (r >> i) & 1 else 1.0)
            for j in range(i + 1, n):
                pj, rj = (1.0 if y[j] >= 0 else -1.0), (-1.0 if (r >> j) & 1 else 1.0)
                q = 2 * (pi * rj - pj * ri)
                if q == 0:
                    continue
                for u, v, sg in ((i + 1, j + 1, 1.0), (i, j + 1, -1.0), (i + 1, j, -1.0),
                                 (i, j, 1.0)):
                    if u == v:
                        continue
                    c = e[pid[u, v]]
                    dense[abs(c) - 1] += q * sg * (1.0 if c > 0 else -1.0)
                    touched[nt] = abs(c) - 1
                    nt += 1
        for g in range(nt):
            c = touched[g]
            if dense[c] != 0:
                I[z, L[z]], C[z, L[z]], dense[c] = c, dense[c], 0
                L[z] += 1
    return I, C, L


# ---------------------------------------------------------------- calibrations and the solver


def constant_form(Q):
    """The best constant calibration, as values on edge orbits (cut norm 1)."""
    n, P = Q.n, Q.P
    K = best_constant(n)[1]
    G = P.F - n * Q.k / 2
    return 0.5 * np.einsum("ei,ij,ej->e", G[Q.edges // P.size], K, G[Q.edges % P.size])


def subset_orbits(n, s):
    seen, out = set(), []
    for S in itertools.combinations(range(n), s):
        if S not in seen:
            out.append(S)
            seen.update(tuple(sorted((e * a + r) % n for a in S)) for r in range(n) for e in (1, -1))
    return out


def subset_basis(Q, s):
    """Columns: symmetrised Whitney 1-forms pulled back from the coordinates of s anchors."""
    n, P = Q.n, Q.P
    base, blocks = n * Q.k + 2, []
    for S in subset_orbits(n, s):
        code, M = (P.F[:, list(S)] * base ** np.arange(s)).sum(1), base**s
        R, K, Z = [], [], []
        u, v = Q.edges // P.size, Q.edges % P.size
        for r in (1, -1):
            for _ in range(2 * n):
                cu, cv = code[u], code[v]
                nz = cu != cv
                R.append(np.nonzero(nz)[0])
                K.append((np.minimum(cu, cv) * M + np.maximum(cu, cv))[nz])
                Z.append(np.where(cu < cv, r, -r)[nz])
                u, v = P.rot[u], P.rot[v]
            u, v = P.ref[u], P.ref[v]
        uq, inv = np.unique(np.concatenate(K), return_inverse=True)
        B = sp.csc_matrix((np.concatenate(Z).astype(float), (np.concatenate(R), inv)),
                          shape=(Q.nv, len(uq)))
        B.sum_duplicates()
        B.eliminate_zeros()
        blocks.append(B)
    B = sp.hstack(blocks).tocsc()
    B.sort_indices()
    keep, seen = [], set()
    for j in range(B.shape[1]):
        a, b = B.indptr[j], B.indptr[j + 1]
        if a == b:
            continue
        key = (B.indices[a:b].tobytes(), np.round(B.data[a:b] / B.data[a], 9).tobytes())
        if key not in seen:
            seen.add(key)
            keep.append(j)
    B = B[:, keep]
    return B @ sp.diags(1 / np.sqrt(np.asarray(B.multiply(B).sum(0)).ravel()))


def factor(H):
    """Cholesky factor, with the smallest diagonal shift that makes it succeed."""
    d = np.diag_indices(len(H))
    for eps in (1e-14, 1e-12, 1e-10, 1e-8):
        try:
            G = H.copy()
            G[d] *= 1 + eps
            G[d] += eps * 1e-2 * H.trace() / len(H)
            return sla.cho_factor(G, overwrite_a=True, check_finite=False)
        except np.linalg.LinAlgError:
            continue
    return None


def interior_point(A, c, B, z, tol=1e-5, maxit=60):
    """max c.z, A z <= 1, |z| <= B, from a strictly feasible z (Mehrotra predictor-corrector)."""
    m, n = A.shape
    z, s, dual = z.copy(), 1 - A @ z, np.inf
    su, sl = B - z, B + z
    mu = max(1e-3, abs(c @ z)) / (m + 2 * n)
    lam, pu, pl = mu / s, mu / su, mu / sl
    longest = lambda x, d: min(1.0, (-x[d < 0] / d[d < 0]).min(initial=1.0))  # noqa: E731
    for _ in range(maxit):
        rd = c - A.T @ lam - pu + pl
        mu = (lam @ s + pu @ su + pl @ sl) / (m + 2 * n)
        dual = lam.sum() + B * (pu.sum() + pl.sum())
        if abs(rd).max() < 1e-7 * max(1, abs(c).max()) and dual - c @ z < tol * max(1, abs(c @ z)):
            break
        w = lam / s
        H = (A.T * w) @ A
        H[np.diag_indices(n)] += pu / su + pl / sl
        F = factor(H)
        if F is None:
            break

        def step(t, cr, cu, cl):
            rhs = c - A.T @ ((t - cr) / s) - (t - cu) / su + (t - cl) / sl
            dz = sla.cho_solve(F, rhs, check_finite=False)
            ds = -A @ dz
            return (dz, ds, (t - cr) / s - lam - w * ds, (t - cu) / su - pu + pu / su * dz,
                    (t - cl) / sl - pl - pl / sl * dz)

        dz, ds, dl, du, dv = step(0.0, 0.0, 0.0, 0.0)
        ap = min(longest(s, ds), longest(su, -dz), longest(sl, dz))
        ad = min(longest(lam, dl), longest(pu, du), longest(pl, dv))
        aff = ((lam + ad * dl) @ (s + ap * ds) + (pu + ad * du) @ (su - ap * dz)
               + (pl + ad * dv) @ (sl + ap * dz)) / (m + 2 * n)
        dz, ds, dl, du, dv = step(mu * (aff / mu) ** 3, dl * ds, -du * dz, dv * dz)
        ap = 0.995 * min(longest(s, ds), longest(su, -dz), longest(sl, dz))
        ad = 0.995 * min(longest(lam, dl), longest(pu, du), longest(pl, dv))
        z, s, lam, pu, pl = z + ap * dz, s + ap * ds, lam + ad * dl, pu + ad * du, pl + ad * dv
        su, sl = B - z, B + z
    return z, lam, dual


def solve(Q, B, limit=600.0, add=1200, gap=2e-5, box=12.0, maxrows=12000, x0=None):
    """In-out cutting planes. Returns the best calibration found, scaled to cut norm <= 1."""
    n, k, t0 = Q.n, Q.k, time.time()
    x = constant_form(Q) if x0 is None else x0.copy()
    x[Q.zero] = 0
    x /= cut_norms(Q.E, x, n)[0].max() * (1 + 1e-7)
    BB = sp.hstack([B, sp.csc_matrix(x[:, None])]).tocsr()
    nz, c = BB.shape[1], BB.T @ Q.o
    zin = np.zeros(nz)
    zin[-1] = 1.0
    lb, ub, seen = c @ zin / k**2, np.inf, set()
    print(f"n={n} k={k}: {Q.nv} edge orbits, {len(Q.E)} simplices, {nz} variables; "
          f"constant calibration {2*lb/n**2:.6f}", flush=True)

    def cuts(z, cap):
        y = BB @ z
        val, arg = cut_norms(Q.E, y, n)
        od = np.nonzero(val > 1 + 1e-7)[0]
        if len(od) == 0:
            return np.zeros((0, nz)), val.max()
        if len(od) > 4 * cap:
            od = od[np.argpartition(-val[od], 4 * cap)[:4 * cap]]
        od = od[np.argsort(-val[od])]
        I, C, L = cut_rows(od, arg[od], Q.E, y, n, Q.nv)
        use = np.arange(I.shape[1])[None, :] < L[:, None]
        R = sp.csr_matrix((C[use], (np.repeat(np.arange(len(od)), L), I[use])),
                          shape=(len(od), Q.nv))
        R, keep = np.asarray((R @ BB).todense()), []
        for q in range(len(R)):
            key = np.round(R[q], 6).tobytes()
            if key not in seen:
                seen.add(key)
                keep.append(q)
                if len(keep) >= cap:
                    break
        return R[keep], val.max()

    A = cuts(zin * 1.2, add)[0]
    it = 0
    while time.time() - t0 < limit:
        zl, lam, dual = interior_point(A, c, box, zin * 0.9)
        it, ub, step, new = it + 1, dual / k**2, 0.5, []
        while True:  # separate between the incumbent and the optimum of the relaxation
            y = zin + step * (zl - zin)
            R, m = cuts(y, add)
            new.append(R)
            if m > 1 + 1e-7:
                if c @ y / m / k**2 > lb:
                    zin, lb = y / m, c @ y / m / k**2
                break
            zin, lb, step = y / max(1, m), c @ y / max(1, m) / k**2, step * 1.6
            if step >= 1:
                break
        R, m = cuts(zl, add)
        new.append(R)
        if c @ zl / m / k**2 > lb:
            zin, lb = zl / m, c @ zl / m / k**2
        count = sum(map(len, new))
        print(f"  round {it:2d}: {2*lb/n**2:.6f} <= value <= {2*ub/n**2:.6f}  rows {len(A)}  "
              f"new {count}  {time.time()-t0:.0f}s", flush=True)
        if len(A) > maxrows // 2:
            drop = (lam <= 1e-6 * lam.max()) & (1 - A @ zl >= 0.15)
            for q in np.nonzero(drop)[0]:
                seen.discard(np.round(A[q], 6).tobytes())
            A = A[~drop]
        A = np.vstack([A] + new)
        if ub - lb < gap * ub or count == 0:
            break
    x = BB @ zin
    return x / max(1.0, cut_norms(Q.E, x, n)[0].max()), ub


def save(Q, x, path):
    """Integer certificate: one line ``u v a`` per edge orbit, alpha(u -> v) = a / SCALE."""
    P, lines = Q.P, []
    a = np.round(x * SCALE).astype(np.int64)
    a[Q.zero] = 0
    for e, w in zip(Q.edges, a):
        if w:
            u, v = P.F[e // P.size], P.F[e % P.size]
            lines.append(f"{'.'.join(map(str, u))} {'.'.join(map(str, v))} {w}")
    head = json.dumps({"n": Q.n, "k": Q.k, "scale": SCALE})
    with gzip.GzipFile(path, "wb", mtime=0) as f:
        f.write((head + "\n" + "\n".join(lines) + "\n").encode())


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("n", type=int)
    ap.add_argument("k", type=int)
    ap.add_argument("--subsets", type=int, default=0, help="anchors per term (0: all of them)")
    ap.add_argument("--time", type=float, default=600.0)
    ap.add_argument("--out", type=Path, default=OUT)
    a = ap.parse_args()
    Q = Problem(a.n, a.k)
    full = a.subsets in (0, a.n)
    B = sp.identity(Q.nv, format="csc") if full else subset_basis(Q, a.subsets)
    x, ub = solve(Q, B, limit=a.time)
    L = Q.o @ x / a.k**2
    a.out.mkdir(parents=True, exist_ok=True)
    path = a.out / f"whitney_n{a.n}_k{a.k}.txt.gz"
    save(Q, x, path)
    print(f"L = {L:.7f}  HT >= {4*np.pi*L/a.n**2:.6f} = {2*L/a.n**2:.6f} * 2 pi   -> {path.name}")


if __name__ == "__main__":
    main()
