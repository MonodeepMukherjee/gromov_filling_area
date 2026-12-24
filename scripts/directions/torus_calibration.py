#!/usr/bin/env python3
"""Direction 1: position-dependent calibrations with the true pointwise constant.

Anchors p_i = i pi/n (0 <= i < n) with antipodes p_i'.  On an oriented filling M put
    g_i = (d(., p_i) - d(., p_i') + pi)/2,   u_i = (n/pi)(g_i - pi/2).
g_i is 1-Lipschitz, equals d(., p_i) on the rim, and u lands in
    E_n = {u : |u_i - u_{i+1}| <= 1, u_n = -u_0}.
For weights W_k piecewise constant on a grid the 2-form
    omega = sum_{i<j} W_{j-i}(u_i, u_j) du_i ^ du_j
is closed, and Stokes gives int_M omega = sum_k (n-k) int_{R_k} W_k, where
R_k = {|s-t| <= k, |s+t| <= n-k}.  Pointwise |grad g_i| <= 1, so
    Area(M) >= (pi/n)^2 * sum_k (n-k) int_{R_k} W_k      whenever, for each grid box meeting E_n,
    V(theta) = sum_{i<j} W_{j-i}(box) sin(theta_j - theta_i) <= 1   for ALL angles theta.   (*)
Zust's LP replaces (*) by the stronger demand W >= 0, sum W <= 1.  Here (*) itself is imposed:
an LP in W with cuts (box, theta) from a coordinate-ascent oracle.  (*) is certified by
H_box <= D with D diagonal and tr D <= 1 (the dual of the max-cut type SDP).

    python3 scripts/memguard.py --max-gb 6 -- python3 scripts/directions/torus_calibration.py 4 --mesh 0.5
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

import numba as nb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from zust_linf_lp import cell_area  # noqa: E402

OUT = ROOT / "results" / "directions"


@nb.njit(cache=True)
def enumerate_boxes(n, lo, hi, cap):
    """Canonical representatives of the grid boxes whose interior meets E_n."""
    N = len(lo)
    out = np.empty((cap, n), np.int16)
    m, total = 0, 0
    c = np.full(n, -1, np.int64)
    d = 0
    img, cur = np.empty(n, np.int64), np.empty(n, np.int64)
    while d >= 0:
        c[d] += 1
        if c[d] >= N:
            c[d] = -1
            d -= 1
            continue
        a, ok = c[d], True
        # differences against every earlier anchor and its antipode
        if not (2 * lo[a] < n and -2 * hi[a] < n):
            ok = False
        for i in range(d):
            if not ok:
                break
            b, k = c[i], d - i
            if not (lo[a] - hi[b] < k and lo[b] - hi[a] < k
                    and lo[a] + lo[b] < n - k and -hi[a] - hi[b] < n - k):
                ok = False
        if not ok:
            continue
        if d < n - 1:
            d += 1
            continue
        total += 1
        # canonical = lexicographically minimal under the dihedral group of order 4n
        minimal = True
        for refl in range(2):
            for i in range(n):
                cur[i] = c[n - 1 - i] if refl else c[i]
            for _ in range(2 * n):
                for i in range(n):
                    if cur[i] != c[i]:
                        if cur[i] < c[i]:
                            minimal = False
                        break
                if not minimal:
                    break
                first = cur[0]
                for i in range(n - 1):
                    cur[i] = cur[i + 1]
                cur[n - 1] = N - 1 - first
            if not minimal:
                break
        if minimal:
            if m == cap:
                return out[:0], -1
            for i in range(n):
                out[m, i] = c[i]
            m += 1
    return out[:m], total


def variables(n, cells):
    """Orbits of weight entries (k, a, b); returns var table and areas (Fractions if exact)."""
    N = len(cells)
    A = {}
    for k in range(1, n):
        for a in range(N):
            for b in range(N):
                v = cell_area(n, k, *cells[a], *cells[b])
                if v > 1e-12:
                    A[k, a, b] = v
    par = {v: v for v in A}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    for k, a, b in A:
        for t in ((k, b, a), (k, N - 1 - a, N - 1 - b), (n - k, b, N - 1 - a)):
            par[find((k, a, b))] = find(t)
    reps = sorted({find(v) for v in A})
    idx = {r: m for m, r in enumerate(reps)}
    var = np.full((n, N, N), -1, np.int32)
    w = np.zeros(len(reps))
    for v, ar in A.items():
        var[v] = idx[find(v)]
        w[var[v]] += (n - v[0]) * ar
    return var, w


@nb.njit(cache=True, parallel=True)
def oracle(boxvar, x, n, starts, sweeps, seed):
    """Best angles per box by coordinate ascent on V; returns values and unit vectors."""
    B = boxvar.shape[0]
    val, Z = np.empty(B), np.empty((B, n), np.complex128)
    for b in nb.prange(B):
        np.random.seed(seed + b)
        H = np.zeros((n, n), np.complex128)
        for i in range(n):
            for j in range(i + 1, n):
                H[i, j] = -0.5j * x[boxvar[b, i, j]]
                H[j, i] = 0.5j * x[boxvar[b, i, j]]
        best = -1.0
        z = np.empty(n, np.complex128)
        for s in range(starts):
            for i in range(n):
                t = math.pi * i / n * (2 * s + 1) if s < n else 2 * math.pi * np.random.random()
                z[i] = complex(math.cos(t), math.sin(t))
            old = -1.0
            for it in range(sweeps):
                tot = 0.0
                for i in range(n):
                    h = 0j
                    for j in range(n):
                        h += H[i, j] * z[j]
                    r = abs(h)
                    if r > 1e-14:
                        z[i] = h / r
                    tot += r
                if it > 4 and tot - old < 1e-12:
                    break
                old = tot
            v = 0.0
            for i in range(n):
                for j in range(i + 1, n):
                    v += x[boxvar[b, i, j]] * (z[i].conjugate() * z[j]).imag
            if v > best:
                best = v
                Z[b] = z
        val[b] = best
    return val, Z


def make_boxvar(boxes, var, n):
    bv = np.zeros((len(boxes), n, n), np.int32)
    for i in range(n):
        for j in range(i + 1, n):
            bv[:, i, j] = var[j - i, boxes[:, i], boxes[:, j]]
    assert (bv >= 0).all()
    return bv


def cuts(bv, sel, Z, n, nv):
    iu, ju = np.triu_indices(n, 1)
    data = (Z[sel][:, iu].conj() * Z[sel][:, ju]).imag
    cols = bv[sel][:, iu, ju]
    rows = np.repeat(np.arange(len(sel)), len(iu))
    return csr_matrix((data.ravel(), (rows, cols.ravel())), shape=(len(sel), nv))


def dual_bounds(bv, x, Z, n, chunk=20000):
    """Upper bound of V per box: D = diag Re(conj z_i (Hz)_i), shifted until H <= D."""
    ub = np.empty(len(bv))
    for s in range(0, len(bv), chunk):
        b, z = bv[s:s + chunk], Z[s:s + chunk]
        U = np.triu(np.ones((n, n)), 1)
        W = x[b] * U
        H = -0.5j * W + 0.5j * W.transpose(0, 2, 1)
        D = (z.conj() * np.einsum("bij,bj->bi", H, z)).real
        lam = np.linalg.eigvalsh(H - D[:, :, None] * np.eye(n))[:, -1]
        ub[s:s + chunk] = D.sum(1) + n * np.maximum(lam, 0)
    return ub


def sdp_bound(bv, x, n):
    """SDP max Re<H, X>, X psd with unit diagonal.  Returns (safe upper bound, D, X)."""
    import cvxpy as cp
    W = x[bv] * np.triu(np.ones((n, n)), 1)
    H = -0.5j * W + 0.5j * W.T
    X = cp.Variable((n, n), hermitian=True)
    con = [X >> 0, cp.real(cp.diag(X)) == 1]
    cp.Problem(cp.Maximize(cp.real(cp.trace(H @ X))), con).solve(solver="CLARABEL")
    D = np.real(np.asarray(con[1].dual_value)).ravel()
    best = min((s * D for s in (1, -1)),
               key=lambda d: d.sum() + n * max(np.linalg.eigvalsh(H - np.diag(d))[-1], 0))
    lam = np.linalg.eigvalsh(H - np.diag(best))[-1]
    return best.sum() + n * max(lam, 0), best, X.value


def sdp_cut(bvb, X, n, nv):
    iu, ju = np.triu_indices(n, 1)
    return csr_matrix((-X[iu, ju].imag, (np.zeros(len(iu), int), bvb[iu, ju])), shape=(1, nv))


def solve(n, grid, rounds=200, starts=None, tol=1e-6, seed=0, verbose=True, cap=3_000_000,
          box=60.0):
    t0 = time.time()
    lo, hi = np.array(grid[:-1], float), np.array(grid[1:], float)
    boxes, total = enumerate_boxes(n, lo, hi, cap)
    if total < 0:
        raise MemoryError("box cap")
    var, w = variables(n, list(zip(map(float, grid[:-1]), map(float, grid[1:]))))
    nv = len(w)
    bv = make_boxvar(boxes, var, n)
    starts = starts or 2 * n
    unit = (math.pi / n) ** 2
    if verbose:
        print(f"n={n} cells={len(lo)} vars={nv} boxes={total} orbits={len(boxes)}", flush=True)
    # initial cuts: the round configuration on every box
    Z = np.tile(np.exp(1j * math.pi * np.arange(n) / n), (len(boxes), 1))
    first = np.arange(len(boxes))
    if len(first) > 4000:
        first = np.random.default_rng(seed).choice(first, 4000, replace=False)
    A = cuts(bv, first, Z, n, nv)
    best = (-1, None, None)
    hist = []
    torus, sdp_rounds = None, 0
    for r in range(rounds):
        res = linprog(-w, A_ub=A, b_ub=np.ones(A.shape[0]), bounds=[(-box, box)] * nv,
                      method="highs")
        x, up = res.x, -res.fun
        # stabilise: separate at a point between the incumbent and the LP optimum
        y = x if best[1] is None else 0.5 * x + 0.5 * best[1]
        added = 0
        rowsA = [A]
        for pt in ((y, x) if best[1] is not None else (x,)):
            val, Z = oracle(bv, pt, n, starts, 300, seed + 7919 * r)
            C = max(val.max(), 1e-9)
            obj = float(w @ pt) / C
            if obj > best[0]:
                best = (obj, pt / C, Z)
            bad = np.flatnonzero(val > 1 + 1e-9)
            if len(bad) > 1500:
                bad = bad[np.argsort(-val[bad])[:1500]]
            if len(bad):
                rowsA.append(cuts(bv, bad, Z, n, nv))
                added += len(bad)
        hist.append((up * unit, best[0] * unit))
        if verbose and (r % 5 == 0 or r < 3):
            print(f"  r{r:3d} rows={A.shape[0]:6d} upper {up*unit:.6f} lower {best[0]*unit:.6f}"
                  f"  +{added}  {time.time()-t0:.0f}s", flush=True)
        if up - best[0] < tol * up or not added:
            # angles are settled: separate over the SDP on boxes where H <= D fails
            val, Z = oracle(bv, x, n, 2 * starts, 2000, seed + 13 * r)
            ub = dual_bounds(bv, x, Z, n)
            loose = np.flatnonzero(ub > 1 + 10 * tol)
            loose = loose[np.argsort(-ub[loose])[:60]]
            new = []
            for b in loose:
                u, _, X = sdp_bound(bv[b], x, n)
                if u > 1 + 3 * tol:
                    new.append(sdp_cut(bv[b], X, n, nv))
            if torus is None:
                torus = (up * unit, best[0] * unit)
            if not new or sdp_rounds >= 60:
                break
            sdp_rounds += 1
            rowsA += new
            best = (-1, None, None)  # the incumbent may violate the SDP cuts
        # drop slack rows to keep the LP small
        if A.shape[0] > 12000:
            keep = np.flatnonzero(res.slack < 0.1)
            rowsA[0] = A[keep]
        A = vstack(rowsA).tocsr()
    x = best[1]
    # certificate
    val, Z = oracle(bv, x, n, 3 * starts, 2000, seed + 1)
    ub = dual_bounds(bv, x, Z, n)
    loose = np.flatnonzero(ub > 1 + 1e-7)
    if len(loose) <= 3000:
        for b in loose:
            ub[b] = min(ub[b], sdp_bound(bv[b], x, n)[0])
    C = max(1.0, ub.max())
    out = dict(n=n, grid=[str(Fraction(g)) for g in grid], variables=nv, boxes=int(total),
               orbits=len(boxes), rounds=r + 1, torus_upper=torus[0] if torus else None,
               torus_found=torus[1] if torus else None, sdp_rounds=sdp_rounds,
               upper=up * unit, lower=float(w @ x) * unit,
               certified=float(w @ x) * unit / C, C_sup=float(val.max()), C_sdp=float(ub.max()),
               loose=len(loose), seconds=round(time.time() - t0, 1),
               weight_max=float(np.abs(x).max()), weight_min=float(x.min()), history=hist)
    if verbose:
        print(f"  torus sup {out['torus_upper']}")
        print(f"  => LP upper {out['upper']:.6f}  found {out['lower']:.6f}  SDP-certified "
              f"{out['certified']:.6f}  (loose {len(loose)})  wmin {x.min():.2f} "
              f"wmax {x.max():.2f} {out['seconds']}s", flush=True)
    return out, x / C, var, w


def uniform(n, mesh):
    m = Fraction(mesh).limit_denominator(100)
    half = Fraction(n, 2)
    k = int(half / m)
    pts = sorted({j * m for j in range(-k, k + 1)} | {-half, half})
    return pts


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("--mesh", default="1")
    ap.add_argument("--rounds", type=int, default=200)
    ap.add_argument("--tol", type=float, default=1e-6)
    ap.add_argument("--save", action="store_true")
    a = ap.parse_args()
    out, x, var, w = solve(a.n, uniform(a.n, a.mesh), a.rounds, tol=a.tol)
    if a.save:
        OUT.mkdir(parents=True, exist_ok=True)
        tag = f"torus_n{a.n}_m{Fraction(a.mesh).limit_denominator(100)}".replace("/", "-")
        (OUT / f"{tag}.json").write_text(json.dumps({**out, "table": [
            [k, i, j, float(x[var[k, i, j]])] for k, i, j in np.argwhere(var >= 0).tolist()]}))


if __name__ == "__main__":
    main()
