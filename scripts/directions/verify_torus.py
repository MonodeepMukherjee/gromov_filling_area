#!/usr/bin/env python3
"""Independent check of a torus calibration (shares no code with torus_calibration.py).

1. The weights are rebuilt from the stored table {(k, a, b): W} rounded to multiples of 2^-30.
2. Every grid box meeting E_n is enumerated (no symmetry reduction).
3. For each box a dyadic diagonal D is produced, and  D + eta - H >= 0  is proved by a
   floating-point Cholesky factorisation of  D + eta/2 - H: success gives positivity of a
   matrix within ~ (2n+2) 2^-53 * trace < eta/2 = 5e-10 of it (Demmel / Rump).
4. The objective uses exact rational areas (cells split into 4 triangles by the diagonals).
Result: Area(M) >= (pi/n)^2 * objective / max_box (tr D + n eta), rounded down.
5. Sanity: on the round hemisphere the pulled-back form has density <= 1 and the right integral.

    python3 scripts/directions/verify_torus.py results/directions/torus_n5_m1-2.json
"""
import itertools
import json
import math
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import repeat
from pathlib import Path

import numpy as np

ETA = 1e-9


def load(path):
    d = json.load(open(path))
    n, g = d["n"], [F(x) for x in d["grid"]]
    N = len(g) - 1
    W = np.zeros((n, N, N))
    for k, a, b, v in d["table"]:
        W[k, a, b] = round(v * 2**30) / 2**30
    return d, n, g, W


def objective(n, g, W):
    """sum_k (n-k) int_{R_k} W_k, exactly; the lines |s-t|=k, |s+t|=n-k must run along diagonals."""
    m = min(b - a for a, b in zip(g, g[1:]))
    assert (F(1) / m).denominator == 1 and all(x / m == int(x / m) for x in g)
    cell = [i for i in range(len(g) - 1) for _ in range(int((g[i + 1] - g[i]) / m))]
    N = len(cell)  # fine cells of size m; cell[] is the grid cell containing each
    tot = F(0)
    for k in range(1, n):
        for a, b in itertools.product(range(N), repeat=2):
            cs, ct = g[0] + a * m + m / 2, g[0] + b * m + m / 2
            inside = sum(abs(cs + ds - ct - dt) < k and abs(cs + ds + ct + dt) < n - k
                         for ds, dt in ((m / 3, 0), (-m / 3, 0), (0, m / 3), (0, -m / 3)))
            if inside:
                tot += (n - k) * F(inside, 4) * m * m * F(float(W[k, cell[a], cell[b]]))
    return tot


def all_boxes(n, g):
    """Breadth-first enumeration of boxes with interior points of E_n."""
    lo, hi = np.array([float(x) for x in g[:-1]]), np.array([float(x) for x in g[1:]])
    N = len(lo)
    cur = np.arange(N)[:, None]
    for d in range(1, n):
        P = np.repeat(cur, N, 0)
        c = np.tile(np.arange(N), len(cur))
        ok = np.ones(len(c), bool)
        for i in range(d):
            k, b = d - i, P[:, i]
            ok &= (lo[c] - hi[b] < k) & (lo[b] - hi[c] < k)
            ok &= (lo[c] + lo[b] < n - k) & (-hi[c] - hi[b] < n - k)
        cur = np.column_stack([P[ok], c[ok]])
    return cur


def coverage_test(n, g, boxes, rng, m=20000):
    """Random points of E_n must lie in listed boxes."""
    N = len(g) - 1
    code = set(map(bytes, boxes.astype(np.int16)))
    # random +-1-Lipschitz antiperiodic sequences: u_i = (sum of steps with signs)/2
    st = rng.uniform(-1, 1, (m, n)) * rng.uniform(0, 1, (m, 1)) ** .3
    pre = np.cumsum(np.column_stack([np.zeros(m), st]), 1)
    u = pre[:, :n] - pre[:, n:] / 2
    c = np.searchsorted(np.array([float(x) for x in g]), u) - 1
    assert (c >= 0).all() and (c < N).all()
    return all(bytes(r) in code for r in c.astype(np.int16))


def hermitian(n, W, B):
    H = np.zeros((len(B), n, n), complex)
    for i in range(n):
        for j in range(i + 1, n):
            w = W[j - i][B[:, i], B[:, j]]
            H[:, i, j], H[:, j, i] = -0.5j * w, 0.5j * w
    return H


def ascent(H, rng, starts=4, sweeps=120):
    m, n, _ = H.shape
    best, Z = np.full(m, -1.0), np.empty((m, n), complex)
    for s in range(starts):
        z = np.exp(1j * (np.pi * np.arange(n) / n * (2 * s + 1) if s < 2 else
                         rng.uniform(0, 2 * np.pi, (m, n)))) * np.ones((m, 1))
        for _ in range(sweeps):
            old = z.copy()
            for i in range(n):
                h = np.einsum("bj,bj->b", H[:, i], z)
                r = np.abs(h)
                z[:, i] = np.where(r > 1e-13, h / np.where(r > 1e-13, r, 1), z[:, i])
            if np.abs(z - old).max() < 1e-8:
                break
        v = np.einsum("bi,bij,bj->b", z.conj(), H, z).real
        up = v > best
        best[up], Z[up] = v[up], z[up]
    return best, Z


def certify(n, W, B):
    """Per-box upper bound of V over all angles, proved by Cholesky."""
    rng = np.random.default_rng(1)
    H = hermitian(n, W, B)
    v, Z = ascent(H, rng)
    D = np.einsum("bi,bij,bj->bi", Z.conj(), H, Z).real
    lam = np.linalg.eigvalsh(H - D[:, :, None] * np.eye(n))[:, -1]
    D += np.maximum(lam, 0)[:, None]
    hard = np.flatnonzero(D.sum(1) > 1 - 1e-4)  # only these can decide the maximum
    if len(hard):
        v[hard], Z = ascent(H[hard], rng, 2 * n, 1500)
        E = np.einsum("bi,bij,bj->bi", Z.conj(), H[hard], Z).real
        E += np.maximum(np.linalg.eigvalsh(H[hard] - E[:, :, None] * np.eye(n))[:, -1],
                        0)[:, None]
        better = E.sum(1) < D[hard].sum(1)
        D[hard[better]] = E[better]
    for b in np.flatnonzero(D.sum(1) > 1 + 1e-7):
        D[b] = sdp_diag(H[b], D[b])
    D = np.round(D * 2**40) / 2**40
    np.linalg.cholesky(D[:, :, None] * np.eye(n) + ETA / 2 * np.eye(n) - H)  # raises if not psd
    return v, D.sum(1) + n * ETA


def sdp_diag(H, D0):
    import cvxpy as cp
    n = len(H)
    X = cp.Variable((n, n), hermitian=True)
    con = [X >> 0, cp.real(cp.diag(X)) == 1]
    cp.Problem(cp.Maximize(cp.real(cp.trace(H @ X))), con).solve(solver="CLARABEL")
    y = np.real(np.asarray(con[1].dual_value)).ravel()
    out = D0
    for d in (y, -y):
        d = d + max(np.linalg.eigvalsh(H - np.diag(d))[-1], 0)
        if d.sum() < out.sum():
            out = d
    return out


def hemisphere_density(n, g, W, P):
    """Density of the pulled-back form at unit vectors P (z >= 0), using exact gradients."""
    a = np.pi * np.arange(n) / n
    p = np.column_stack([np.cos(a), np.sin(a), 0 * a])
    c = np.clip(P @ p.T, -1, 1)
    u = n / np.pi * (np.arccos(c) - np.pi / 2)
    G = -(p[None] - c[:, :, None] * P[:, None]) / np.sqrt(1 - c**2 + 1e-300)[:, :, None]
    cell = np.clip(np.searchsorted([float(x) for x in g], u) - 1, 0, len(g) - 2)
    dens = np.zeros(len(P))
    for i in range(n):
        for j in range(i + 1, n):
            cr = np.einsum("ij,ij->i", np.cross(G[:, i], G[:, j]), P)
            dens += W[j - i][cell[:, i], cell[:, j]] * cr
    return dens


def hemisphere_points(M):
    z = (np.arange(M) + .5) / M
    t = np.pi * (1 + 5**.5) * np.arange(M)
    r = np.sqrt(1 - z**2)
    return np.column_stack([r * np.cos(t), r * np.sin(t), z])


def verify(path):
    rng = np.random.default_rng(0)
    d, n, g, W = load(path)
    B = all_boxes(n, g)
    assert coverage_test(n, g, B, rng), "a point of E_n is not covered"
    vmax = cmax = 0.0
    parts = [B[s:s + 2000] for s in range(0, len(B), 2000)]
    with ProcessPoolExecutor(2) as ex:
        for v, c in ex.map(certify, repeat(n), repeat(W), parts):
            assert np.isfinite(c).all()
            vmax, cmax = max(vmax, v.max()), max(cmax, c.max())
    obj = float(objective(n, g, W))
    value = (math.pi / n) ** 2 * obj / cmax * (1 - 1e-12)
    dens = hemisphere_density(n, g, W, hemisphere_points(400_000))
    integral = 2 * math.pi * dens.mean()
    stokes = (math.pi / n) ** 2 * obj
    assert dens.max() <= cmax + 1e-9 and abs(integral - stokes) < 2e-3, (integral, stokes)
    return dict(file=path.split("/")[-1], n=n, mesh=str(g[len(g) // 2 + 1] - g[len(g) // 2]), boxes=len(B),
                sup_found=vmax, sup_proved=cmax, bound=math.floor(value * 1e5) / 1e5,
                share=value / (2 * math.pi), hemisphere_integral=integral, stokes=stokes,
                hemisphere_max_density=float(dens.max()))


if __name__ == "__main__":
    out = Path(__file__).resolve().parents[2] / "results" / "directions" / "verified.json"
    for q in sys.argv[1:]:
        row = verify(q)
        print(json.dumps(row), flush=True)
        old = json.loads(out.read_text()) if out.exists() else []
        rows = [r for r in old if r["file"] != row["file"]] + [row]
        out.write_text(json.dumps(sorted(rows, key=lambda r: (r["n"], r["mesh"])), indent=1))
