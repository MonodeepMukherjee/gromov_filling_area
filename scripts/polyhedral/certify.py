#!/usr/bin/env python3
"""Integer certificates for the cube bound: weights W and one diagonal D per word class.

Weights are rounded to multiples of 2^-20.  For every class of admissible words the inequality
    sum_{i<j} W_{j-i}(c_i, c_j) det(v_i, v_j) <= (1/2) sum_i D_i |v_i|^2      (all v_i in R^2)
is certified by a positive diagonal D.  With A_ij = W_{j-i}(c_i, c_j) (antisymmetric) the left side
is x^T A y, so it is enough that the real symmetric matrix  S = diag(D) - A diag(1/D) A^T  is
positive semidefinite.  The largest (1/2) sum D_i is the constant C of the certificate:
    Area(M) >= (pi/n)^2 * objective / C      for oriented fillings M of any genus.

    python3 scripts/memguard.py --max-gb 3 -- python3 scripts/polyhedral/certify.py FILE.json

`cube_verify.py` checks the result without using any of this code.
"""
from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path

import numpy as np

from cube_core import ascend, round_start, variables, words

SCALE = 1 << 20  # units of the weights


def dual(n, c, W, Y):
    """Diagonals d_i = |sum_j H_ij z_j| at the point Y, and the shift that makes them feasible."""
    iu, ju = np.triu_indices(n, 1)
    D, shift = np.empty((len(c), n)), np.empty(len(c))
    for s in range(0, len(c), 2000):
        q = c[s:s + 2000]
        A = np.zeros((len(q), n, n))
        A[:, iu, ju] = W[ju - iu, q[:, iu], q[:, ju]]
        A -= A.transpose(0, 2, 1)
        z = Y[s:s + 2000, ..., 0] + 1j * Y[s:s + 2000, ..., 1]
        h = np.einsum("bij,bjr->bir", -1j * A, z)  # sum_{i<j} A_ij Im(conj z_i z_j) = z* (-iA) z / 2
        d = np.einsum("bir,bir->bi", h, z.conj()).real
        low = np.linalg.eigvalsh(1j * A + d[:, :, None] * np.eye(n))[:, 0]
        shift[s:s + 2000] = np.maximum(-low, 0)
        D[s:s + 2000] = d + shift[s:s + 2000, None]
    return D, shift


def diagonals(n, lev, W, rounds=5, sweeps=200, eps=3e-6, verbose=True):
    """Dual diagonals with half trace close to the maximum of each word.

    `low`, the largest local maximum seen, is a lower bound for the constant C.  Only words whose
    diagonal still costs more than that are iterated further, from the old point and a new one."""
    m, B = len(lev), W.shape[1]
    var = np.arange(n * B * B, dtype=np.int32).reshape(n, B, B)
    Y = round_start(m, n, 2, 0.3, 1)
    D, cost = np.zeros((m, n)), np.full(m, np.inf)
    hot, low = np.arange(m), 0.0
    for r in range(rounds):
        for fresh in (False, True)[: 1 + (r > 0)]:
            y = round_start(len(hot), n, 2, 0.3 + 0.2 * r, 100 + r) if fresh else Y[hot]
            low = max(low, ascend(lev, hot, var, W.ravel(), y, sweeps, 1e-14).max())
            d, _ = dual(n, lev[hot], W, y)
            t = d.sum(1) / 2
            good = t < cost[hot]
            D[hot[good]], cost[hot[good]], Y[hot[good]] = d[good], t[good], y[good]
        if verbose:
            print(f"  round {r}: {len(hot)} words, {sweeps} sweeps, largest value {low:.9f}, "
                  f"largest cost {cost.max():.9f}", flush=True)
        hot = np.flatnonzero(cost > low * (1 + eps))
        if len(hot) == 0:
            break
        sweeps = min(4 * sweeps, 12000)
    for q in hot[:50]:  # degenerate words, where the ascent stalls
        d = interior(n, lev[q], W)
        if d.sum() / 2 < cost[q]:
            D[q], cost[q] = d, d.sum() / 2
    if verbose and len(hot):
        print(f"  {len(hot)} words by interior point, largest cost {cost.max():.9f}")
    return low, D


def interior(n, c, W):
    """The least (1/2) sum d with diag(d) + i A >= 0, by an interior point solver."""
    import cvxpy as cp
    A = np.zeros((n, n))
    iu, ju = np.triu_indices(n, 1)
    A[iu, ju] = W[ju - iu, c[iu], c[ju]]
    A -= A.T
    d = cp.Variable(n)
    M = cp.bmat([[cp.diag(d), -A], [A, cp.diag(d)]])
    cp.Problem(cp.Minimize(cp.sum(d) / 2), [(M + M.T) / 2 >> 0]).solve(solver=cp.CLARABEL)
    d = np.array(d.value)
    low = np.linalg.eigvalsh(np.diag(d) + 1j * A)[0]
    return d + max(-low, 0) + 1e-12


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("file", type=Path)
    ap.add_argument("--slack", type=float, default=2e-5, help="relative room left for rounding")
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    t0 = time.time()
    sol = json.loads(a.file.read_text())
    n, g = sol["n"], np.array(sol["walls2"])
    B = len(g) - 1
    W = np.zeros((n, B, B))
    for k, i, j, w in sol["table"]:
        W[k, i, j] = w
    WI = np.round(W * SCALE).astype(np.int64)
    lev, size = words(n, g)
    _, obj16 = variables(n, g)
    var, _ = variables(n, g)
    x = np.zeros(len(obj16), np.int64)
    x[var[var >= 0]] = WI[var >= 0]
    objective16 = int(sum(int(o) * int(w) for o, w in zip(obj16, x)))  # exact, units 2^-20 / 16
    print(f"n={n}: {len(lev)} classes")
    low, D = diagonals(n, lev, WI / SCALE)
    tr = D.sum(1) / 2
    cap = tr.max() * (1 + a.slack)
    DI = np.ceil((D + (2 * (cap - tr) / n)[:, None] * 0.9) * SCALE).astype(np.int64)
    C2 = int(DI.sum(1).max())  # 2 C in units 2^-20
    bound = (math.pi / n) ** 2 * objective16 / 16 / (C2 / 2)
    print(f"certificate constant C = {C2 / 2 / SCALE:.9f}, area bound {bound:.6f}, "
          f"{bound / 2 / math.pi:.4%} of 2 pi, {time.time() - t0:.1f} s")
    out = a.out or a.file.with_name(a.file.stem + "_certificate.npz")
    np.savez_compressed(out, n=n, walls2=g, weights=WI.astype(np.int32), words=lev.astype(np.int8),
                        diagonals=DI.astype(np.int32), objective16=objective16, twoC=C2)
    print(out, f"{out.stat().st_size / 1e6:.2f} MB")


if __name__ == "__main__":
    main()
