#!/usr/bin/env python3
"""Independent check of a cube certificate (.npz of certify.py).  Shares no code with the solver.

    python3 scripts/polyhedral/cube_verify.py results/polyhedral/cube_n19_b7.npz

What is checked, for the stored integer weights W (units 2^-20), words and diagonals D:
 1. symmetry  W_k(a,b) = W_k(b,a) = W_k(a',b') = W_{n-k}(b,a')  with a' = B-1-a;
 2. completeness: all words of cells that meet the cube are enumerated by propagating the exact
    zone of (u_0, u_i), and each has an image under the 4n symmetries in the stored list;
 3. positivity of  diag(D) + i A  for every stored word, by a floating-point Cholesky
    factorisation of the matrix minus c I.  The entries are integers below 2^53 and c = 10^-9
    trace, about 10^5 times what Rump's criterion (BIT 46, 2006) asks for, so success is a proof;
 4. the objective, as an exact line integral of a primitive along the rim (the solver uses areas);
 5. the final bound (pi/n)^2 objective / C, rounded down.
"""
from __future__ import annotations

import argparse
import sys
import time
from fractions import Fraction
from pathlib import Path

import numba as nb
import numpy as np

PI_LOW = Fraction(314159265358979, 10 ** 14)  # below pi


@nb.njit(cache=True)
def least_image(c, n, B, out):
    """Lexicographically least of the 4n images of the word c."""
    for i in range(n):
        out[i] = c[i]
    for sgn in (1, -1):
        for r in range(2 * n):
            better = 0
            for i in range(n):
                q = (r + sgn * i) % (2 * n)
                x = c[q] if q < n else B - 1 - c[q - n]
                if better == 0:
                    if x > out[i]:
                        better = -1
                        break
                    if x < out[i]:
                        better = 1
                if better == 1:
                    out[i] = x


@nb.njit(cache=True)
def keys(c, n, B):
    a, b = 0, 0
    for i in range(n // 2):
        a = a * B + c[i]
    for i in range(n // 2, n):
        b = b * B + c[i]
    return a, b


@nb.njit(cache=True)
def member(a, b, ka, kb):
    lo, hi = 0, len(ka)
    while lo < hi:
        mid = (lo + hi) // 2
        if ka[mid] < a or (ka[mid] == a and kb[mid] < b):
            lo = mid + 1
        else:
            hi = mid
    return lo if lo < len(ka) and ka[lo] == a and kb[lo] == b else -1


@nb.njit(cache=True)
def search(n, L, R, first, second, ka, kb, hits):
    """All words starting with (first, second).  L, R are the cell ends times 2 (integers).
    The state after letter i is the zone of (x, y) = (u_0, u_i): x in (x0, x1), y in (y0, y1),
    y - x in (d0, d1), kept tight.  Returns (number of words, number not in the list)."""
    B = len(L)
    X0, X1 = np.empty(n, np.int64), np.empty(n, np.int64)
    Y0, Y1 = np.empty(n, np.int64), np.empty(n, np.int64)
    D0, D1 = np.empty(n, np.int64), np.empty(n, np.int64)
    c, im = np.empty(n, np.int64), np.empty(n, np.int64)
    c[0] = first
    X0[0] = Y0[0] = L[first]
    X1[0] = Y1[0] = R[first]
    D0[0] = D1[0] = 0
    total = miss = 0
    d, c[1] = 1, second - 1
    while d >= 1:
        c[d] += 1
        if c[d] == B or (d == 1 and c[1] > second):
            d -= 1
            continue
        a = c[d]
        # y' = y + e with |e| < 1 (2 in doubled units), y' in cell a
        y0, y1 = max(Y0[d - 1] - 2, L[a]), min(Y1[d - 1] + 2, R[a])
        d0, d1 = D0[d - 1] - 2, D1[d - 1] + 2
        x0, x1 = X0[d - 1], X1[d - 1]
        d0, d1 = max(d0, y0 - x1), min(d1, y1 - x0)
        y0, y1 = max(y0, x0 + d0), min(y1, x1 + d1)
        x0, x1 = max(x0, y0 - d1), min(x1, y1 - d0)
        if y0 >= y1 or x0 >= x1 or d0 >= d1:
            continue
        if d < n - 1:
            X0[d], X1[d], Y0[d], Y1[d], D0[d], D1[d] = x0, x1, y0, y1, d0, d1
            d += 1
            c[d] = -1
            continue
        # closing condition: s = x + y in (-2, 2) (doubled) on the zone
        if x0 + y0 >= 2 or x1 + y1 <= -2:
            continue
        # 2x = s - (y - x), 2y = s + (y - x)
        if max(2 * x0, -2 - d1) >= min(2 * x1, 2 - d0) or \
                max(2 * y0, -2 + d0) >= min(2 * y1, 2 + d1):
            continue
        total += 1
        least_image(c, n, B, im)
        p = member(*keys(im, n, B), ka, kb)
        if p < 0:
            miss += 1
        else:
            hits[p] += 1
    return total, miss


@nb.njit(cache=True, parallel=True)
def search_all(n, L, R, ka, kb):
    B = len(L)
    tot, miss = np.zeros(B * B, np.int64), np.zeros(B * B, np.int64)
    hits = np.zeros((B * B, len(ka)), np.int32)
    for q in nb.prange(B * B):
        tot[q], miss[q] = search(n, L, R, q // B, q % B, ka, kb, hits[q])
    out = np.zeros(len(ka), np.int64)
    for q in range(B * B):
        out += hits[q]
    return tot.sum(), miss.sum(), out


def objective(n, walls2, W) -> Fraction:
    """Circulation of sum_{i<j} sum_{a,b} W_{j-i}(a,b) ramp_a(u_i) d ramp_b(u_j) along the rim."""
    m = np.arange(4 * n + 1)  # rim parameter in half steps
    L, R = walls2[:-1], walls2[1:]

    def ramps(i):  # doubled ramps of the doubled function 2 u_i, all integers
        q = (m - 2 * i) % (4 * n)
        u2 = np.minimum(q, 4 * n - q) - n
        return np.clip(u2[:, None] - L, 0, R - L)

    r = [ramps(i) for i in range(n)]
    total = 0
    for i in range(n):
        for j in range(i + 1, n):
            P = (r[i][1:] + r[i][:-1]).T @ np.diff(r[j], axis=0)  # (2a + 2a')(2b' - 2b) = 8 * area
            total += int((P * W[j - i].astype(np.int64)).sum())
    return Fraction(total, 8)


def verify(path, exact_sample=200, verbose=True):
    t0 = time.time()
    z = np.load(path)
    n, g = int(z["n"]), z["walls2"].astype(np.int64)
    W, words, D = z["weights"].astype(np.int64), z["words"].astype(np.int64), z["diagonals"]
    D = D.astype(np.int64)
    B = len(g) - 1
    assert g[0] == -n and g[-1] == n and (np.diff(g) > 0).all() and (g == -g[::-1]).all()
    # 1. symmetry
    flip = np.arange(B)[::-1]
    for k in range(1, n):
        assert (W[k] == W[k].T).all() and (W[k] == W[k][flip][:, flip]).all()
        assert (W[n - k] == W[k][flip].T).all()  # W_{n-k}(b, a') = W_k(a, b)
    # 2. completeness
    im = np.empty(n, np.int64)
    K = np.empty((len(words), 2), np.int64)
    for q, c in enumerate(words):
        least_image(c, n, B, im)
        K[q] = keys(im, n, B)
    order = np.lexsort((K[:, 1], K[:, 0]))
    K = K[order]
    assert (np.diff(K, axis=0) != 0).any(1).all(), "repeated class"
    total, miss, hits = search_all(n, g[:-1].copy(), g[1:].copy(), K[:, 0].copy(), K[:, 1].copy())
    assert miss == 0 and (hits > 0).all(), (total, miss)
    # 3. positivity
    iu, ju = np.triu_indices(n, 1)
    assert (D > 0).all() and D.max() < 2 ** 40 and abs(W).max() < 2 ** 40
    for s in range(0, len(words), 4000):
        c = words[s:s + 4000]
        M = np.zeros((len(c), n, n), complex)
        M[:, iu, ju] = 1j * W[ju - iu, c[:, iu], c[:, ju]]
        M = M + M.conj().transpose(0, 2, 1)
        d = D[s:s + 4000]
        M[:, range(n), range(n)] = d - 1e-9 * d.sum(1)[:, None]
        np.linalg.cholesky(M)  # raises LinAlgError if a pivot fails
    # the same in exact rational arithmetic on a sample
    rng = np.random.default_rng(0)
    worst = np.argsort(-D.sum(1))[: exact_sample // 4]
    for q in np.union1d(worst, rng.choice(len(words), min(exact_sample, len(words)), False)):
        assert exact_positive(n, W, words[q], D[q]), words[q]
    # 4., 5.
    obj = objective(n, g, W)
    C = Fraction(int(D.sum(1).max()), 2)
    bound = PI_LOW ** 2 / n ** 2 * obj / C
    low = Fraction(int(bound * 10 ** 6), 10 ** 6)
    if verbose:
        print(f"{Path(path).name}: n = {n}, {total} words in {len(words)} classes, all certified; "
              f"C = {float(C) / 2 ** 20:.9f}; area >= {float(low):.6f} ({time.time() - t0:.1f} s)")
    return dict(n=n, words=int(total), classes=len(words), C=float(C) / 2 ** 20,
                objective=float(obj) / 2 ** 20, bound=float(low))


def exact_positive(n, W, c, D) -> bool:
    """Exact LDL* of diag(D) + iA over the Gaussian rationals (pairs of fractions)."""
    M = [[(Fraction(int(D[i])), Fraction(0)) if i == j else
          (Fraction(0), Fraction(int(W[j - i, c[i], c[j]] if i < j else -W[i - j, c[j], c[i]])))
          for j in range(n)] for i in range(n)]
    for p in range(n):
        d = M[p][p][0]
        if d <= 0:
            return False
        for i in range(p + 1, n):
            a, b = M[i][p]
            if a == 0 and b == 0:
                continue
            a, b = a / d, b / d
            for j in range(i, n):
                x, y = M[p][j]
                M[i][j] = (M[i][j][0] - (a * x - b * y), M[i][j][1] - (a * y + b * x))
                M[j][i] = (M[i][j][0], -M[i][j][1])
    return True


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("files", nargs="+", type=Path)
    for f in ap.parse_args().files:
        verify(f)
    sys.exit(0)
