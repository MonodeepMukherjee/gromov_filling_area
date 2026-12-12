"""Finite-pair distance-function calibration bound for the filling area problem.

Setup.  M fills S^1 = R/2piZ isometrically.  For boundary points p_1..p_N let
f_i = d_M(., p_i).  Each f_i is 1-Lipschitz, so |df_i| <= 1 a.e.  For any
antisymmetric weights w, the 2-form  omega = sum_{i<j} w_ij df_i ^ df_j  has
pointwise size  |omega| <= C(w) * dA, where

    C(w) = sup_{theta in (S^1)^N} | sum_{i<j} w_ij sin(theta_j - theta_i) |

(multilinear in the covectors, so the sup over the unit ball is attained on unit
vectors).  By Stokes, int_M df_i ^ df_j = oint_{dM} f_i df_j =: A_ij, and on the
boundary f_i(x) = d_{S^1}(x, p_i) is known exactly.  Hence, for every w,

    Area(M) >= (sum_{i<j} w_ij A_ij) / C(w).

This uses no topology of M (genus, orientability handled by working with |omega|
and a double cover if needed), which is why it is genus-blind.

We restrict to rotation-invariant (circulant) weights for equally spaced p_i,
and maximise by a cutting-plane LP: maximise sum w A subject to
|sum w sin(.)| <= 1 at a growing set of angle configurations found by local
ascent.  CAVEAT: C(w) is estimated from below by multistart search, so the
printed ratio is an UPPER estimate of what this w certifies until C(w) is
certified (e.g. by interval branch-and-bound).  Not a proof.

Ceiling (rigorous).  A(s) = oint f_0 df_s = (16/pi) sum_{k odd} sin(ks)/k^3, so
sum w_ij A_ij = (16/pi) sum_{k odd} V_k / k^3, where V_k is the form's value at the
configuration theta_i = k p_i, and |V_k| <= C(w).  Hence NO choice of points or
weights beats 14 zeta(3)/pi = (16/pi) sum_{k odd} k^-3 ~ 5.35677.  For N equally
spaced points V_k is N-periodic and odd in k, giving the sharper
B_N = (16/pi) sum_{k odd} sgn(sin(2 pi k/N)) / k^3, which the LP attains.

Usage:  python3 scripts/antipodal_pair_bound.py --N 4 8 12 16
"""

import argparse

import numpy as np
from scipy.optimize import linprog, minimize

TWO_PI = 2 * np.pi


def circ_dist(x, p):
    d = np.abs((x - p) % TWO_PI)
    return np.minimum(d, TWO_PI - d)


def boundary_areas(N, refine=8):
    """A[d] = oint f_0 df_d for p_k = 2 pi k / N (exact: f piecewise linear, kinks on grid)."""
    pts = TWO_PI * np.arange(N) / N
    x = np.linspace(0, TWO_PI, 2 * N * refine + 1)
    f0 = circ_dist(x, pts[0])
    A = np.zeros(N)
    for d in range(N):
        fd = circ_dist(x, pts[d])
        A[d] = np.sum(0.5 * (f0[1:] + f0[:-1]) * np.diff(fd))
    return A


def form_value(c, theta):
    """sum_i sum_{d=1}^{N-1} c_d sin(theta_{i+d} - theta_i) and its gradient."""
    N = len(theta)
    val, grad = 0.0, np.zeros(N)
    for d in range(1, N):
        if c[d] == 0:
            continue
        diff = np.roll(theta, -d) - theta
        val += c[d] * np.sin(diff).sum()
        cs = c[d] * np.cos(diff)
        grad += -cs + np.roll(cs, d)
    return val, grad


def comass(c, N, starts=200, rng=None):
    rng = rng or np.random.default_rng(0)
    best, arg = 0.0, None
    for _ in range(starts):
        for s in (1, -1):
            r = minimize(lambda t: tuple(-s * v for v in form_value(c, t)),
                         rng.uniform(0, TWO_PI, N), jac=True, method="BFGS")
            if -r.fun > best:
                best, arg = -r.fun, r.x
    return best, arg


def features(theta):
    """Row vector g_d(theta) = sum_i sin(theta_{i+d} - theta_i), so value = g . c."""
    N = len(theta)
    return np.array([np.sin(np.roll(theta, -d) - theta).sum() for d in range(N)])


def optimise(N, iters=40, seed=0):
    rng = np.random.default_rng(seed)
    A = boundary_areas(N)
    obj = N * A  # sum over i of A_{i,i+d}, by rotation invariance
    cuts = [features(rng.uniform(0, TWO_PI, N)) for _ in range(4 * N)]
    c = np.zeros(N)
    for _ in range(iters):
        G = np.array(cuts)
        G[:, 0] = 0
        res = linprog(-obj, A_ub=np.vstack([G, -G]), b_ub=np.ones(2 * len(G)),
                      bounds=[(0, 0)] + [(-50, 50)] * (N - 1), method="highs")
        c = res.x
        C, arg = comass(c, N, starts=30, rng=rng)
        if C <= 1 + 1e-7:
            break
        cuts.append(features(arg))
    C, _ = comass(c, N, starts=200, rng=rng)
    return obj @ c / C, C, c


def mode_ceiling(N, terms=200000):
    """B_N: the largest value any weights on N equally spaced points can certify."""
    k = np.arange(1, 2 * terms, 2).astype(float)
    sg = np.sign(np.round(np.sin(2 * np.pi * k / N), 12))
    return 16 / np.pi * np.sum(sg / k**3)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, nargs="+", default=[2, 4, 6, 8, 12])
    args = ap.parse_args()
    print(f"single pair (p, -p) coarea bound pi^2/2 = {np.pi**2 / 2:.5f}")
    print(f"ceiling of this method 14 zeta(3)/pi = {14 * 1.2020569031595942 / np.pi:.5f}")
    print(f"target 2*pi = {TWO_PI:.5f}")
    for N in args.N:
        if N < 3:  # df_p ^ df_{-p} integrates to 0 by symmetry: no 2-form to use
            print(f"N={N:3d}  skipped (needs N >= 3)")
            continue
        bound, C, _ = optimise(N)
        print(f"N={N:3d}  estimated bound {bound:.5f}  ({bound / TWO_PI:6.2%} of 2pi)"
              f"  comass est {C:.5f}  ceiling B_N {mode_ceiling(N):.5f}")


if __name__ == "__main__":
    main()
