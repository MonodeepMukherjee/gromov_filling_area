#!/usr/bin/env python3
"""Loewner / branched-torus numerics for the filling area conjecture (Phase 3).

Setup.  A filling M of the circle S^1_{2pi} without boundary shortcuts is a conformal disk.
Double it to a sphere and take the 2-sheeted cover branched at boundary points
p1..p4 (cyclic order, metric arcs a1..a4, sum 2pi).  The equator has a real structure
with real points, so the torus is RECTANGULAR: lattice a x b with
    rho = b / a = K(1 - lam) / K(lam),
    lam = (z1 - z2)(z3 - z4) / ((z1 - z3)(z2 - z4)),
where z_i are the CONFORMAL boundary positions (z = e^{i phi(p)}), phi the boundary
correspondence of the uniformization.  Loops homologous to the lift of arc 1 separate
{p1,p2} | {p3,p4}, cross arcs 2 and 4, so have length >= L1 = 2 min(a1, a3);
similarly L2 = 2 min(a2, a4).  Conformal averaging (BranchedTorus.conformal_loewner
applied to each rectangle side) gives
    4 Area(M) >= max(L1^2 * rho, L2^2 / rho).            (*)
Questions answered here:
  Q1. Hexagonal (sqrt3/2) vs rectangular bound for equally spaced points.
  Q2. For the hemisphere (phi = id) what is sup over quadruples of (*)?
  Q3. Universal bound of the method: min over boundary correspondences phi of
      sup over quadruples of (*).  Any phi is realized by some conformal disk, but
      (*) uses only the metric on S^1, so this is the best this method can give.
CPU-light: one process, vectorized NumPy, quadruple grid processed in blocks.
"""
import argparse
import itertools
import json
import math
import time

import numpy as np
from scipy.optimize import minimize
from scipy.special import ellipk

TWO_PI = 2 * math.pi


def quadruples(n):
    idx = np.array(list(itertools.combinations(range(n), 4)), dtype=np.int32)
    return idx


def bound_quarter(theta, phi_vals, idx, block=20000):
    """sup over quadruples of max(L1^2 rho, L2^2/rho)/4 (lower bound for Area(M))."""
    best, arg = -1.0, None
    for s in range(0, len(idx), block):
        q = idx[s:s + block]
        t = theta[q]
        a = np.diff(np.concatenate([t, t[:, :1] + TWO_PI], axis=1), axis=1)
        L1 = 2 * np.minimum(a[:, 0], a[:, 2])
        L2 = 2 * np.minimum(a[:, 1], a[:, 3])
        z = np.exp(1j * phi_vals[q])
        lam = np.abs((z[:, 0] - z[:, 1]) * (z[:, 2] - z[:, 3])
                     / ((z[:, 0] - z[:, 2]) * (z[:, 1] - z[:, 3])))
        lam = np.clip(lam, 1e-15, 1 - 1e-15)
        rho = ellipk(1 - lam) / ellipk(lam)
        val = np.maximum(L1 ** 2 * rho, L2 ** 2 / rho) / 4
        i = int(np.argmax(val))
        if val[i] > best:
            best, arg = float(val[i]), q[i].tolist()
    return best, arg


def phi_from(params, theta):
    """Monotone circle map phi(t) = t + sum c_k sin(k t) + d_k (cos(k t) - 1)."""
    m = len(params) // 2
    c, d = params[:m], params[m:]
    k = np.arange(1, m + 1)
    deriv_min = 1 - np.sum(np.abs(k * c) + np.abs(k * d))
    phi = theta + (np.sin(np.outer(theta, k)) @ c) + ((np.cos(np.outer(theta, k)) - 1) @ d)
    return phi, deriv_min


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=36, help="grid points on the circle")
    ap.add_argument("--modes", type=int, default=3)
    ap.add_argument("--restarts", type=int, default=6)
    ap.add_argument("--out", default="benchmarks/loewner_systolic_results.json")
    args = ap.parse_args()
    t0 = time.time()
    theta = np.linspace(0, TWO_PI, args.n, endpoint=False)
    idx = quadruples(args.n)
    res = {"n": args.n, "num_quadruples": len(idx), "two_pi": TWO_PI}

    # Q1: equally spaced points, rho = 1, L = pi.
    res["Q1"] = {
        "hexagonal_loewner_bound": math.sqrt(3) * math.pi ** 2 / 8,
        "rectangular_bound": math.pi ** 2 / 4,
    }
    # Q2: hemisphere (conformal = metric positions).
    hb, harg = bound_quarter(theta, theta, idx)
    res["Q2_hemisphere"] = {"sup_bound": hb, "argmax_quadruple_deg":
                            [round(float(np.degrees(theta[i])), 2) for i in harg]}
    # Q3: adversarial boundary correspondence.
    rng = np.random.default_rng(0)
    best = (hb, [0.0] * (2 * args.modes))

    def objective(p):
        phi, dmin = phi_from(p, theta)
        if dmin <= 0.05:
            return 100.0 + (0.05 - dmin)
        return bound_quarter(theta, phi, idx)[0]

    for r in range(args.restarts):
        x0 = rng.normal(scale=0.08, size=2 * args.modes) / np.repeat(
            np.arange(1, args.modes + 1), 2)[: 2 * args.modes]
        if r == 0:
            x0 = np.zeros(2 * args.modes)
        sol = minimize(objective, x0, method="Nelder-Mead",
                       options={"maxiter": 400, "xatol": 1e-4, "fatol": 1e-6})
        if sol.fun < best[0]:
            best = (float(sol.fun), sol.x.tolist())
        print(f"restart {r}: {sol.fun:.6f}  (best {best[0]:.6f})  t={time.time()-t0:.0f}s",
              flush=True)
    res["Q3_minimax"] = {"min_over_phi_sup_bound": best[0], "phi_params": best[1],
                         "floor_pi2_over_4": math.pi ** 2 / 4}
    res["elapsed_s"] = time.time() - t0
    with open(args.out, "w") as fh:
        json.dump(res, fh, indent=2)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
