"""Search for a projection-coverage dual for gamma_3 in L^inf_3 (no Stokes needed).

Technique (as in ``NAnchorBound`` / ``LipschitzSixteenPiSq``): for a unit direction c, let
pi_c be the orthogonal projection onto c-perp and W(c) the Euclidean area of the set where
pi_c(gamma_3) has nonzero winding number (a degree argument gives pi_c(S) >= that set).
For a Lipschitz surface S, Euclid area(pi_c S) <= int |c . nu| d(Euclid area), and
mu_H^2 = Euclid / a(nu) with a(n) the central unit-cube section area. So any weights w_c >= 0
with  sum_c w_c |c . n| a(n) <= 1 for ALL unit n give

    mu_H^2(S) >= sum_c w_c W(c).

This is an LP. A constant calibration would use the SIGNED area; here the coverage is
unsigned, which is where a gain over 16 pi^2/27 can appear.

Usage: python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
           scripts/projection_dual_search.py [--k 1500]
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parent))
from primal_dual_linf3 import HEXAGON, fibonacci_sphere, section_area_vec  # noqa: E402

PI = np.pi
ROOT = Path(__file__).resolve().parent.parent


def basis(c):
    t = np.array([1.0, 0, 0]) if abs(c[0]) < 0.9 else np.array([0, 1.0, 0])
    u = np.cross(c, t)
    u /= np.linalg.norm(u)
    return u, np.cross(c, u)


def winding_support_area(poly2, res=700):
    """Area of {p : winding number of closed polygon poly2 around p != 0} (raster)."""
    lo, hi = poly2.min(0) - 1e-9, poly2.max(0) + 1e-9
    xs = lo[0] + (np.arange(res) + 0.5) * (hi[0] - lo[0]) / res
    ys = lo[1] + (np.arange(res) + 0.5) * (hi[1] - lo[1]) / res
    X, Y = np.meshgrid(xs, ys)
    wn = np.zeros_like(X, dtype=np.int16)
    for k in range(len(poly2)):
        a, b = poly2[k], poly2[(k + 1) % len(poly2)]
        up = (a[1] <= Y) & (b[1] > Y)
        dn = (a[1] > Y) & (b[1] <= Y)
        cr = (b[0] - a[0]) * (Y - a[1]) - (b[1] - a[1]) * (X - a[0])
        wn += (up & (cr > 0)).astype(np.int16) - (dn & (cr < 0)).astype(np.int16)
    return float((wn != 0).sum()) * (hi[0] - lo[0]) * (hi[1] - lo[1]) / res**2


def W_of(c, res):
    u, v = basis(c)
    return winding_support_area(HEXAGON @ np.stack([u, v], axis=1), res)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, default=1500, help="directions c (half sphere)")
    ap.add_argument("--kn", type=int, default=12000, help="constraint directions n")
    ap.add_argument("--res", type=int, default=500)
    ap.add_argument("--out", default="benchmarks/projection_dual_search.json")
    args = ap.parse_args()

    C = fibonacci_sphere(2 * args.k)
    C = C[C[:, 2] > 0]
    W = np.array([W_of(c, args.res) for c in C])
    Nn = fibonacci_sphere(args.kn)
    aN = section_area_vec(Nn)

    def rows(idx):
        return np.abs(Nn[idx] @ C.T) * aN[idx, None]

    # baseline: coordinate axes only
    active = list(np.linspace(0, len(Nn) - 1, 400).astype(int))
    for it in range(40):
        A = rows(np.array(active))
        res = linprog(-W, A_ub=A, b_ub=np.ones(len(active)), bounds=(0, None), method="highs")
        w = res.x
        worst, worst_idx = 0.0, []
        for s in range(0, len(Nn), 3000):
            idx = np.arange(s, min(s + 3000, len(Nn)))
            val = rows(idx) @ w
            bad = idx[val > 1 + 1e-7]
            if len(bad):
                worst = max(worst, float(val.max()))
                worst_idx.extend(bad[np.argsort(-val[val > 1 + 1e-7])[:30]].tolist())
        print(f"round {it}: LP value {-res.fun:.6f}  max violation {worst:.2e} "
              f"rows {len(active)}", flush=True)
        if not worst_idx:
            break
        active = sorted(set(active) | set(worst_idx))
    val = float(W @ w)
    sup = np.flatnonzero(w > 1e-9)
    out = {"lp_value": val, "sixteen_pi_sq_27": 16 * PI**2 / 27,
           "k": len(C), "support": [{"c": C[i].tolist(), "w": float(w[i]), "W": float(W[i])}
                                    for i in sup]}
    (ROOT / args.out).write_text(json.dumps(out, indent=1) + "\n")
    print(f"LP value {val:.6f} vs 16pi^2/27 {16 * PI**2 / 27:.6f}; support size {len(sup)}")
    for i in sup[np.argsort(-w[sup])][:12]:
        print(np.round(C[i], 4), f"w={w[i]:.4f} W={W[i]:.4f}")


if __name__ == "__main__":
    main()
