"""Sparse (few-orbit) projection-coverage duals for gamma_3 in L^inf_3.

Same LP as ``projection_dual_search.py`` (maximize sum_c w_c W(c) subject to
sum_c w_c |c . n| a(n) <= 1 for all unit n), but with weights constant on S_3-orbits of the
direction c (coordinate permutations are symmetries of gamma_3 and of the cube, so this is
WLOG), and only K orbits allowed. Greedy forward selection from a grid of orbit
representatives, then random local polishing of the chosen directions. The final weights are
rescaled by the maximal constraint violation measured on a much finer n-grid.

Usage: python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
           scripts/projection_dual_sparse.py [--kmax 6]
"""

from __future__ import annotations

import argparse
import itertools
import json
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parent))
from primal_dual_linf3 import fibonacci_sphere, section_area_vec  # noqa: E402
from projection_dual_search import W_of  # noqa: E402

PI = np.pi
ROOT = Path(__file__).resolve().parent.parent
PERMS = list(itertools.permutations(range(3)))


def orbit(c, tol=1e-9):
    """Distinct images of c under coordinate permutations, identified up to sign."""
    pts = []
    for p in PERMS:
        v = c[list(p)]
        if not any(np.linalg.norm(v - q) < tol or np.linalg.norm(v + q) < tol for q in pts):
            pts.append(v)
    return np.array(pts)


class Problem:
    def __init__(self, kn, res):
        self.res = res
        self.N = fibonacci_sphere(kn)
        self.aN = section_area_vec(self.N)
        self.cache = {}

    def column(self, c):
        """(objective, constraint column over self.N) of the orbit of unit vector c."""
        c = c / np.linalg.norm(c)
        key = tuple(np.round(c, 7))
        if key not in self.cache:
            O = orbit(c)
            W = W_of(c, self.res)
            col = (np.abs(self.N @ O.T).sum(1)) * self.aN
            self.cache[key] = (len(O) * W, col, len(O), W)
        return self.cache[key]

    def solve(self, cs):
        cols = [self.column(c) for c in cs]
        obj = np.array([x[0] for x in cols])
        A = np.stack([x[1] for x in cols], axis=1)
        r = linprog(-obj, A_ub=A, b_ub=np.ones(len(A)), bounds=(0, None), method="highs")
        return float(-r.fun), r.x


def canonical(c):
    c = c / np.linalg.norm(c)
    a, b = np.sort(c), np.sort(-c)
    return a if tuple(a) > tuple(b) else b


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kmax", type=int, default=6)
    ap.add_argument("--grid", type=int, default=500)
    ap.add_argument("--kn", type=int, default=6000)
    ap.add_argument("--kn-check", type=int, default=60000)
    ap.add_argument("--res", type=int, default=400)
    ap.add_argument("--polish", type=int, default=40)
    ap.add_argument("--out", default="benchmarks/projection_dual_sparse.json")
    args = ap.parse_args()
    rng = np.random.default_rng(0)
    P = Problem(args.kn, args.res)

    cand = {}
    for c in fibonacci_sphere(6 * args.grid):
        cc = canonical(c)
        cand[tuple(np.round(cc, 3))] = cc
    for c in ([1, 1, 1], [1, 0, 0], [1, 1, 0], [1, -1, 0], [1, 1, -1], [1, 1, 2], [1, 1, -2],
              [1, 0, -1], [2, 1, 0], [0, 1, 1]):
        cc = canonical(np.array(c, float))
        cand[tuple(np.round(cc, 3))] = cc
    cand = list(cand.values())
    print(f"{len(cand)} orbit candidates", flush=True)

    chosen, history = [], []
    for k in range(1, args.kmax + 1):
        best = (-1.0, None)
        for c in cand:
            v, _ = P.solve(chosen + [c])
            if v > best[0]:
                best = (v, c)
        chosen.append(best[1])
        # local polish of all chosen directions
        val, _ = P.solve(chosen)
        step = 0.2
        for _ in range(args.polish):
            i = rng.integers(len(chosen))
            trial = list(chosen)
            trial[i] = canonical(chosen[i] + step * rng.standard_normal(3))
            v, _ = P.solve(trial)
            if v > val + 1e-9:
                chosen, val = trial, v
            else:
                step = max(step * 0.93, 0.005)
        history.append((k, val))
        print(f"K={k}: value {val:.6f}  dirs " + " ".join(str(np.round(c, 4)) for c in chosen),
              flush=True)

    # certify the last few K on a much finer n-grid by rescaling
    Nf = fibonacci_sphere(args.kn_check)
    aF = section_area_vec(Nf)
    results = []
    for K in range(1, args.kmax + 1):
        dirs = chosen[:K]  # note: polishing moved earlier picks; recompute value honestly
        val, w = P.solve(dirs)
        viol = np.zeros(len(Nf))
        for c, wi in zip(dirs, w):
            viol += wi * np.abs(Nf @ orbit(c).T).sum(1) * aF
        scale = max(1.0, float(viol.max()))
        results.append({"K": K, "value_grid": val, "max_violation_fine": float(viol.max()),
                        "value_rescaled": val / scale,
                        "dirs": [c.tolist() for c in dirs], "w": w.tolist(),
                        "orbit_sizes": [int(P.column(c)[2]) for c in dirs],
                        "W": [float(P.column(c)[3]) for c in dirs]})
        print(f"K={K}: grid {val:.6f}  fine max violation {viol.max():.2e}  "
              f"rescaled {val / scale:.6f}", flush=True)
    out = {"sixteen_pi_sq_27": 16 * PI**2 / 27, "results": results, "history": history}
    (ROOT / args.out).write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
