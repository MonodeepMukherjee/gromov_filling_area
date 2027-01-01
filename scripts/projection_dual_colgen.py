"""Column generation on the gamma_3 projection dual (L^inf_3).

Dual of the grid LP (from projection_dual_reductions.py, R3): choose lambda >= 0 on the n-grid
to minimise sum(lambda) subject to, for every direction c in an active set C:
    sum_n lambda_n * col_c(n) >= obj_c.
Feasibility for ALL directions is what makes sum(lambda) an upper bound. We start from the
R2 direction grid and iteratively add the most violated fine direction, re-solving the LP,
until no fine direction is violated beyond tolerance.

NOT a certificate: the n-side is a grid (40k-point fine check only), so the final value is an
estimate of the dual bound; report it as such.

Usage: python3 scripts/memguard.py --max-gb 3 -- python3 scripts/projection_dual_colgen.py
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parent))
from primal_dual_linf3 import fibonacci_sphere  # noqa: E402
from projection_dual_reductions import dedupe_dirs  # noqa: E402
from projection_dual_sparse import Problem  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent


def solve_dual(P, active):
    cols = [P.column(c) for c in active]
    obj = np.array([x[0] for x in cols])
    AT = np.stack([x[1] for x in cols], axis=0)
    r = linprog(np.ones(AT.shape[1]), A_ub=-AT, b_ub=-obj, bounds=(0, None), method="highs")
    if r.status != 0:
        raise RuntimeError(f"dual LP failed: status {r.status}")
    return r.x, float(r.x.sum())


def most_violated(P, lam, fine_dirs):
    """Fine direction with largest obj_c - lam . col_c (the constraint most violated)."""
    worst, worst_c = 0.0, None
    for c in fine_dirs:
        o_val, o_col, _, _ = P.column(c / np.linalg.norm(c))
        gap = o_val - float(lam @ o_col)
        if gap > worst:
            worst, worst_c = gap, c
    return worst, worst_c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--M", type=int, default=300)
    ap.add_argument("--kn", type=int, default=2500)
    ap.add_argument("--res", type=int, default=300)
    ap.add_argument("--fine", type=int, default=2000)
    ap.add_argument("--iters", type=int, default=30)
    ap.add_argument("--tol", type=float, default=1e-6)
    ap.add_argument("--out", default="benchmarks/projection_dual_colgen.json")
    args = ap.parse_args()

    P = Problem(args.kn, args.res)
    active = dedupe_dirs(list(fibonacci_sphere(args.M)))
    fine_dirs = dedupe_dirs(list(fibonacci_sphere(args.fine)))

    history = []
    lam, val = solve_dual(P, active)
    for it in range(1, args.iters + 1):
        gap, c_new = most_violated(P, lam, fine_dirs)
        history.append({"iter": it, "active": len(active), "dual_value": val, "worst_gap": gap})
        print(f"iter {it}: active {len(active)} dual {val:.6f} worst gap {gap:.3e}", flush=True)
        if gap <= args.tol or c_new is None:
            break
        active.append(c_new / np.linalg.norm(c_new))
        lam, val = solve_dual(P, active)

    out = {"kn": args.kn, "res": args.res, "M": args.M, "fine": args.fine,
           "final_dual_value": val, "final_worst_gap": history[-1]["worst_gap"],
           "converged": bool(history[-1]["worst_gap"] <= args.tol),
           "n_support": int((lam > 1e-10).sum()), "history": history,
           "note": "grid-side estimate, not a certificate (n-side is a grid)"}
    (ROOT / args.out).write_text(json.dumps(out, indent=1) + "\n")
    print("final", val, "converged", out["converged"], flush=True)


if __name__ == "__main__":
    main()
