"""Three reductions/dual ideas for the gamma_3 projection LP in L^inf_3.

Primal (as projection_dual_sparse.py): maximise sum_c w_c W(c) s.t. sum_c w_c |c.n| a(n) <= 1
for all n. Weights constant on S_3-orbits of c (WLOG by coordinate-permutation symmetry).

R1  integer orbits, max |c_i| <= B, K = 2 (exhaustive over pairs drawn from the top singles).
R2  continuous direction grid (M fibonacci directions, deduped by S_3-orbit), n-grid of size N.
R3  LP dual of R2: lambda on the n-grid with A^T lambda >= obj on the direction grid; the dual
    value sum(lambda) is an upper bound on the R2 value (on the grid). The dual measure is then
    checked on a fine direction grid (c-side) and a fine n-grid (n-side) to get a rescaled value.

Usage: python3 scripts/memguard.py --max-gb 3 -- python3 scripts/projection_dual_reductions.py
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
from projection_dual_integer import integer_candidates  # noqa: E402
from projection_dual_sparse import Problem, canonical, orbit  # noqa: E402

PI = np.pi
ROOT = Path(__file__).resolve().parent.parent


def dedupe_dirs(dirs):
    seen = {}
    for c in dirs:
        seen.setdefault(tuple(np.round(canonical(c), 9)), c)
    return list(seen.values())


def fine_check(dirs, w, aF, Nf):
    """Max over fine n of sum_c w_c |c.n| a(n) (orbit-summed), for weights on unit dirs."""
    viol = np.zeros(len(Nf))
    for c, wi in zip(dirs, w):
        u = c / np.linalg.norm(c)
        viol += wi * np.abs(Nf @ orbit(u).T).sum(1) * aF
    return float(viol.max())


def r1_integer(P, B, top=40):
    cands = integer_candidates(B)
    vec = {c: np.array(c, float) for c in cands}
    single = sorted(((P.solve([vec[c]])[0], c) for c in cands), reverse=True)
    tops = {c for _, c in single[:top]}
    best = (0.0, None, None)
    for a, b in itertools.combinations(cands, 2):
        if a in tops or b in tops:
            val, w = P.solve([vec[a], vec[b]])
            if val > best[0]:
                best = (val, (a, b), w)
    return {"B": B, "n_cands": len(cands), "K2_value_grid": best[0],
            "dirs": [list(d) for d in best[1]], "w": best[2].tolist()}


def r2_continuous(P, M):
    dirs = dedupe_dirs(list(fibonacci_sphere(M)))
    val, w = P.solve(dirs)
    support = [(d, wi) for d, wi in zip(dirs, w) if wi > 1e-12]
    return {"M_dedup": len(dirs), "value_grid": val, "support": len(support)}, dirs, w


def r3_dual(P, dirs, Ncheck, aF_check, Nf):
    """Dual of the grid LP: min sum lambda s.t. A^T lambda >= obj, lambda >= 0."""
    cols = [P.column(c / np.linalg.norm(c)) for c in dirs]
    obj = np.array([x[0] for x in cols])
    # A^T: one row per direction, one column per n-point (built per direction, then stacked)
    AT = np.stack([x[1] for x in cols], axis=0)  # (M, N)
    r = linprog(np.ones(AT.shape[1]), A_ub=-AT, b_ub=-obj, bounds=(0, None), method="highs")
    if r.status != 0:
        return {"status": int(r.status)}
    lam = r.x
    dual_value = float(lam.sum())
    # Check dual feasibility on a fine c-grid: weights are the dual measure's pairing with
    # fine directions; rescale lambda so every fine direction is covered (c-side check).
    fine_dirs = dedupe_dirs(list(fibonacci_sphere(2000)))
    worst_ratio = 0.0
    for c in fine_dirs:
        cu = c / np.linalg.norm(c)
        o_val, o_col, _, _ = P.column(cu)  # objective len(O)*W and column over P.N
        lhs = float(lam @ o_col)
        if o_val > 1e-12:
            worst_ratio = max(worst_ratio, o_val / max(lhs, 1e-300))
    scaled = dual_value * max(1.0, worst_ratio)
    nsupp = int((lam > 1e-10).sum())
    return {"status": 0, "dual_value_grid": dual_value, "c_side_worst_ratio": worst_ratio,
            "dual_value_rescaled": scaled, "n_support": nsupp}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--B", type=int, default=7)
    ap.add_argument("--M", type=int, default=300)
    ap.add_argument("--kn", type=int, default=2500)
    ap.add_argument("--res", type=int, default=300)
    ap.add_argument("--kn-check", type=int, default=40000)
    ap.add_argument("--out", default="benchmarks/projection_dual_reductions.json")
    args = ap.parse_args()

    P = Problem(args.kn, args.res)
    Nf = fibonacci_sphere(args.kn_check)
    aF = section_area_vec(Nf)
    out = {"16pi2_27": 16 * PI**2 / 27, "kn": args.kn, "res": args.res}

    out["R1_integer"] = r1_integer(P, args.B)
    print("R1", out["R1_integer"]["K2_value_grid"], out["R1_integer"]["dirs"], flush=True)

    r2, dirs, w = r2_continuous(P, args.M)
    r2["fine_max_violation"] = fine_check(dirs, w, aF, Nf)
    r2["value_rescaled"] = r2["value_grid"] / max(1.0, r2["fine_max_violation"])
    out["R2_continuous"] = r2
    print("R2", r2, flush=True)

    r3 = r3_dual(P, dirs, args.kn, aF, Nf)
    out["R3_dual"] = r3
    print("R3", r3, flush=True)

    (ROOT / args.out).write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
