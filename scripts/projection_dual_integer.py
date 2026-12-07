"""Integer-direction sparse projection-coverage duals for gamma_3 in L^inf_3.

As ``projection_dual_sparse.py`` but directions c are primitive integer vectors with
max |c_i| <= B (up to S_3 and sign), so a Lean certificate can use rational data. K = 2 is
searched exhaustively over pairs; K = 3, 4 greedily. Final values are rescaled by the worst
violation of  sum_c w_c |c . n| a(n) <= 1  on a fine n-grid.

Usage: python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
           scripts/projection_dual_integer.py [--B 6]
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from primal_dual_linf3 import fibonacci_sphere, section_area_vec  # noqa: E402
from projection_dual_sparse import Problem, canonical, orbit  # noqa: E402

PI = np.pi
ROOT = Path(__file__).resolve().parent.parent


def integer_candidates(B):
    seen = {}
    for v in itertools.product(range(-B, B + 1), repeat=3):
        if not any(v) or math.gcd(math.gcd(abs(v[0]), abs(v[1])), abs(v[2])) != 1:
            continue
        key = tuple(np.round(canonical(np.array(v, float)), 9))
        seen.setdefault(key, v)
    return [tuple(int(x) for x in sorted(v)) for v in seen.values()]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--B", type=int, default=6)
    ap.add_argument("--kn", type=int, default=4000)
    ap.add_argument("--kn-check", type=int, default=60000)
    ap.add_argument("--res", type=int, default=400)
    ap.add_argument("--kmax", type=int, default=4)
    ap.add_argument("--out", default="benchmarks/projection_dual_integer.json")
    args = ap.parse_args()
    P = Problem(args.kn, args.res)
    cands = integer_candidates(args.B)
    vec = {c: np.array(c, float) for c in cands}
    print(f"{len(cands)} integer orbit candidates (B={args.B})", flush=True)

    single = sorted(((P.solve([vec[c]])[0], c) for c in cands), reverse=True)
    print("best singles:", [(round(v, 4), c) for v, c in single[:5]], flush=True)
    top = [c for _, c in single[:60]]
    best2 = max(((P.solve([vec[a], vec[b]])[0], (a, b))
                 for a, b in itertools.combinations(cands, 2)
                 if a in top or b in top), key=lambda t: t[0])
    print(f"K=2 exhaustive (one member in top-60 singles): {best2}", flush=True)
    chosen = list(best2[1])
    sols = {1: [single[0][1]], 2: chosen}
    for k in range(3, args.kmax + 1):
        best = max(((P.solve([vec[c] for c in chosen] + [vec[x]])[0], x)
                    for x in cands if x not in chosen), key=lambda t: t[0])
        chosen = chosen + [best[1]]
        sols[k] = list(chosen)
        print(f"K={k} greedy: {best[0]:.6f} dirs {chosen}", flush=True)

    Nf = fibonacci_sphere(args.kn_check)
    aF = section_area_vec(Nf)
    results = []
    for k, dirs in sols.items():
        val, w = P.solve([vec[c] for c in dirs])
        viol = np.zeros(len(Nf))
        for c, wi in zip(dirs, w):
            u = vec[c] / np.linalg.norm(vec[c])
            viol += wi * np.abs(Nf @ orbit(u).T).sum(1) * aF
        scale = max(1.0, float(viol.max()))
        results.append({"K": k, "dirs": [list(c) for c in dirs], "w": w.tolist(),
                        "value_grid": val, "max_violation_fine": float(viol.max()),
                        "value_rescaled": val / scale})
        print(f"K={k}: {dirs}  grid {val:.6f}  rescaled {val / scale:.6f}", flush=True)
    out = {"B": args.B, "sixteen_pi_sq_27": 16 * PI**2 / 27, "results": results}
    (ROOT / args.out).write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
