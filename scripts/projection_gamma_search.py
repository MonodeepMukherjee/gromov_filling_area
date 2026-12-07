"""Search integer matrices Gamma (m x 3) for the composed-projection bound on gamma_3.

For Lipschitz S with boundary gamma_3, apply the PROVED ``NearlyLinearN.projSum_image_le`` to
Gamma o q : R^2 -> l^inf_m (Lipschitz constant r = max_i |gamma_i|_1 in l^inf, so the area
scales by at most r^2):

    sum_{i,j} lambda(pi_ij(Gamma S)) <= (m^2 / 2) mu_H^2(Gamma S) <= (m^2 r^2 / 2) mu_H^2(S).

The planar set pi_ij(Gamma S) = {(gamma_i . x, gamma_j . x)} contains the winding-support of
the curve (gamma_i . gamma_3, gamma_j . gamma_3) (coverage lemma, still to be formalized
for non-coordinate rows). Hence

    mu_H^2(S) >= V(Gamma) = 2 / (m^2 r^2) * sum_{i != j} W_ij.

Gamma = I gives 16 pi^2 / 27. This script maximizes V over row subsets of small integer rows.

Usage: python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
           scripts/projection_gamma_search.py [--B 2 --res 300]
"""

from __future__ import annotations

import argparse
import itertools
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from primal_dual_linf3 import HEXAGON  # noqa: E402
from projection_dual_search import winding_support_area  # noqa: E402

PI = np.pi
ROOT = Path(__file__).resolve().parent.parent


def rows_upto(B):
    out = []
    for v in itertools.product(range(-B, B + 1), repeat=3):
        nz = [x for x in v if x]
        if nz and nz[0] > 0 and np.gcd.reduce(np.abs(v)) == 1:
            out.append(v)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--B", type=int, default=2)
    ap.add_argument("--res", type=int, default=300)
    ap.add_argument("--rmax", type=int, default=6, help="max row l1 norm considered")
    ap.add_argument("--iters", type=int, default=4000)
    ap.add_argument("--out", default="benchmarks/projection_gamma_search.json")
    args = ap.parse_args()
    rows = [v for v in rows_upto(args.B) if sum(map(abs, v)) <= args.rmax]
    R = np.array(rows, float)
    n = len(rows)
    print(f"{n} candidate rows", flush=True)
    W = np.zeros((n, n))
    for i in range(n):
        for j in range(i + 1, n):
            M = np.stack([R[i], R[j]], axis=1)
            W[i, j] = W[j, i] = winding_support_area(HEXAGON @ M, args.res)
    l1 = np.abs(R).sum(1)
    rng = np.random.default_rng(1)

    def value(S):
        if len(S) < 2:
            return 0.0
        idx = list(S)
        r = l1[idx].max()
        return 2.0 * W[np.ix_(idx, idx)].sum() / (len(idx) ** 2 * r**2)

    best_all = (0.0, None)
    for rcap in range(1, args.rmax + 1):
        allowed = [i for i in range(n) if l1[i] <= rcap]
        if len(allowed) < 2:
            continue
        cur = set(rng.choice(allowed, size=min(3, len(allowed)), replace=False).tolist())
        val = value(cur)
        for it in range(args.iters):
            new = set(cur)
            mv = rng.integers(3)
            if mv == 0 and len(new) < 12:
                new.add(int(rng.choice(allowed)))
            elif mv == 1 and len(new) > 2:
                new.discard(int(rng.choice(list(new))))
            else:
                new.discard(int(rng.choice(list(new))))
                new.add(int(rng.choice(allowed)))
            v = value(new)
            if v > val + 1e-12:
                cur, val = new, v
        print(f"rcap {rcap}: V = {val:.6f}  m={len(cur)}  rows "
              f"{[tuple(int(x) for x in R[i]) for i in sorted(cur)]}", flush=True)
        if val > best_all[0]:
            best_all = (val, sorted(cur))
    val, S = best_all
    out = {"best_value": val, "sixteen_pi_sq_27": 16 * PI**2 / 27,
           "rows": [list(map(int, R[i])) for i in S]}
    (ROOT / args.out).write_text(json.dumps(out, indent=1) + "\n")
    print(f"best V = {val:.6f} vs 16pi^2/27 = {16 * PI**2 / 27:.6f}")


if __name__ == "__main__":
    main()
