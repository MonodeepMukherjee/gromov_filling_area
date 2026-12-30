"""NOT VALIDATED: the N = 1 run gives about 8.08, above the proven upper bound 5.12447, so the
comass check is too weak in four dimensions. Do not use the output until that is fixed.

Lower bound for the octagon in E(X_8) by the Kuhn-triangulation calibration LP (calib_dim).

Cube coordinates z in [-1, 1]^4 are l = (pi/4) z; the parallelogram area in z is bh4 rescaled by
(pi/4)^-2. Usage: lower4.py N [N ...]   (writes results/tight_span/lower4.json)
"""
import json
import os
import sys
import time

import numpy as np
from calib_dim import solve
from dim4 import bh4

S = np.pi / 4
OCT = [(-1, -1, -1, -1), (1, -1, -1, -1), (1, 1, -1, -1), (1, 1, 1, -1),
       (1, 1, 1, 1), (-1, 1, 1, 1), (-1, -1, 1, 1), (-1, -1, -1, 1)]


def bh4z(U, V):
    return np.array([bh4(S * u, S * v) for u, v in zip(U, V)]) / S**2


if __name__ == "__main__":
    OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "results",
                       "tight_span", "lower4.json")
    rec = []
    for N in map(int, sys.argv[1:]):
        cyc = [tuple(0 if x < 0 else N for x in p) for p in OCT]
        t = time.time()
        r = solve(4, N, bh4z, cyc, rounds=40, samples=4000, polish=150, log=True, top=10)
        rec.append(dict(N=N, simplices=r["simplices"], edges=r["edges"], rounds=r["rounds"],
                        lower=float(r["lower"]), seconds=round(time.time() - t)))
        print(rec[-1], flush=True)
        json.dump(rec, open(OUT, "w"), indent=1)
