"""Compute both sides of the E(X_6) problem and the hemisphere areas (about a minute).

Usage: python3 scripts/memguard.py --max-gb 3 -- python3 scripts/tight_span/run.py {lower|upper}
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
OUT = os.path.join(HERE, "..", "..", "results", "tight_span")

if sys.argv[1] == "lower":
    from lower import solve
    rec = []
    for N in (1, 2, 3, 4, 6, 8, 12):
        r = solve(N, "graded")
        rec.append(dict(N=N, cells=r["cells"], orbits=r["orbits"], value=r["value"],
                        relaxed=r["relaxed"], divergence=float(r["divergence"])))
        print(rec[-1], flush=True)
    np.savez_compressed(os.path.join(OUT, "calibration.npz"), B=r["B"].astype(np.float32),
                        reps=r["D"]["reps"].astype(np.int8), x=r["D"]["x"])
    json.dump(rec, open(os.path.join(OUT, "lower.json"), "w"), indent=1)
else:
    from hemisphere import area
    from upper import refine
    rec = []
    for m, v, P, T in refine((1, 2, 4, 8, 16, 32)):
        rec.append(dict(m=m, triangles=len(T), value=float(v), max_z=float(abs(P).max())))
        print(rec[-1], flush=True)
        if m == 16:
            np.savez_compressed(os.path.join(OUT, "surface.npz"), P=P, T=T.astype(np.int16))
    H = [dict(n=n, value=float(area(n))) for n in (*range(2, 17), 20, 24, 32, 48, 64, 128)]
    json.dump(dict(surfaces=rec, hemisphere=H), open(os.path.join(OUT, "upper.json"), "w"),
              indent=1)
