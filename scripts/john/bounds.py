#!/usr/bin/env python3
"""Upper bounds U_n for J_n from discs, refined level by level.

    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/john/bounds.py 3 4 5
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import json  # noqa: E402
import math  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402

import numpy as np  # noqa: E402

from minimise import (ROOT, area_grad, disc_mesh, hemisphere_map, refine, relax,  # noqa: E402
                      rim as rim_curve)

BUDGET = float(os.environ.get("JOHN_SECONDS", 60))     # stop refining when a level would overrun


def run(n):
    t0 = time.time()
    P, T, rim = disc_mesh(3, 2 * n if n >= 6 else {2: 8, 3: 12, 4: 8, 5: 10}[n])
    s = {int(k): math.atan2(P[k, 1], P[k, 0]) % (2 * math.pi) for k in rim}
    V = hemisphere_map(n, P)
    V[rim] = rim_curve(n, [s[int(k)] for k in rim])     # arccos is inexact at the anchors
    levels, last = [], 0.0
    while True:
        t1 = time.time()
        V, a = relax(V, T, np.array(sorted(s)), rounds=8 if len(T) < 5000 else 5)
        last = time.time() - t1
        levels.append([len(T), a])
        print(f"n={n} triangles={len(T)} area={a:.5f} {time.time() - t0:.0f}s", flush=True)
        if time.time() - t0 + 5 * last > BUDGET or len(T) > 15000:
            break
        V, T, s = refine(V, T, s, n)
    # recompute the area with the slow, independent formula
    from john_core import john_density
    chk = sum(john_density(np.stack([V[b] - V[a_], V[c] - V[a_]], 1))[0] / 2 for a_, b, c in T)
    assert abs(chk - a) < 1e-9 and abs(area_grad(V, T, np.empty(len(T)))[0] - a) < 1e-9
    np.savez_compressed(ROOT / "results" / "john" / f"disc_n{n}.npz", V=V.astype(np.float64),
                        T=T.astype(np.int32), rim=np.array(sorted(s)),
                        rim_s=np.array([s[k] for k in sorted(s)]))
    (ROOT / "results" / "john" / f"disc_n{n}.json").write_text(json.dumps(
        {"n": n, "area": a, "levels": levels, "seconds": round(time.time() - t0, 1)}) + "\n")


if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        run(n)
