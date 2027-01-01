"""Interpolate the reduced 24 x 64 filling onto 48 x 128 and reduce it (batched, upper4_fast).
Usage: refine_fine.py SRC.npz ITERS. Writes results/tight_span/upper4_finer.json and the surface.
"""
import json
import os
import sys
import time

import numpy as np
from hemi4 import hemi_points
from upper4_fast import reduce_fast, total

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "..", "results", "tight_span", "upper4_finer.json")
SRC, iters = sys.argv[1], int(sys.argv[2])
C = np.load(SRC)["P"].reshape(25, 64, 4)
nr, nt = 48, 128
X = np.zeros((nr + 1, nt, 4))
for i in range(nr + 1):
    for j in range(nt):
        u, v = i / 2, j / 2
        i0 = int(np.floor(u)); j0 = int(np.floor(v)) % 64
        i1 = min(i0 + 1, 24); j1 = (j0 + 1) % 64
        fu, fv = u - np.floor(u), v - np.floor(v)
        X[i, j] = ((1 - fu) * (1 - fv) * C[i0, j0] + (1 - fu) * fv * C[i0, j1]
                   + fu * (1 - fv) * C[i1, j0] + fu * fv * C[i1, j1])
P = X.reshape(-1, 4)
_, F, _ = hemi_points(nr, nt)
rim = np.arange(nr * nt, (nr + 1) * nt)
A0 = total(P, F)
print("start", A0, "triangles", len(F), flush=True)
t = time.time()
P2, A = reduce_fast(P, F, rim, iters=iters, log=True)
rec = dict(mesh=dict(rings=nr, azimuths=nt, triangles=len(F)), start=float(A0), area=float(A),
           in_cell=bool(np.abs(P2).max() <= np.pi / 4 + 1e-9), seconds=round(time.time() - t))
print(rec, flush=True)
json.dump(rec, open(OUT, "w"), indent=1)
np.savez_compressed(os.path.join(os.path.dirname(SRC), "fine48x128.npz"), P=P2, F=F)
