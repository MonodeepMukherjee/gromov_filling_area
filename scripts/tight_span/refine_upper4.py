"""Refine the reduced 12 x 32 hemisphere filling to 24 x 64 by bilinear interpolation in the
(ring, azimuth) grid, then reduce the interior with the rim fixed (hemi4.reduce_area).
Usage: refine_upper4.py SRC.npz ITERS. Writes results/tight_span/upper4_fine.json.
"""
import json
import os
import sys
import time

import numpy as np
from hemi4 import hemi_points, reduce_area, tri_area

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "..", "results", "tight_span", "upper4_fine.json")
SRC, iters = sys.argv[1], int(sys.argv[2])
C = np.load(SRC)["P"].reshape(13, 32, 4)      # coarse: rings 0..12, azimuths 0..31
nr, nt = 24, 64
# coarse rings are the interior rings of a 12 x 32 hemisphere, rings 0..12 (12 = rim)
X = np.zeros((nr + 1, nt, 4))
for i in range(nr + 1):
    for j in range(nt):
        u, v = i / 2, j / 2
        i0, j0 = int(np.floor(u)), int(np.floor(v)) % 32
        i1 = min(i0 + 1, 12)
        j1 = (j0 + 1) % 32
        fu, fv = u - np.floor(u), v - np.floor(v)
        X[i, j] = ((1 - fu) * (1 - fv) * C[i0, j0] + (1 - fu) * fv * C[i0, j1]
                   + fu * (1 - fv) * C[i1, j0] + fu * fv * C[i1, j1])
P = X.reshape(-1, 4)
l, F, _ = hemi_points(nr, nt)              # same face structure, used for the face list only
rim = np.arange(nr * nt, (nr + 1) * nt)
A0 = tri_area(P, F)
t = time.time()
P2, A = reduce_area(P, F, rim, iters=iters, log=True)
rec = dict(mesh=dict(rings=nr, azimuths=nt, triangles=len(F)), start=float(A0), area=float(A),
           in_cell=bool(np.abs(P2).max() <= np.pi / 4 + 1e-9), seconds=round(time.time() - t))
print(rec, flush=True)
json.dump(rec, open(OUT, "w"), indent=1)
np.savez_compressed(os.path.join(os.path.dirname(SRC), "fine24x64.npz"), P=P2, F=F)
