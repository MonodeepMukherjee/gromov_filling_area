"""Refined upper bound for the octagon in E(X_8): hemisphere on a finer mesh, interior reduced
with the rim fixed and kept inside the cell. Usage: refine4.py NR NT ITERS
Writes results/tight_span/upper4_refined.json.
"""
import json
import os
import sys
import time

import numpy as np
from hemi4 import hemi_points, reduce_area, tri_area
from hemisphere import area

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "..", "results", "tight_span", "upper4_refined.json")

nr, nt, iters = map(int, sys.argv[1:4])
l, F, _ = hemi_points(nr, nt)
rim = np.arange(nr * nt, (nr + 1) * nt)
A0 = tri_area(l, F)
t = time.time()
P, A = reduce_area(l, F, rim, iters=iters, log=True)
rec = dict(mesh=dict(rings=nr, azimuths=nt, triangles=len(F)), iterations=iters,
           area_start=float(A0), area_after=float(A), hemisphere_continuum=float(area(4)),
           in_cell=bool(np.abs(P).max() <= np.pi / 4 + 1e-9), seconds=round(time.time() - t))
print(rec, flush=True)
json.dump(rec, open(OUT, "w"), indent=1)
