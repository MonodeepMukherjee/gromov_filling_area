"""Continue the fixed-rim reduction of the 12 x 32 hemisphere filling (from hemi4_reduced.npz).
Usage: continue_upper4.py ITERS. Writes results/tight_span/upper4_continued.json.
"""
import json
import os
import sys
import time

import numpy as np
from hemi4 import reduce_area, tri_area

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "..", "results", "tight_span", "upper4_continued.json")
SRC = os.environ.get("SRC", "/tmp/claude-0/s/015669248445/scratchpad/hemi4_reduced.npz")
d = np.load(SRC)
P, F = d["P"], d["F"]
rim = np.arange(12 * 32, 13 * 32)
A0 = tri_area(P, F)
t = time.time()
P2, A = reduce_area(P, F, rim, iters=int(sys.argv[1]), log=True)
rec = dict(mesh=dict(rings=12, azimuths=32, triangles=len(F)), start=float(A0),
           area=float(A), in_cell=bool(np.abs(P2).max() <= np.pi / 4 + 1e-9),
           seconds=round(time.time() - t))
print(rec, flush=True)
json.dump(rec, open(OUT, "w"), indent=1)
np.savez_compressed(SRC.replace(".npz", "_cont.npz"), P=P2, F=F)
