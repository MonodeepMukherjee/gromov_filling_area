"""Does an uneven rim help?  Certified bounds for stretched markings of the hole's rim.

The other scripts let the arc length of the rim be proportional to the angle.  A filling with the
symmetry of the 14-gon may also use phi = th + (e/7) sin 7 th with |e| < 1, which moves the rim
points joined by a handle closer together or further apart by up to 2 e/7.

    python3 marking.py [R ...]       writes results/klein_quartic/marking.json
"""
import json
import sys

import numpy as np

from lower_bound import lower_bound
from mesh import Mesh
from round_hole import OUT

STRETCH = (-.9, -.6, -.3, 0., .3, .6, .9)


def bound(k, r, e, n=20, q=5):
    mesh = Mesh(k, r, n, 1, q, marking=e)
    return float(lower_bound(mesh, 300, tol=1e-5, max_time=20)[0] / (2 * np.pi))


if __name__ == "__main__":
    path = OUT / "marking.json"
    for r in map(float, sys.argv[1:] or (.15, .5, .82, 1.25)):
        row = {"k": 5, "r": r, "stretch": STRETCH, "bound": [bound(5, r, e) for e in STRETCH]}
        print(row, flush=True)
        rows = json.loads(path.read_text()) if path.exists() else []
        rows = sorted([x for x in rows if x["r"] != r] + [row], key=lambda x: x["r"])
        path.write_text("[\n" + ",\n".join(json.dumps(x) for x in rows) + "\n]\n")
