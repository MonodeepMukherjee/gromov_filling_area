"""Stage 4: complex curves are calibrated, so their area is topological.

    .venv/bin/python3 scripts/calabi_yau/calibration.py

Inside the K3, deform the curve C = {z3 = 0} in two ways and measure the area of the result,
for the Fubini-Study metric and for the Ricci-flat metric of stage 1:

* holomorphically: C_t = X cap {z3 = t L(z)}, another hyperplane section. Area is 8 pi for all t.
* not holomorphically: z3 = t z0 |z1|^2 / |z'|^2, projected back onto X. Area >= 8 pi, with
  equality only at t = 0 (Wirtinger: the Kaehler form calibrates complex curves).

Writes results/calabi_yau/calibration.json.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).parent))
import curve  # noqa: E402
import k3  # noqa: E402
from run_fillings import best_cy_metric  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "results" / "calabi_yau"
LCOEF = np.array([1.0, 0.5, 0.3j])


def project(P3, z3_of, iters=40):
    """Points (z', z3) with z3 = z3_of(z') and z'^4 summed + z3^4 = 0, by Newton in z'."""
    z = P3.copy()
    for _ in range(iters):
        z3 = z3_of(z)
        Fv = np.sum(z ** 4, 1) + z3 ** 4
        g = 4 * z ** 3
        z = z - (Fv / np.sum(np.abs(g) ** 2, 1))[:, None] * g.conj()
        z /= np.linalg.norm(z, axis=1, keepdims=True)
    z3 = z3_of(z)
    P4 = np.concatenate([z, z3[:, None]], 1)
    res = np.abs(np.sum(P4 ** 4, 1)).max()
    return P4, float(res)


def main():
    mesh = curve.Mesh(32)
    k, G, key, s = best_cy_metric()
    E = k3.monomials(k)
    rows = []
    for t in (0.0, 0.1, 0.2, 0.3, 0.45, 0.6, 0.8):
        holo = lambda z: t * (z @ LCOEF)                                      # noqa: E731
        nonh = lambda z: t * z[:, 0] * np.abs(z[:, 1]) ** 2 / np.sum(np.abs(z) ** 2, 1)  # noqa
        for kind, fn in (("holomorphic", holo), ("non-holomorphic", nonh)):
            P4, res = project(mesh.P, fn)
            for metric in ("FS", "CY"):
                if metric == "FS":
                    el = curve.pair_lengths(P4, mesh.E)
                else:
                    el = curve.pair_lengths(P4, mesh.E, G, E, k)
                A = mesh.face_areas(el).sum()
                rows.append({"t": t, "kind": kind, "metric": metric, "area": float(A),
                             "area_over_8pi": float(A / (8 * math.pi)), "residual": res})
                print(rows[-1], flush=True)
    (OUT / "calibration.json").write_text(json.dumps({"cy_metric": key, "sigma": s,
                                                      "rows": rows}, indent=1))


if __name__ == "__main__":
    main()
