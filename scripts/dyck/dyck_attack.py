"""Round holes on Dyck's surface (genus 3, area 8 pi): upper bounds from the exact metric.

Remove the hyperbolic disc of radius r about a point p, rescale until no shortcut joins two rim
points.  The cost (Area / 2 pi lambda^2, hemisphere = 1) is (2g - 1 - cosh r) / lambda^2 with g = 3.
The order-8 point 0 (fixed by z) is the natural centre: it is the surface's Z/8 point.

    python3 ../memguard.py --max-gb 3 -- ../../.venv/bin/python3 dyck_attack.py
writes results/dyck/dyck_attack.json.

What this file does NOT give: the lower bound.  The first-mode handle inequality needs
x_1 = pi B s^2 with B the Bergman density at the centre in the hyperbolic disc coordinate, which
needs the uniformisation of the Fermat quartic (not built here).  So only the upper side is shown.
"""
import json
import math
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / "scripts" / "klein_quartic"))
import dyck_deck as dd  # noqa: E402
from round_hole import _loops, _lam, _many  # noqa: E402

G = 3
ROOT = HERE.parents[1]
OUT = ROOT / "results" / "dyck"


def gamma(R):
    gam, dist, _ = dd.enumerate_gamma(R, slack=1.6)
    return gam[:, 0, 0].copy(), gam[:, 0, 1].copy()


def cost_at_centre(a, b, r):
    lam = _lam(r, *_loops(a, b, 0j, 6.2), 2000)
    return (2 * G - 1 - math.cosh(r)) / lam ** 2 if lam > 0 else float("inf"), lam


def main():
    a, b = gamma(7.6)
    rows = []
    for r in np.linspace(.1, 1.8, 35):
        c, lam = cost_at_centre(a, b, float(r))
        rows.append({"r": float(r), "cost": c, "lambda": lam})
    rng = np.random.default_rng(0)
    pts = np.sqrt(rng.random(300)) * math.tanh(.6) * np.exp(2j * math.pi * rng.random(300))
    pts = np.concatenate([[0j], pts])
    best = _many(a, b, pts, G)
    i = int(np.argmin(best[:, 0]))
    res = {"genus": G, "area_over_pi": 8, "scan": rows,
           "centre_min_cost": min(r["cost"] for r in rows),
           "positions": {"n": len(pts), "min_cost": float(best[i, 0]),
                         "at": [float(pts[i].real), float(pts[i].imag)],
                         "hole_radius": float(best[i, 1]), "centre_cost": float(best[0, 0])}}
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "dyck_attack.json").write_text(json.dumps(res, indent=1) + "\n")
    print("centre: min cost", round(res["centre_min_cost"], 4))
    print("positions: min cost", round(float(best[i, 0]), 4), "r", round(float(best[i, 1]), 4),
          "at", np.round(pts[i], 4), " centre cost", round(float(best[0, 0]), 4))


if __name__ == "__main__":
    main()
