"""Attack on the filling area bound with the Bolza surface (genus 2) as the filling.

The Bolza surface is the regular octagon with opposite sides glued, equivalently y^2 = x^5 - x.
Remove a round hole of hyperbolic radius r from the hyperbolic (curvature -1) Bolza surface and
rescale until no shortcut joins two points of the rim.  Two sided bounds for the cost
rho = Area / (2 pi lambda^2), in units of the hemisphere:

  upper  the exact cost of the scaled round-hole metric (round_hole.py formula, genus 2)
  lower  the first-mode handle inequality of handle_cost.py,
         Area >= 14 zeta(3)/pi + (32/pi) x_1/(1 - x_1),  valid when x_1 < 1, where
         x_1 = pi B s^2, s = tanh(r/2), B = |lambda'(0)|^2 / Area_flat

The hole at the centre of the octagon is a Weierstrass point (the rotation by one side is an
automorphism of order 8 that fixes it), so only the holomorphic form dz/sqrt(A) contributes to
the first mode.  The flat coordinate z of the octagon with circumradius 1 is holomorphic,
Area_flat = 2 sqrt 2, and lambda = dz/dw at the centre is computed by octagon.flat_of_disc.

    python3 ../memguard.py --max-gb 3 -- ../../.venv/bin/python3 bolza_attack.py
writes results/bolza/bolza_attack.json.
"""
import json
import math
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / "scripts" / "klein_quartic"))
import octagon as oc  # noqa: E402
from handle_cost import CLZ, X_MAX  # noqa: E402
from round_hole import _loops, _lam, _many  # noqa: E402

PI = math.pi
G = 2                                                      # genus of the Bolza surface
AREA_FLAT = 2 * math.sqrt(2)                               # regular octagon, circumradius 1
OUT = oc.ROOT / "results" / "bolza"


def centre_data():
    t = 1e-4
    z, _ = oc.flat_of_disc(np.array([t * np.exp(.2j)]))
    lam = (z[0] / (t * np.exp(.2j))).real
    return lam, lam ** 2 / AREA_FLAT


def first_mode(r, B):
    s = math.tanh(r / 2)
    return PI * B * s * s


def lower(x):
    return CLZ + 32 / PI * x / (1 - x) if x < 1 else None


def upper(r):
    e = oc.deck(oc.GLUE["bolza"], 6.0)
    a, b = e[:, 0, 0].copy(), e[:, 0, 1].copy()
    lam = _lam(r, *_loops(a, b, 0j, 6.2), 2000)
    # lam = 0: the hole overlaps its own image (r > half the systole, 1.53), no metric exists
    return (2 * G - 1 - math.cosh(r)) / lam ** 2 if lam > 0 else float("inf")


def inside_octagon(z):
    """Points of the unit disc inside the regular octagon with centre 0 (hyperboloid half-planes)."""
    z = np.asarray(z, complex)
    n = 1 - np.abs(z) ** 2
    x0, x1, x2 = (1 + np.abs(z) ** 2) / n, 2 * z.real / n, 2 * z.imag / n
    ok = np.ones(z.shape, bool)
    for k in range(8):
        th = PI / 8 + k * PI / 4
        ok &= -math.sinh(oc.AP) * x0 - math.cosh(oc.AP) * (math.cos(th) * x1 + math.sin(th) * x2) < 0
    return ok


def fundamental_points(n, seed=0):
    """Sample of the octagon's wedge 0 <= arg <= pi/4 (one eighth of the surface), plus the centre."""
    rng = np.random.default_rng(seed)
    z = np.sqrt(rng.random(20 * n)) * oc.TC * np.exp(1j * rng.uniform(0, PI / 4, 20 * n))
    z = z[inside_octagon(z)][:n]
    return np.concatenate([[0j], z])


def main():
    lam, B = centre_data()
    OUT.mkdir(parents=True, exist_ok=True)
    rows = []
    for r in np.linspace(.1, 2.0, 39):
        x = first_mode(r, B)
        rows.append({"r": float(r), "x1": x, "lower": lower(x), "upper": upper(float(r))})
    r_star = 2 * math.atanh(math.sqrt(X_MAX / (PI * B)))

    # position scan over one fundamental octagon: optimal round hole at each point
    pts = fundamental_points(400)
    e = oc.deck(oc.GLUE["bolza"], 6.2 + 2 * math.atanh(np.abs(pts).max()))
    a, b = e[:, 0, 0].copy(), e[:, 0, 1].copy()
    best = _many(a, b, pts, G)
    grid = {"pts_re": pts.real.tolist(), "pts_im": pts.imag.tolist(),
            "cost": best[:, 0].tolist(), "hole_radius": best[:, 1].tolist()}
    res = {"lambda_centre": lam, "B_centre": B, "area_flat": AREA_FLAT,
           "x1_coefficient_pi_B": PI * B, "r_star_excluded_from_centre": r_star,
           "X_MAX": X_MAX, "scan": rows,
           "positions": {"min_cost": float(best[:, 0].min()),
                         "at": [float(pts[best[:, 0].argmin()].real),
                                float(pts[best[:, 0].argmin()].imag)],
                         "hole_radius": float(best[:, 1][best[:, 0].argmin()]),
                         "centre_cost": float(best[-1, 0]), "n": len(pts)},
           "grid": grid}
    (OUT / "bolza_attack.json").write_text(json.dumps(res, indent=1) + "\n")
    print(f"lambda={lam:.6f} B={B:.6f} pi*B={PI*B:.5f}  r* (centre excluded above) = {r_star:.4f}")
    print("min over positions: cost", best[:, 0].min(), "hole r", best[:, 1][best[:, 0].argmin()],
          "centre cost", best[-1, 0])
    for row in rows[::6]:
        print({k: (round(v, 4) if isinstance(v, float) else v) for k, v in row.items()})


if __name__ == "__main__":
    main()
