"""Closed formulas behind visualizations/genus_reduction. Rim length 2 pi, hemisphere 2 pi."""
import json
from pathlib import Path

import numpy as np

PI = np.pi
KNOWN = 6.0289            # GromovFillingArea/Petrie21Bound.lean, oriented fillings, any genus
OUT = Path(__file__).resolve().parents[2] / "results/genus_reduction/claims.json"


def flat_chord(s, L=1.0):
    """Distance through a flat disk of perimeter L between points an arc s apart."""
    return L / PI * np.sin(PI * s / L)


def loop_floor(area, target=2 * PI):
    """Least length of an essential two-sided loop if every lower genus needs `target`."""
    return np.sqrt(PI * np.maximum(target - area, 0))


def modulus_ceiling(delta, target=2 * PI):
    """Largest modulus of an annulus around such a loop, from the throat estimate."""
    return np.log(target / delta) / PI


def collar_modulus(h):
    """Modulus of the standard collar of a hyperbolic geodesic of length h."""
    return 2 / h * np.arctan(1 / np.sinh(h / 2))


def hyperbolic_floor(delta):
    """Least hyperbolic length allowed by modulus_ceiling (bisection; collar_modulus falls)."""
    m = modulus_ceiling(delta)
    lo, hi = 1e-6, 50.0
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if collar_modulus(mid) > m else (lo, mid)
    return hi


def torus_area(e):
    """Unit flat torus minus an open square of side 1 - e."""
    return 2 * e - e * e


def disc_floor(e):
    """Lower bound for every disc whose rim distances are at least those of that torus."""
    return ((1 - e) / 6) ** 2


def torus_min_area(x, y):
    """Least area with systole 1 in the conformal class x + iy: y over the least |m + n t|^2."""
    x, y = np.asarray(x, float), np.asarray(y, float)
    best = np.full(np.broadcast(x, y).shape, np.inf)
    for n in range(-6, 7):
        for m in range(-6, 7):
            if (m, n) != (0, 0):
                best = np.minimum(best, (m + n * x) ** 2 + (n * y) ** 2)
    return y / best


def web_tensor(angles):
    v = np.stack([np.cos(angles), np.sin(angles)])
    return v @ v.T * 2 / len(angles)


def main():
    hx, hy = 0.5, np.sqrt(3) / 2
    th = np.linspace(0, 2 * PI, 360, endpoint=False)
    h = 1e-3
    slopes = (torus_min_area(hx + h * np.cos(th), hy + h * np.sin(th)) - hy) / h
    delta = 2 * PI - KNOWN
    out = {
        "flat_cap_worst_loss_over_length": float(0.5 - flat_chord(0.5)),
        "largest_possible_delta_for_a_filling": delta,
        "largest_surgery_threshold": float(loop_floor(KNOWN)),
        "modulus_ceiling_at_that_delta": float(modulus_ceiling(delta)),
        "hyperbolic_length_floor": {str(d): float(hyperbolic_floor(d))
                                    for d in (0.25, 0.1, 0.01, 0.001)},
        "one_holed_torus_crossover_e": 1 - float(np.sqrt(36 / 37)),
        "one_holed_torus_e_0.001": [torus_area(1e-3), disc_floor(1e-3)],
        "hexagonal_torus_area": float(torus_min_area(hx, hy)),
        "hexagonal_torus_least_and_largest_slope": [float(slopes.min()), float(slopes.max())],
        "hexagonal_web_tensor": web_tensor(np.array([0, PI / 3, 2 * PI / 3])).round(12).tolist(),
    }
    OUT.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
