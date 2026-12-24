#!/usr/bin/env python3
"""The hemisphere seen by n antipodal anchor pairs, and the corrected counterexample test.

Anchors p_i = i pi/n.  The map x -> (d(x, p_i))_i sends the hemisphere to l-infinity^n and the
gradients are the unit directions to the anchors.  Its John area is H_n = int J <= 2 pi.
J(x) < 1 exactly when two neighbouring anchor directions are more than 90 degrees apart; then
J = sin(angle).  That happens in 2n lenses at the rim, so
    H_n = 2 pi - 2n int_lens (1 - sin phi) = 2 pi (1 - (4 - pi) pi / (8 n) + O(1/n^3)).
The rim map distorts distances: d_inf(p, q) >= (1 - 1/n) d(p, q), sharp for antipodal midpoints.
So a surface in l-infinity^n is a counterexample only if its John area is < 2 pi (1 - 1/n)^2.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import dblquad

from john_core import john_density

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "results" / "john"


def h_area(n):
    if n == 2:
        return math.pi ** 2 / 2          # J = |a_1 ^ a_2| and the image is a square of side pi/sqrt2
    h = math.pi / n

    def f(s, x):
        y = h - x
        return 1 - s * math.sin(h) / math.sqrt(
            (math.sin(x) ** 2 + (s * math.cos(x)) ** 2)
            * (math.sin(y) ** 2 + (s * math.cos(y)) ** 2))
    v, _ = dblquad(f, 0, h, 0, lambda x: math.sqrt(math.tan(x) * math.tan(h - x)),
                   epsabs=1e-11, epsrel=1e-11)
    return 2 * math.pi - 2 * n * v


def directions(n, lon, lat):
    """Unit gradients of d(., p_i) at a point of the hemisphere, in the (east, north) frame."""
    t = np.arange(n) * math.pi / n - lon
    v = np.stack([np.sin(t), -math.sin(lat) * np.cos(t)], 1)
    return -v / np.linalg.norm(v, axis=1, keepdims=True)


def h_area_direct(n, m=300):
    """The same area by brute force: John density at the points of a grid, no lens formula."""
    tot = 0.0
    s = (np.arange(m) + 0.5) / m
    s = s ** 2                                               # refine towards the rim, s = sin(lat)
    w = 2 * (np.arange(m) + 0.5) / m / m
    lon = (np.arange(m) + 0.5) / m * math.pi / n
    for a, wa in zip(s, w):
        for x in lon:
            tot += wa * john_density(directions(n, x, math.asin(a)))[0]
    return tot * 2 * math.pi / m


def rim_distortion(n, m=721):
    """min over rim pairs of d_inf / d, by brute force on a grid that contains the midpoints."""
    s = np.arange(2 * n * 12) * math.pi / (12 * n)
    p = np.arange(n) * math.pi / n
    d = lambda a, b: np.abs((a - b + math.pi) % (2 * math.pi) - math.pi)
    F = d(s[:, None], p[None])
    D = np.abs(F[:, None] - F[None]).max(-1)
    R = d(s[:, None], s[None])
    m = R > 1e-9
    return float((D[m] / R[m]).min())


if __name__ == "__main__":
    rows = []
    for n in [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 24, 32, 48, 64]:
        H = h_area(n)
        r = {"n": n, "hemisphere_john_area": H, "share": H / (2 * math.pi),
             "threshold": 2 * math.pi * (1 - 1 / n) ** 2,
             "asymptotic": 2 * math.pi * (1 - (4 - math.pi) * math.pi / (8 * n))}
        if n <= 12:
            r["rim_distortion"] = rim_distortion(n)
            assert abs(r["rim_distortion"] - (1 - 1 / n)) < 1e-9
        if n in (2, 3, 5, 8):
            r["direct"] = h_area_direct(n)
        rows.append(r)
        print({k: round(v, 5) for k, v in r.items()}, flush=True)
    (OUT / "hemisphere.json").write_text(json.dumps(rows, indent=1) + "\n")
