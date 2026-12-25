"""Second check of stability.json: exact erosion of finer polygons, and a point by point test.

The dynamic program erodes by intersecting four translates, which is exact only if slices of the
tile are intervals. Here the erosion is the tile minus the rectangle swept along its boundary, which
is exact for every polygon. The reported bound is the smaller of the two numbers.

A sample point q of the image is counted only if the four corners and four edge midpoints of the
error rectangle around q lie in the tile, tested with the inverse chart instead of polygons.
"""
import json

import numpy as np

import shapely
from shapely.geometry import Polygon

from stability import PI, shrink, tile


def exact_eroded_area(P, su, sv):
    A, B = P, np.roll(P, -1, 0)
    off = np.array([[-su, -sv], [su, -sv], [su, sv], [-su, sv]])
    pts = np.concatenate([A[:, None] + off, B[:, None] + off], 1)
    swept = shapely.convex_hull(shapely.multipoints(pts))
    d = np.linalg.norm(B - A, axis=1)
    Q = Polygon(P)
    assert Q.is_valid
    left = Q.area if su == 0 else Q.difference(shapely.union_all(swept)).area
    return max(0., left - 1e-9 - (d ** 3).sum() / 6)


def inside(u, v, t1, t2, m):
    x, y = np.cos(u), np.cos(v)
    r2 = x * x + y * y
    ok = (r2 <= np.sin(t2) ** 2) & (r2 >= np.sin(t1) ** 2) & (np.abs(u - PI / 2) <= PI / 2) & (v >= 0)
    return ok if m == 1 else ok & (np.abs(np.arctan2(y, x)) <= PI / m)


rng = np.random.default_rng(1)
out = json.load(open("results/metric_structures/stability.json"))
for r in out:
    fine = mc = var = 0.
    for t1, t2, m, a in r["rows"]:
        if a == 0:
            continue
        P = tile(t1, t2, m, 120)
        lo, hi = P.min(0), P.max(0)
        su, sv = (shrink(r["eps"], lo[i], hi[i]) for i in (0, 1))
        fine += m * exact_eroded_area(P, su, sv)
        n = 200_000
        u, v = (lo[i] + (hi[i] - lo[i]) * rng.random(n) for i in (0, 1))
        ok = np.ones(n, bool)
        for i in (-1, 0, 1):
            for j in (-1, 0, 1):
                ok &= inside(u + i * su, v + j * sv, t1, t2, m)
        box = m * np.prod(hi - lo)
        mc += box * ok.mean(); var += box ** 2 * ok.var() / n
    r["fine"], r["monte_carlo"], r["mc_sigma"] = fine, mc, var ** .5
    r["certified"] = np.floor(1e3 * min(fine, r["bound"])) / 1e3
    print(f"{r['eps']:.5f} dp {r['bound']:.4f} fine {fine:.4f} mc {mc:.4f} +- {var**.5:.4f}")
    assert abs(fine - r["bound"]) < 2e-3 and abs(mc - fine) < 5 * var ** .5 + 1e-3
json.dump(out, open("results/metric_structures/stability.json", "w"), indent=1)
good = [r["eps"] for r in out if r["certified"] > 6.0289]
print("beats 6.0289 up to eps =", max(good))
