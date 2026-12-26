"""Explicit area bound B(eps) for surfaces whose rim distance profiles are eps-close to the hemisphere's.

Tiles of the hemisphere are mapped by the distances (u, v) to two rim points. The image, eroded by
the profile error, must be covered by the filling. Dynamic programming picks the rows of tiles.
Floating point; every polygon area is reduced by a chord error allowance.
"""
import json
from multiprocessing import Pool

import numpy as np
from shapely import affinity
from shapely.geometry import Polygon

PI, H = np.pi, np.pi / 2
GRID = H * (1 - np.linspace(1, 0, 37) ** 1.35)  # polar angles, denser near the rim
EPS = [0, 1e-5, 3e-5, 1e-4, 2e-4, 4e-4, 7e-4, 1e-3, 1.5e-3, 2e-3, 3e-3, 4e-3, 6e-3, 1e-2, 2e-2, 4e-2, 7e-2, .1]


def shrink(eps, dmin, dmax):
    """Error of one coordinate: eps + 2 C eps^2 with C = max |cot d|, and never more than 3 eps."""
    lo, hi = dmin - 2 * eps, dmax + 2 * eps
    if lo <= 0 or hi >= PI:
        return 3 * eps
    c = max(abs(1 / np.tan(lo)), abs(1 / np.tan(hi)))
    return min(3 * eps, eps + 2 * c * eps ** 2)


def tile(t1, t2, m, k=40):
    """Image (u, v) of the tile t1 <= theta <= t2, |phi| <= pi/m (m = 1: the full cap)."""
    b = PI / m
    if m == 1:
        ph = np.linspace(-PI, PI, 8 * k, endpoint=False); th = np.full_like(ph, t2)
    else:
        ph = [np.linspace(-b, b, 2 * k + 1), np.full(k, b)]
        th = [np.full(2 * k + 1, t2), np.linspace(t2, t1, k)]
        if t1 > 0:
            ph.append(np.linspace(b, -b, 2 * k + 1)); th.append(np.full(2 * k + 1, t1))
        ph.append(np.full(k, -b)); th.append(np.linspace(t1, t2, k))
        ph, th = np.concatenate(ph), np.concatenate(th)
    u = np.arccos(np.clip(np.sin(th) * np.cos(ph), -1, 1))
    v = np.arccos(np.clip(np.sin(th) * np.sin(ph), -1, 1))
    return np.c_[u, v]


def interval_slices(P, n=25):
    """Horizontal and vertical slices of the polygon are intervals (sampled)."""
    a, b = P[:, :], np.roll(P, -1, 0)
    for i in (0, 1):
        for c in np.linspace(P[:, i].min(), P[:, i].max(), n + 2)[1:-1] + 1e-7:
            if np.count_nonzero((a[:, i] < c) != (b[:, i] < c)) > 2:
                return False
    return True


def eroded_area(P, su, sv):
    """Area of {q : q + [-su,su] x [-sv,sv] inside P}. Exact when slices of P are intervals."""
    Q = Polygon(P)
    if not Q.is_valid:
        return 0.
    R = Q
    for a in ((-su, -sv), (su, -sv), (-su, sv), (su, sv)):
        R = R.intersection(affinity.translate(Q, *a))
        if R.is_empty:
            return 0.
    d = np.linalg.norm(np.diff(P, axis=0), axis=1)
    return max(0., R.area - 1e-9 - (d ** 3).sum() / 6)  # chord-versus-arc allowance


def row(t1, t2, eps):
    best = (0., 1)
    w = t2 - t1
    base = 2 * PI * np.sin((t1 + t2) / 2) / w
    ms = {1, 2, 3, 4, 5, 6} if t1 == 0 else set()
    ms |= {int(round(base * f)) for f in (.4, .55, .75, 1, 1.35, 1.8, 2.5)}
    for m in sorted(x for x in ms if x >= (1 if t1 == 0 else 3)):
        P = tile(t1, t2, m)
        su = shrink(eps, P[:, 0].min(), P[:, 0].max())
        sv = shrink(eps, P[:, 1].min(), P[:, 1].max())
        a = eroded_area(P, su, sv) * m
        if a > best[0] and interval_slices(P):
            best = (a, m)
    return best


def solve(eps):
    n = len(GRID)
    f, prev = np.zeros(n), [None] * n
    for j in range(1, n):
        for i in range(j):
            a, m = row(GRID[i], GRID[j], eps)
            if f[i] + a > f[j]:
                f[j], prev[j] = f[i] + a, (i, m, a)
    rows, j = [], n - 1
    while j:
        i, m, a = prev[j]
        rows.append([GRID[i], GRID[j], m, a]); j = i
    return {"eps": eps, "bound": float(f[-1]), "rows": rows[::-1]}


if __name__ == "__main__":
    with Pool(2) as p:
        out = p.map(solve, EPS, chunksize=1)
    json.dump(out, open("results/metric_structures/stability.json", "w"), indent=1)
    for r in out:
        print(f"{r['eps']:.5f}  {r['bound']:.4f}  {r['bound']/2/PI:.4f}  rows={[q[2] for q in r['rows']]}")
