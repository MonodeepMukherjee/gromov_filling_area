"""Cheapest constant-curvature isometric fillings of the circle, genus by genus.

Maximise the boundary length L of a curvature -1 surface subject to: every pair of boundary points
is as far apart in the surface as along the boundary. Area after rescaling is 4 pi^2 A / L^2,
A = 2 pi (2g - 1). Solved by sequential linear programming over the seam lengths.
"""
import json
import os
import sys
from multiprocessing import Pool

import numpy as np
from numba import njit
from scipy.optimize import brentq, linprog

from hexagons import antipodal, arcs, follow, positions, canonical, orthos, random_gluing, systole

PI = np.pi


def constraints(mate, x, edge, slack=1.15):
    d = x[edge]; _, _, L = orthos(mate, d, cut=.1)
    o, c, L = orthos(mate, d, cut=slack * L / 2)
    h, _ = antipodal(o, L)
    return {(int(p), int(q)): v - L / 2 for (p, q), v in zip(c, h)}, L


def ratio(mate, x, edge):
    g, L = constraints(mate, x, edge)
    # perpendiculars longer than the search cut have slack above .15 L / 2, so cap there
    return 1 + min(min(g.values(), default=9.) / (L / 2), .15), L


def feasible_scale(mate, x, edge):
    """Edge of the feasible set nearest to x on the ray t x (small seams give long rims)."""
    f = lambda t: ratio(mate, t * x, edge)[0] - 1 - 1e-9
    a, step = 1., 1.06
    if f(a) >= 0:
        while f(a / step) >= 0:
            a /= step
        a, b = a / step, a
    else:
        while f(a * step) < 0:
            a *= step
        b = a * step
    return brentq(f, a, b, xtol=1e-10) * x


def optimise(mate, steps=40, x0=None):
    mate = np.array(mate); n = len(mate)
    reps = [c for c in range(n) if c < mate[c]]
    edge = np.empty(n, int)
    for i, c in enumerate(reps):
        edge[c] = edge[mate[c]] = i
    x = feasible_scale(mate, (2 if n < 7 else 4) * np.ones(len(reps)) if x0 is None else x0, edge)
    x = x * 1.0000001
    r, L = ratio(mate, x, edge); start = L; tr = .15
    for _ in range(steps):
        g0, L0 = constraints(mate, x, edge)
        keys = [k for k, v in g0.items() if v < .25 * L0 / 2 + .5]
        J = np.zeros((len(keys), len(x))); dL = np.zeros(len(x)); h = 1e-6
        code = np.array(keys, np.int64).reshape(-1, 2)
        for j in range(len(x)):             # central differences along fixed paths
            v = []
            for y in (x - h * (np.arange(len(x)) == j), x + h * (np.arange(len(x)) == j)):
                a = arcs(y[edge]); s, Ly = positions(mate, a)
                v.append((follow(mate, y[edge], a, s, Ly, code), Ly))
            J[:, j] = (v[1][0] - v[0][0]) / 2 / h; dL[j] = (v[1][1] - v[0][1]) / 2 / h
        ok = np.isfinite(J).all(1)
        b = np.array([g0[k] for k in keys])
        res = linprog(-dL, A_ub=-J[ok], b_ub=b[ok], bounds=[(-tr, tr)] * len(x), method="highs")
        if res.status != 0:
            tr /= 2; continue
        y = np.maximum(x + res.x, .05)
        try:
            y = feasible_scale(mate, y, edge) * (1 + 1e-10)
            ry, Ly = ratio(mate, y, edge)
        except ValueError:                  # a path of 58 seams: some curve is nearly pinched
            tr /= 3; continue
        if Ly > L0 * (1 + 1e-9) and ry > 1 - 1e-7:
            x = y; tr *= 1.3
        else:
            tr /= 3
        if tr < 1e-6:
            break
    r, L = ratio(mate, x, edge)
    return x[edge], L, r, start


def brute(mate, d, n=120):
    """Independent check: min over a grid of (surface distance - rim distance), using every
    perpendicular shorter than .55 L and the hyperbolic law for two points on its two lines."""
    _, _, L = orthos(mate, d, cut=.1)
    o, _, L = orthos(mate, d, cut=.55 * L)
    return _grid(o[:, :3], L, n)


@njit(cache=True)
def _grid(o, L, n):
    worst = 1e9
    for m in range(len(o)):
        cD = np.cosh(o[m, 0])
        for sh in range(9):
            for a in range(n):
                u = a * L / n - o[m, 1] + (sh // 3 - 1) * L
                if abs(u) > .75 * L:
                    continue
                for b in range(n):
                    v = b * L / n - o[m, 2] + (sh % 3 - 1) * L
                    if abs(v) > .75 * L:
                        continue
                    rim = abs(a - b) * L / n; rim = min(rim, L - rim)
                    # both parameters run with the surface on the left, hence the plus sign
                    ch = cD * np.cosh(u) * np.cosh(v) + np.sinh(u) * np.sinh(v)
                    worst = min(worst, np.arccosh(max(ch, 1.)) - rim)
    return worst


def record(g, mate, d, L, r, start):
    k = L / (2 * PI); A = 2 * PI * (2 * g - 1); s = systole(mate, d)
    R = min(L / 2, s / 2)
    return dict(genus=g, gluing=[int(v) for v in mate], seams=[float(v) for v in d], L=float(L),
                k=float(k), K=float(-k * k), area=float(A / k ** 2), ratio=float(r),
                equal_seams_area=float(A / (start / 2 / PI) ** 2), systole=float(s / k),
                half_disc_bound=float(PI * (np.cosh(R) - 1) / k ** 2),
                grid_check=float(brute(mate, d)))


def job(args):
    """One gluing: equal seams, then `starts` more runs, alternately from random seams and from a
    perturbation of the best surface so far. Seam lengths are global coordinates on the space of
    surfaces, so any gluing can in principle reach every surface."""
    g, m, starts, seed = args
    rng = np.random.default_rng(seed); best = optimise(m, 60); first = best[3]
    edge = [c for c in range(len(m)) if c < m[c]]
    for i in range(starts):
        x0 = (4 * np.exp(rng.normal(0, .35, 6 * g - 3)) if i % 2 == 0 else
              best[0][edge] * np.exp(rng.normal(0, .12, 6 * g - 3)))
        try:
            r = optimise(m, 60, x0)
        except ValueError:                  # nearly pinched start, see optimise
            continue
        best = r if r[1] > best[1] else best
    return record(g, m, *best[:3], first)


def hop(args):
    """Improve one stored surface by random changes of some seams; a change is kept if the area
    drops."""
    g, row, starts, seed = args
    m = np.array(row["gluing"]); edge = [c for c in range(len(m)) if c < m[c]]
    rng = np.random.default_rng(1000 + seed); x, L, hits = np.array(row["seams"])[edge], row["L"], 0
    best, start = None, row["k"] * 2 * PI * np.sqrt(row["area"] / row["equal_seams_area"])
    for _ in range(starts):
        some = rng.random(len(x)) < rng.choice([.15, .4, 1.])
        try:
            r = optimise(m, 60, x * np.exp(some * rng.normal(0, rng.choice([.1, .25, .5]), len(x))))
        except ValueError:                  # nearly pinched start, see optimise
            continue
        hits += bool(abs(r[1] / L - 1) < 1e-5)
        if r[1] > L * (1 + 1e-7):
            hits = hits if r[1] < L * (1 + 1e-5) else 0
            best, x, L = r, r[0][edge], r[1]
    new = record(g, m, *best[:3], start) if best else dict(row)
    return new | {"returns": hits}          # how many changes led back to the same area


def main(g, tries, starts, top=0):
    path = f"results/spin_scalar/constant_curvature_g{g}.json"
    old = json.load(open(path)) if os.path.exists(path) else []
    if top:
        jobs = [(g, r, starts, i) for i, r in enumerate(old[:top])]
    else:
        # tries = 400 finds the full list of 9 gluings in genus 2; higher genus is a random sample
        rng = np.random.default_rng(g)
        jobs = [(g, m, starts, i) for i, m in
                enumerate(sorted({random_gluing(g, rng) for _ in range(tries)}))]
    with Pool(2) as pool:                       # two workers at most, see CLAUDE.md
        found = list(pool.imap_unordered(hop if top else job, jobs, chunksize=1))
    rows = {}                                   # best surface per gluing, earlier runs included
    for r in sorted(old + found, key=lambda r: (r["area"], -r.get("returns", -1))):
        rows.setdefault(tuple(r["gluing"]), r)
    rows = list(rows.values()); json.dump(rows, open(path, "w"), indent=0)
    b = rows[0]
    print(f"genus {g}: {len(rows)} gluings, area/2pi "
          f"{' '.join(format(r['area'] / 2 / PI, '.4f') for r in rows[:8])}, "
          f"returns {[r.get('returns') for r in rows[:8]]}, equal seams "
          f"{min(r['equal_seams_area'] for r in rows) / 2 / PI:.4f}, k {b['k']:.4f}, "
          f"systole {b['systole']:.4f}, bound/2pi {b['half_disc_bound'] / 2 / PI:.4f}, "
          f"grid {min(r['grid_check'] for r in rows):.1e}", flush=True)


if __name__ == "__main__":                      # genus, gluings, restarts [, stored rows to improve]
    main(*map(int, sys.argv[1:]))
