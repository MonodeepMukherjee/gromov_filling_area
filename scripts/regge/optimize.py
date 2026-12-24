"""Minimise the area of a piecewise-flat filling under exact rim-distance constraints.

In the squared lengths x the feasible set is convex and the area is concave (see geodesic.py),
so replacing the area by its tangent plane is an upper bound.  Each step solves the linear
program "tangent area subject to tangent cuts of near-critical curves" in a trust region.
Every cut is valid for all feasible metrics on the same triangulation and is kept.

Reported score: ``area * stretch**2``, the area after rescaling until every constraint holds.
"""

from __future__ import annotations

import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

from geodesic import Geodesics, face_areas

TWO_PI = 2 * np.pi


def total_area(surf, x):
    a, g = face_areas(surf.edge, x)
    if (a <= 0).any():
        return np.inf, None, a, g
    grad = np.bincount(surf.edge, weights=g.reshape(-1), minlength=surf.n_edges)
    return a.sum(), grad, a, g


def score(surf, x, edges_only=False):
    area = total_area(surf, x)[0]
    if not np.isfinite(area):
        return np.inf, None
    try:
        geo = Geodesics(surf, x, edges_only=edges_only)
    except RuntimeError:
        return np.inf, None
    return area * max(geo.stretch, 1.0) ** 2, geo


def make_feasible(surf, x, slack=3e-3, rounds=60):
    """Grow interior edges until the rim constraints hold up to ``slack`` (the score rescales
    it away); rim edges stay at 2 pi / N.

    A constant is ADDED to every interior squared length.  Valid squared lengths form a convex
    cone containing (0, c, c) and (c, c, c), so triangles stay Euclidean (scaling would not do).
    """
    rim = surf.rim_edges()
    bump = np.ones(surf.n_edges)
    bump[rim] = 0.0
    c = 0.0
    for _ in range(rounds):
        y = x + c * bump
        geo = score(surf, y)[1]
        if geo is not None and geo.stretch < 1 + slack:
            return y
        c = max(1.25 * c, 0.02 * (TWO_PI / surf.n_rim) ** 2)
    raise ValueError("no feasible start found")


def minimize(surf, x, steps=60, floor=2e-3, radius=0.25, slack=0.12, edges_only=False, inner=4,
             tol=1e-6, budget=600.0, log=None, start_time=None):
    """Sequential LP.  ``floor`` keeps every triangle area >= floor * (2 pi / N)^2."""
    t0 = time.time() if start_time is None else start_time
    rim = surf.rim_edges()
    h2 = (TWO_PI / surf.n_rim) ** 2
    x = x.copy()
    x[rim] = h2
    best, geo = score(surf, x, edges_only)
    amin = floor * h2
    nf, ne = len(surf.faces), surf.n_edges
    fi = np.repeat(np.arange(nf), 3)
    history = [dict(step=0, t=time.time() - t0, score=best, area=total_area(surf, x)[0],
                    stretch=geo.stretch if geo else None)]
    cuts, rhs, quiet = [], [], 0

    def add_cuts(xc, gc):
        _, _, a, g = total_area(surf, xc)
        rows, r = gc.tight_paths(slack)
        blocks = [csr_matrix((g.reshape(-1), (fi, surf.edge)), shape=(nf, ne))]
        if rows:
            blocks.append(csr_matrix(np.array(rows)))
        cuts.append(vstack(blocks))
        rhs.append(np.concatenate([np.full(nf, amin), r]))
        while len(cuts) > 2 and sum(len(r) for r in rhs) > 12 * (nf + ne):
            cuts.pop(0)
            rhs.pop(0)
    add_cuts(x, geo)
    for step in range(1, steps + 1):
        grad = total_area(surf, x)[1]
        lo, hi = x * (1 - radius), x * (1 + radius)
        lo[rim] = hi[rim] = h2
        gain = 0.0
        for _ in range(inner):                      # Kelley rounds: cut, re-solve
            res = linprog(grad, A_ub=-vstack(cuts), b_ub=-np.concatenate(rhs),
                          bounds=np.stack([lo, hi], 1), method="highs")
            if res.status != 0:
                break
            for th in (1.0, 0.4):
                y = x + th * (res.x - x)
                val, gy = score(surf, y, edges_only)
                if gy is not None and val < np.inf:
                    add_cuts(y, gy)
                    if val < best - gain - 1e-10:
                        gain, keep = best - val, (y, val, gy)
            if gain > 0 and keep[2].stretch < 1 + 3e-4:
                break
        if gain > 0:
            x, best, geo = keep
        if gain > 0:
            radius = min(radius * 1.3, 0.6)
        else:
            radius *= 0.4
        history.append(dict(step=step, t=time.time() - t0, score=best,
                            area=total_area(surf, x)[0], stretch=geo.stretch))
        if log and step % 10 == 0:
            log(f"    step {step:3d} score {best:.5f} radius {radius:.1e} "
                f"t {time.time() - t0:.0f}s")
        quiet = quiet + 1 if gain < tol * best else 0
        if quiet >= 6 or radius < 1e-5 or time.time() - t0 > budget:
            break
    return x, best, history
