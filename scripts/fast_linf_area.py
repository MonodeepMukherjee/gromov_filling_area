"""Vectorized mu_H^2 area of triangulated surfaces in L^inf_n (drop-in for ``surface_muh``).

``linf_multi_point_search.surface_muh`` loops over faces in Python and runs a monotone-chain
hull per face. This module computes the same quantity for all faces at once:

* each face spans ``u = p_b - p_a``, ``v = p_c - p_a``; the 2-D points ``w_i = (u_i, v_i)``
  and their negatives form a centrally symmetric set;
* the points are sorted by angle, and reflex vertices are removed in vectorized passes
  (a reflex vertex lies in the triangle ``(0, prev, next)``, so it is not extreme and can be
  dropped simultaneously with the others) until only hull vertices remain;
* the polar polygon, its area and the area gradient follow the formulas of
  ``triangle_muh`` exactly (``mu = 2 / area(polar)``).

``check()`` compares against the reference implementation.
"""

from __future__ import annotations

import numpy as np

_CROSS_TOL = 1e-15


def _next_active(act: np.ndarray) -> np.ndarray:
    """For each position, the next active position cyclically (rows independent)."""
    F, P = act.shape
    big = 4 * P
    idx = np.where(act, np.arange(P)[None, :], big)
    dbl = np.concatenate([idx, idx + P], axis=1)
    dbl = np.where(dbl >= big, big, dbl)
    # suffix minimum over positions j+1 ... of the doubled array
    rev = np.minimum.accumulate(dbl[:, ::-1], axis=1)[:, ::-1]
    nxt = np.concatenate([rev[:, 1:], np.full((F, 1), big)], axis=1)[:, :P]
    return np.where(nxt >= big, -1, nxt % P)


def _prev_active(act: np.ndarray) -> np.ndarray:
    F, P = act.shape
    rev_act = act[:, ::-1]
    nxt = _next_active(rev_act)
    out = np.where(nxt < 0, -1, P - 1 - nxt)
    return out[:, ::-1]


def surface_muh_fast(pos: np.ndarray, faces: np.ndarray, grad: bool = True):
    pos = np.asarray(pos, float)
    faces = np.asarray(faces)
    F = len(faces)
    n = pos.shape[1]
    U = pos[faces[:, 1]] - pos[faces[:, 0]]
    V = pos[faces[:, 2]] - pos[faces[:, 0]]
    uu = np.einsum("fi,fi->f", U, U)
    vv = np.einsum("fi,fi->f", V, V)
    uv = np.einsum("fi,fi->f", U, V)
    good = uu * vv - uv * uv > 1e-24 * np.maximum(uu * vv, 1e-300)
    # symmetric point set: P = 2n points per face
    px = np.concatenate([U, -U], axis=1)
    py = np.concatenate([V, -V], axis=1)
    coord = np.concatenate([np.arange(n), np.arange(n)])
    sgn = np.concatenate([np.ones(n), -np.ones(n)])
    P = 2 * n
    keep = np.hypot(px, py) > 1e-15
    ang = np.where(keep, np.arctan2(py, px), 10.0)
    order = np.argsort(ang, axis=1, kind="stable")
    px = np.take_along_axis(px, order, 1)
    py = np.take_along_axis(py, order, 1)
    keep = np.take_along_axis(keep, order, 1)
    rows = np.arange(F)[:, None]
    act = keep & good[:, None]
    # remove points that coincide (same angle, smaller radius) and reflex/collinear vertices
    for _ in range(4 * P):
        nx = _next_active(act)
        pv = _prev_active(act)
        valid = act & (nx >= 0) & (pv >= 0)
        nxc, pvc = np.maximum(nx, 0), np.maximum(pv, 0)
        ax, ay = px[rows, pvc], py[rows, pvc]
        bx, by = px, py
        cx, cy = px[rows, nxc], py[rows, nxc]
        cr = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)
        reflex = valid & (cr <= _CROSS_TOL)
        if not reflex.any():
            break
        # never drop two adjacent active vertices in the same pass (keeps the test local)
        drop = reflex & ~np.take_along_axis(reflex, nxc, 1)
        if not drop.any():
            drop = reflex & (np.cumsum(reflex, axis=1) == 1)
        act &= ~drop
    nx = np.maximum(_next_active(act), 0)
    pv = np.maximum(_prev_active(act), 0)
    hx, hy = px, py
    hnx, hny = px[rows, nx], py[rows, nx]
    D = hx * hny - hy * hnx
    Dsafe = np.where(act, D, 1.0)
    Xx = np.where(act, (hny - hy) / Dsafe, 0.0)
    Xy = np.where(act, (hx - hnx) / Dsafe, 0.0)
    Xnx, Xny = Xx[rows, nx], Xy[rows, nx]
    cross = np.where(act, Xx * Xny - Xy * Xnx, 0.0)
    area = 0.5 * np.abs(cross.sum(axis=1))
    area_safe = np.where(good, area, 1.0)
    mu = np.where(good, 2.0 / area_safe, 0.0)
    total = float(mu.sum())
    if not grad:
        return total, None
    Xpx, Xpy = Xx[rows, pv], Xy[rows, pv]
    L = np.hypot(Xx - Xpx, Xy - Xpy)
    hn = np.hypot(hx, hy)
    coef = np.where(act, -(L / np.where(act, hn, 1.0)) * 0.5, 0.0)
    ghx, ghy = coef * (Xx + Xpx), coef * (Xy + Xpy)
    s_sorted = np.take_along_axis(np.broadcast_to(sgn, (F, P)), order, 1)
    c_sorted = np.take_along_axis(np.broadcast_to(coord, (F, P)), order, 1)
    scale = np.where(good, -2.0 / area_safe**2, 0.0)[:, None]
    du = np.zeros((F, n))
    dv = np.zeros((F, n))
    np.add.at(du, (np.broadcast_to(rows, (F, P)), c_sorted), scale * s_sorted * ghx)
    np.add.at(dv, (np.broadcast_to(rows, (F, P)), c_sorted), scale * s_sorted * ghy)
    g = np.zeros_like(pos)
    np.add.at(g, faces[:, 1], du)
    np.add.at(g, faces[:, 2], dv)
    np.add.at(g, faces[:, 0], -(du + dv))
    return total, g


def check(n: int = 7, R: int = 4, seed: int = 0) -> dict:
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from linf_multi_point_search import (boundary_samples, disk_faces, hemisphere_positions,
                                         surface_muh)
    two_pi = 2 * np.pi
    anchors = np.arange(n) * two_pi / n
    ang = boundary_samples(anchors, max(1, round(64 / (2 * n))))
    M = len(ang)
    faces = disk_faces(M, R)
    pos = hemisphere_positions(anchors, ang, R)
    rng = np.random.default_rng(seed)
    pos[: 1 + (R - 1) * M] += 0.05 * rng.standard_normal(pos[: 1 + (R - 1) * M].shape)
    a_ref, g_ref = surface_muh(pos, faces)
    a_fast, g_fast = surface_muh_fast(pos, faces)
    return {"n": n, "area_ref": a_ref, "area_fast": a_fast,
            "area_abs_diff": abs(a_ref - a_fast),
            "grad_max_abs_diff": float(np.abs(g_ref - g_fast).max()),
            "grad_max_abs": float(np.abs(g_ref).max())}


if __name__ == "__main__":
    import json
    for n in (3, 5, 7, 13, 21):
        print(json.dumps(check(n)))
