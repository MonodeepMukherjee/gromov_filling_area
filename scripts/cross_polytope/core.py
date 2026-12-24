#!/usr/bin/env python3
"""Surfaces in l1^n: exact area densities, flat slices of the cross-polytope, and the lune dome.

A linear map R^2 -> l1^n with rows a_1, ..., a_n pulls the l1 norm back to N(v) = sum |<a_i, v>|.
Its unit ball B is a slice of the cross-polytope (a polygon with at most 2n sides), and its polar
is the zonogon Z = sum [-a_i, a_i].  With area(Z) = 4 sum_{i<j} |a_i ^ a_j| the densities are

    Busemann-Hausdorff  BH = pi / area(B),      Holmes-Thompson  HT = (4/pi) sum_{i<j} |a_i ^ a_j|.

So HT area is 4/pi times the sum of the areas of the shadows on the coordinate planes.
Blaschke-Santalo, area(B) area(Z) <= pi^2, gives HT <= BH.
"""
from __future__ import annotations

from math import pi
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
RES = ROOT / "results" / "cross_polytope"


def unit_ball(A):
    """Vertices (..., 2n, 2) of {v : sum |<a_i, v>| <= 1}, in angular order.

    Rows (..., n, 2) must span the plane.  Zero rows give repeated vertices."""
    A = np.asarray(A, float)
    d = np.stack([-A[..., 1], A[..., 0]], -1)
    size = np.linalg.norm(d, axis=-1)
    small = size <= 1e-13 * size.max(-1, keepdims=True)
    flip = (d[..., 1] < 0) | ((d[..., 1] == 0) & (d[..., 0] < 0))
    d = np.where(flip[..., None], -d, d)
    # a zero row has no kink: replace its direction by that of the largest row
    big = np.take_along_axis(d, size.argmax(-1)[..., None, None], -2)
    d = np.where(small[..., None], big, d)
    d = d / np.linalg.norm(d, axis=-1, keepdims=True)
    o = np.argsort(np.arctan2(d[..., 1], d[..., 0]), -1)
    d = np.take_along_axis(d, o[..., None], -2)
    p = d / np.abs(np.einsum("...kc,...ic->...ki", d, A)).sum(-1)[..., None]
    return np.concatenate([p, -p], -2)


def polygon_area(p):
    q = np.roll(p, -1, -2)
    return np.abs((p[..., 0] * q[..., 1] - p[..., 1] * q[..., 0]).sum(-1)) / 2


def bh_density(A):
    return pi / polygon_area(unit_ball(A))


def ht_density(A):
    A = np.asarray(A, float)
    w = A[..., :, None, 0] * A[..., None, :, 1] - A[..., :, None, 1] * A[..., None, :, 0]
    return 2 * np.abs(w).sum((-1, -2)) / pi


def norm(A, v):
    return np.abs(np.einsum("...ic,...c->...i", A, v)).sum(-1)


def self_perimeter(A):
    """Length of the boundary of the unit ball, measured in its own norm (between 6 and 8)."""
    p = unit_ball(A)
    return norm(np.asarray(A)[..., None, :, :], np.roll(p, -1, -2) - p).sum(-1)


def regular_slice(n):
    """The plane in R^n tilted equally to all axes, as an isometric embedding of the plane."""
    t = np.arange(n) * pi / n
    return np.sqrt(2 / n) * np.stack([np.cos(t), np.sin(t)], 1)


def rim(n, s):
    """The rim curve in l1^n: coordinate i climbs from 0 to pi/n while s crosses
    [i pi/n, (i+1) pi/n] and descends half a turn later.  It has speed 1."""
    e = pi / n
    x = np.mod(np.asarray(s, float)[..., None] - e * np.arange(n), 2 * pi)
    return np.clip(x, 0, e) - np.clip(x - pi, 0, e)


def dome(n, th, ps):
    """The lune dome D_n: hemisphere -> l1^n, th = distance from the pole, ps = longitude.

    Coordinate i is the measure of the great circles with normal in the i-th lune that separate p
    from a base point.  It equals (pi/n + s_{i+1} - s_i) / 2, with s_i(p) the signed distance from
    p to the great circle whose normal is the rim point of longitude i pi/n.  D_n is 1-Lipschitz, and its rim is rim(n, .)."""
    x = np.arange(n + 1) * pi / n - np.asarray(ps, float)[..., None]
    s = np.arcsin(np.clip(np.sin(th)[..., None] * np.cos(x), -1, 1))
    return (pi / n + np.diff(s, axis=-1)) / 2


def dome_rows(n, th, ps):
    """Rows of the differential of D_n in the orthonormal frame (d/dth, d/dps / sin th)."""
    x = np.arange(n + 1) * pi / n - np.asarray(ps, float)[..., None]
    st, ct = np.sin(th)[..., None], np.cos(th)[..., None]
    q = np.sqrt(ct ** 2 + (st * np.sin(x)) ** 2)
    return np.stack([np.diff(ct * np.cos(x) / q, axis=-1), np.diff(np.sin(x) / q, axis=-1)],
                    -1) / 2


def dome_area(n, m=160, k=64):
    """(BH, HT) area of D_n.  Nodes are graded towards the rim and the lune boundaries, where
    the differential varies fastest."""
    g, w = np.polynomial.legendre.leggauss(m)
    u, w = (g + 1) / 2, w / 2
    th, wt = pi / 2 * (1 - u ** 3), pi / 2 * 3 * u ** 2 * w
    g, w = np.polynomial.legendre.leggauss(k)
    u, w = (g + 1) / 2, w / 2                        # smoothstep: dense at both ends
    # half a lune is enough by symmetry; for odd n its far side is singular as well
    ps, wp = pi / (2 * n) * u ** 2 * (3 - 2 * u), pi / (2 * n) * 6 * u * (1 - u) * w
    bh = ht = 0.0
    for t, a in zip(th, wt):
        A = dome_rows(n, np.full(k, t), ps)
        bh += a * np.sin(t) * (bh_density(A) @ wp) * 4 * n
        ht += a * np.sin(t) * (ht_density(A) @ wp) * 4 * n
    return bh, ht


def floor(n):
    """Every compact surface in l1^n with rim rim(n, .) has HT area at least this."""
    return 2 * pi * (1 - 1 / n)
