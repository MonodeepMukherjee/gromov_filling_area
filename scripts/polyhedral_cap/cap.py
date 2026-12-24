"""The pyramid in l-infinity^3 that was proposed as a counterexample, with exact distances.

Everything is measured from the coordinates of the proposal. R = pi/4 is the half side of the base.
"""
from __future__ import annotations

import math

import numpy as np

PI = math.pi
R = PI / 4
CORNERS = R * np.array([[1, 1, 0], [-1, 1, 0], [-1, -1, 0], [1, -1, 0]], float)
APEX = np.array([0, 0, R])


def norm(v, p=math.inf):
    return np.linalg.norm(v, ord=p, axis=-1)


def rim(s):
    """The rim by arc length s in [0, 2 pi), from the corner (R, R, 0)."""
    u = np.mod(np.asarray(s, float), 2 * PI) / (PI / 2)
    k = np.minimum(u.astype(int), 3)
    t = (u - k)[..., None]
    return CORNERS[k] * (1 - t) + CORNERS[(k + 1) % 4] * t


def arc(s, t):
    """Distance on the circle of length 2 pi."""
    d = np.mod(np.asarray(s, float) - t, 2 * PI)
    return np.minimum(d, 2 * PI - d)


def lift(xy):
    """Point of the pyramid above (x, y)."""
    xy = np.asarray(xy, float)
    return np.concatenate([xy, (R - np.abs(xy).max(-1))[..., None]], -1)


def euclid_area(*pts):
    """Euclidean area of a planar convex polygon in space."""
    p = np.array(pts, float)
    c = sum(np.cross(p[i] - p[0], p[i + 1] - p[0]) for i in range(1, len(p) - 1))
    return float(np.linalg.norm(c)) / 2


# the slice of the unit cube by the plane y + z = 0 of one face
SLICE = np.array([[1, 1, -1], [-1, 1, -1], [-1, -1, 1], [1, -1, 1]], float)


def face_area():
    """Busemann-Hausdorff area of one face: pi / |slice| times its Euclidean area."""
    return PI / euclid_area(*SLICE) * euclid_area(CORNERS[0], CORNERS[1], APEX)


def bh_area(d):
    """Busemann-Hausdorff area of the pyramid whose opposite rim points are d apart."""
    return PI / 4 * d ** 2


def ht_area(d):
    """Holmes-Thompson area of the same pyramid."""
    return 2 / PI * d ** 2
