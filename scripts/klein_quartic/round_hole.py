"""Hyperbolic metric with a round hole: exact shortcuts, and a scan over all puncture positions.

Remove the disc of radius r around p from a closed hyperbolic surface of genus g.  A geodesic loop
at p of length l whose ends leave p at angle Theta in [0, pi] gives chords of the hole's boundary:
the chord that hits the boundary delta further out on both sides has length L with

    sinh(L/2) = sinh(l/2) cosh r - cosh(l/2) sinh r cos(delta)

and joins boundary points at angle Theta + 2 delta, 0 <= delta <= min((pi-Theta)/2,
arccos(tanh(l/2) tanh r)).  A chord that meets another copy of the hole does not exist on the
punctured surface; the path around that copy splits into two boundary chords, which are covered
by other loops, so such chords are skipped.  With lambda = min(sinh r, min L/(Theta + 2 delta))
the scaled surface has boundary length 2 pi and no shortcuts, and its cost is

    rho = Area / (2 pi lambda^2) = (2g - 1 - cosh r) / lambda^2 .

    python3 round_hole.py          writes results/klein_quartic/round_hole.json
"""
import json
import math
from pathlib import Path

import numba as nb
import numpy as np

from surface import PI, elements

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "results" / "klein_quartic"
R_IN = math.acosh(math.cos(PI / 3) / math.sin(PI / 7))                    # heptagon inradius
R_OUT = math.acosh(1 / (math.tan(PI / 7) * math.tan(PI / 3)))            # heptagon circumradius


@nb.njit(cache=True)
def _loop(a, b, p):
    """The deck transformation [[a, b], [b*, a*]] seen from p: image of p, direction of the end."""
    n = 1 - abs(p) ** 2
    c = (a + b * np.conj(p) - p * np.conj(b) - p * np.conj(a) * np.conj(p)) / n
    d = (a * p + b - p * np.conj(b) * p - p * np.conj(a)) / n
    return d / np.conj(c), -d / c


@nb.njit(cache=True)
def _lift(z):
    n = 1 - abs(z) ** 2
    return (1 + abs(z) ** 2) / n, 2 * z.real / n, 2 * z.imag / n


@nb.njit(cache=True)
def _free(z1, z2, img, m, skip, r):
    """Does the geodesic segment z1 z2 stay at distance >= r from all copies of the puncture?"""
    x, y = _lift(z1), _lift(z2)
    n0 = -(x[1] * y[2] - x[2] * y[1])                       # Lorentz normal of the geodesic
    n1 = -(x[0] * y[2] - x[2] * y[0])
    n2 = x[0] * y[1] - x[1] * y[0]
    q = math.sqrt(max(n1 * n1 + n2 * n2 - n0 * n0, 1e-300))
    n0, n1, n2 = n0 / q, n1 / q, n2 / q
    cxy = x[0] * y[0] - x[1] * y[1] - x[2] * y[2]
    sr = math.sinh(r) * (1 - 1e-9)
    for j in range(m):
        if j == skip:
            continue
        c = _lift(img[j])
        h = -c[0] * n0 + c[1] * n1 + c[2] * n2
        if abs(h) < sr:
            p0, p1, p2 = c[0] - h * n0, c[1] - h * n1, c[2] - h * n2
            q = math.sqrt(p0 * p0 - p1 * p1 - p2 * p2)
            if max(p0 * x[0] - p1 * x[1] - p2 * x[2], p0 * y[0] - p1 * y[1] - p2 * y[2]) < q * cxy:
                return False
    return True


@nb.njit(cache=True)
def _lam(r, length, angle, sign, img, m, nd):
    best, rho = math.sinh(r), math.tanh(r / 2)
    for i in range(m):                                      # loops are sorted by length
        if length[i] - 2 * r >= best * math.pi:
            break
        lim = min((math.pi - angle[i]) / 2, math.acos(math.tanh(length[i] / 2) * math.tanh(r)))
        s1 = math.sinh(length[i] / 2) * math.cosh(r)
        s2 = math.cosh(length[i] / 2) * math.sinh(r)
        u = img[i] / abs(img[i])
        for j in range(nd + 1):
            d = lim * j / nd
            q = s1 - s2 * math.cos(d)
            if q <= 0:
                return 0.
            if angle[i] + 2 * d > 0 and 2 * math.asinh(q) < best * (angle[i] + 2 * d):
                z = rho * np.exp(1j * sign[i] * d)          # in the frame where the loop is real
                mid = math.tanh(length[i] / 4)
                v = -np.conj((z - mid) / (1 - mid * z))     # reflect in the bisector
                if _free(u * z, u * (v + mid) / (1 + mid * v), img, m, i, r):
                    best = 2 * math.asinh(q) / (angle[i] + 2 * d)
    return best


@nb.njit(cache=True)
def _loops(a, b, p, cut):
    """Loops at p shorter than cut: length, end angle, turning side, image of p; sorted."""
    n, m = len(a), 0
    length, angle, sign = np.empty(n), np.empty(n), np.empty(n)
    img = np.empty(n, np.complex128)
    for i in range(n):
        w, v = _loop(a[i], b[i], p)
        x = 2 * math.atanh(min(abs(w), 1 - 1e-15))
        if x < cut:
            t = np.angle(v * np.conj(w))
            length[m], angle[m], sign[m], img[m] = x, abs(t), -1. if t > 0 else 1., w
            m += 1
    o = np.argsort(length[:m])
    return length[:m][o], angle[:m][o], sign[:m][o], img[:m][o], m


@nb.njit(cache=True)
def _best(a, b, p, g, nr=48, nd=24):
    """Best hole radius at p: (cost, r, lambda)."""
    length, angle, sign, img, m = _loops(a, b, p, 6.2)
    lo, hi = .25, length[:m].min() / 2 * .98
    rb, vb, lb = 0., 1e9, 0.
    for it in range(4):
        for i in range(nr + 1):
            r = lo + (hi - lo) * i / nr
            x = _lam(r, length, angle, sign, img, m, nd * (1 + 7 * (it >= 2)))
            if x > 0:
                v = (2 * g - 1 - math.cosh(r)) / (x * x)
                if v < vb:
                    rb, vb, lb = r, v, x
        h = (hi - lo) / nr
        lo, hi = rb - 1.5 * h, rb + 1.5 * h
    return vb, rb, lb


@nb.njit(cache=True)
def _many(a, b, pts, g):
    out = np.empty((len(pts), 3))
    for i in range(len(pts)):
        out[i] = _best(a, b, pts[i], g)
    return out


def deck(k, reach):
    e = elements(k, 6.2 + 2 * reach)
    return e[:, 0, 0].copy(), e[:, 0, 1].copy()


def cost_at(k, p, r, g=3):
    """(cost, lambda) for the hole of radius r around the point p of the unit disc."""
    a, b = deck(k, 2 * math.atanh(abs(p)))
    length, angle, sign, img, m = _loops(a, b, complex(p), 6.2)
    x = _lam(r, length, angle, sign, img, m, 2000)
    return (2 * g - 1 - math.cosh(r)) / x ** 2, x


def best_at(k, pts, g=3):
    pts = np.atleast_1d(np.asarray(pts, complex))
    return _many(*deck(k, 2 * math.atanh(np.abs(pts).max())), pts, g)


if __name__ == "__main__":
    rng, res = np.random.default_rng(1), {}
    special = {"heptagon centre (order 7)": 0, "heptagon vertex (order 3)":
               math.tanh(R_OUT / 2) * np.exp(3j * PI / 14),
               "edge midpoint (order 2)": math.tanh(R_IN / 2) * np.exp(1j * PI / 14)}
    for name, p in special.items():
        c, r, x = best_at(5, p)[0]
        res[name] = {"cost": c, "hole_radius": r, "lambda": x}
    for k, reach, label in ((5, .63, "Klein quartic"), (3, 2.9, "Wiman curve")):
        rad = np.arccosh(1 + rng.random(6000) * (math.cosh(reach) - 1))
        pts = np.tanh(rad / 2) * np.exp(2j * PI * rng.random(6000))
        pts[0] = 0
        o = best_at(k, pts)
        i, j = o[:, 0].argmin(), o[:, 0].argmax()
        res[label + ", 6000 punctures"] = {
            "best_cost": o[i, 0], "best_hole_radius": o[i, 1], "best_is_centre": bool(i == 0),
            "worst_cost": o[j, 0], "median_cost": float(np.median(o[:, 0]))}
    c, r, x = best_at(7, 0)[0]
    res["Wiman curve at a Weierstrass point"] = {"cost": c, "hole_radius": r, "lambda": x}
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "round_hole.json").write_text(json.dumps(res, indent=1) + "\n")
    print(json.dumps(res, indent=1))
