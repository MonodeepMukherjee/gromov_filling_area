"""Conformal maps of one wedge of the 14-gon, and the densities of the canonical metrics.

The mirror lines through the centre cut the 14-gon into 14 triangles O A B with angles pi/7.
The upper half plane x maps onto one of them, with x = 0, 1, infinity going to O, A, B:

    hyperbolic triangle in the unit disc   w = K x^{1/7} F(3/7,4/7;8/7;x) / F(2/7,3/7;6/7;x)
    flat triangle, |OA| = |OB| = 1         z = C x^{1/7} F(1/7,4/7;8/7;x)

Hence the flat 14-gon with the same side pairing is conformal to the hyperbolic surface, and the
finite-element code works on that flat surface.  In the coordinate x the holomorphic one-forms are
x^{-a/7} (1-x)^{-b/7} dx with a + b + c = 14, so the Bergman metric and Calabi's flat metric
(the sixth root of the Hessian of the canonical quartic) are explicit.

    python3 conformal.py      prints the accuracy checks
"""
import math
from functools import lru_cache

import mpmath as mp
import numpy as np
from scipy.special import gamma as G

from surface import AP, PI, RC

S = 1 / 7
X0 = complex(.5, math.sqrt(3) / 2)
TC = math.tanh(RC / 2)
KAP = TC * G(5 * S) * G(6 * S) / (G(8 * S) * G(3 * S))
CZ = G(4 * S) / (G(8 * S) * G(3 * S))
CORNER_A, CORNER_B = TC + 0j, TC * np.exp(1j * PI / 7)
# exponents (a, b) of the holomorphic one-forms x^{-a/7} (1-x)^{-b/7} dx
FORMS = {3: ((4, 4), (5, 5), (6, 6)), 5: ((3, 6), (5, 3), (6, 5)), 7: ((2, 6), (4, 5), (6, 4))}


# ------------------------------------------------------------------------- hypergeometric function
def _horner(co, y):
    out = np.zeros_like(y) + co[-1]
    for c in co[-2::-1]:
        out = out * y + c
    return out


@lru_cache(None)
def _taylor(a, b, c, n=130):
    """Taylor coefficients of 2F1 at 0 and at exp(i pi/3) (from the differential equation)."""
    t = [1.0]
    for k in range(n):
        t.append(t[-1] * (a + k) * (b + k) / ((c + k) * (1 + k)))
    u = [complex(mp.hyp2f1(a, b, c, mp.mpc(X0))),
         complex(mp.mpf(a) * b / c * mp.hyp2f1(a + 1, b + 1, c + 1, mp.mpc(X0)))]
    p0, p1, q0, q1 = X0 * (1 - X0), 1 - 2 * X0, c - (a + b + 1) * X0, -(a + b + 1)
    for k in range(n):
        u.append(-(((k + 1) * k * p1 + (k + 1) * q0) * u[k + 1]
                   + (-k * (k - 1) + k * q1 - a * b) * u[k]) / ((k + 2) * (k + 1) * p0))
    return np.array(t), np.array(u)


def hyp2f1(a, b, c, x):
    """2F1 on |x| <= 1, |x| <= |1-x|.  (scipy's complex version is wrong near exp(i pi/3).)"""
    x = np.asarray(x, complex)
    lo = x.imag < 0
    y = np.atleast_1d(np.where(lo, np.conj(x), x))
    out = np.empty_like(y)
    m0 = np.abs(y) <= .6
    m1 = ~m0 & (y.real <= 0)
    m2 = ~m0 & ~m1
    out[m0] = _horner(_taylor(a, b, c)[0], y[m0])
    out[m1] = (1 - y[m1]) ** (-a) * _horner(_taylor(a, c - b, c)[0], y[m1] / (y[m1] - 1))
    out[m2] = _horner(_taylor(a, b, c)[1], y[m2] - X0)
    out = out.reshape(x.shape)
    return np.where(lo, np.conj(out), out)


def pw(x, a):
    """x^a with arg x in [0, pi]."""
    x = np.asarray(x, complex)
    return np.abs(x) ** a * np.exp(1j * a * np.arctan2(np.maximum(x.imag, 0.) + 0., x.real))


def _pwc(x, a):
    """x^a for x in the closed lower half plane, arg x in [-pi, 0]."""
    return np.conj(pw(np.conj(x), a))


# ------------------------------------------------------------------------------ hyperbolic wedge
def w_of(x):
    """Disc coordinate, for x in the chart |x| <= 1, |x| <= |1-x| around the centre."""
    return KAP * pw(x, S) * hyp2f1(3 * S, 4 * S, 8 * S, x) / hyp2f1(2 * S, 3 * S, 6 * S, x)


def dw_of(x):
    return KAP * S * pw(x, S - 1) * _pwc(1 - x, S - 1) / hyp2f1(2 * S, 3 * S, 6 * S, x) ** 2


def _to_origin(p):
    n = math.sqrt(1 - abs(p) ** 2)
    return np.array([[1 / n, -p / n], [-np.conj(p) / n, 1 / n]])


def _mob(m, z):
    return (m[0, 0] * z + m[0, 1]) / (m[1, 0] * z + m[1, 1])


def _rotation():
    """The isometry O -> A -> B -> O of the equilateral wedge."""
    t = np.linalg.inv(_to_origin(CORNER_A))
    u = np.exp(.5j * np.angle(_mob(np.linalg.inv(t), CORNER_B) / CORNER_A))
    return t @ np.array([[u, 0], [0, 1 / u]])


RHO = _rotation()
RHO_INV = np.linalg.inv(RHO)


def x_of_w(w):
    """Inverse of the hyperbolic map on the closed wedge 0 <= arg w <= pi/7; also the residual."""
    w = np.asarray(w, complex)
    d = np.stack([np.abs((w - p) / (1 - np.conj(p) * w)) for p in (0, CORNER_A, CORNER_B)])
    j = d.argmin(0)
    v = np.where(j == 0, w, np.where(j == 1, _mob(RHO_INV, w), _mob(RHO, w)))
    y = (v / KAP) ** 7
    x = y - y ** 2 / 2
    x = np.where(np.abs(x) > 1, x / np.maximum(np.abs(x), 1e-300), x)
    x = x.real + 1j * np.maximum(x.imag, 0)
    for _ in range(40):
        with np.errstate(all='ignore'):
            step = (w_of(x) - v) / dw_of(x)
        step = np.where(np.isfinite(step), step, 0)
        x = x - step
        x = x.real + 1j * np.maximum(x.imag, 0)
        if np.abs(step).max() < 1e-15:
            break
    res = np.abs(w_of(x) - v).max()
    with np.errstate(all='ignore'):
        return np.where(j == 0, x, np.where(j == 1, 1 / (1 - x), 1 - 1 / x)), res


# ------------------------------------------------------------------------------------ flat wedge
def z_of(x):
    """Flat coordinate of the wedge with corners 0, 1, exp(i pi/7), for any x in the half plane."""
    x = np.asarray(x, complex)
    out = np.empty_like(x)
    a, b = np.abs(x), np.abs(1 - x)
    m0 = (a <= b) & (a <= 1)
    m1 = (b < a) & (b <= 1) & ~m0
    m2 = ~m0 & ~m1
    out[m0] = CZ * pw(x[m0], S) * hyp2f1(S, 4 * S, 8 * S, x[m0])
    y = 1 - x[m1]
    out[m1] = 1 - CZ / 3 * _pwc(y, 3 * S) * hyp2f1(3 * S, 6 * S, 10 * S, y)
    y = 1 / x[m2]
    out[m2] = np.exp(1j * PI / 7) - CZ / 3 * np.exp(4j * PI / 7) * _pwc(y, 3 * S) \
        * hyp2f1(4 * S, 3 * S, 10 * S, y)
    return out


# ------------------------------------------------------- densities of metrics with respect to |dx|
def hyperbolic(x):
    """Curvature -1."""
    x = np.asarray(x, complex)
    a, b = np.abs(x), np.abs(1 - x)
    out = np.empty(x.shape)
    with np.errstate(all='ignore'):
        c0 = (a <= 1 + 1e-13) & (a <= b * (1 + 1e-13))
        c1 = ~c0 & (b <= 1 + 1e-13)
        for m, y, jac in ((c0, x, np.ones(x.shape)), (c1, 1 - 1 / x, 1 / a ** 2),
                          (~c0 & ~c1, 1 / (1 - x), 1 / b ** 2)):
            v = y[m]
            v = v.real + 1j * np.maximum(v.imag, 0)
            out[m] = 2 * np.abs(dw_of(v)) / (1 - np.abs(w_of(v)) ** 2) * jac[m]
    return out


def norm2(a, b):
    """Integral over the plane of |x|^{-2a/7} |1-x|^{-2b/7}."""
    p, q = -a / 7, -b / 7
    return PI * G(1 + p) * G(1 + q) * G(-1 - p - q) / (G(-p) * G(-q) * G(2 + p + q))


def bergman(x, k):
    """sqrt(sum |omega_j|^2) for an orthonormal basis of holomorphic one-forms; total area 3."""
    a, b = np.abs(x), np.abs(1 - x)
    return np.sqrt(sum(a ** (-2 * p * S) * b ** (-2 * q * S) / (7 * norm2(p, q))
                       for p, q in FORMS[k]))


def quartic(x):
    """The canonical quartic -X^3 Y + Y^3 Z + Z^3 X in the three forms (zero up to round-off), and
    the determinant of its Hessian, a section of K^6 vanishing exactly at the 24 flexes."""
    x = np.asarray(x, complex)
    p, q, r = (pw(x, -a * S) * _pwc(1 - x, -b * S) for a, b in ((6, 5), (3, 6), (5, 3)))
    xx, yy, zz, xy, yz, zx = -6 * p * q, 6 * q * r, 6 * r * p, -3 * p * p, 3 * q * q, 3 * r * r
    hess = xx * (yy * zz - yz ** 2) - xy * (xy * zz - yz * zx) + zx * (xy * yz - yy * zx)
    return -p ** 3 * q + q ** 3 * r + r ** 3 * p, hess


def calabi(x):
    """Flat metric on the Klein quartic with 24 cone points of angle 7 pi/3 (up to scale)."""
    return np.abs(quartic(x)[1]) ** (1 / 6)


def bergman_at_centre(k):
    """B = sum |omega_j(centre)|^2 in the hyperbolic disc coordinate w (metric 2|dw|/(1-|w|^2)).

    Near the centre x = (w/K)^7 (1 + ...), so only the form with a = 6 is non-zero there."""
    b = next(b for a, b in FORMS[k] if a == 6)
    return 49 / KAP ** 2 / (7 * norm2(6, b))


if __name__ == "__main__":
    rng = np.random.default_rng(0)
    worst = 0
    for _ in range(300):
        x = 2
        while abs(x) > 1 or abs(x) > abs(1 - x):
            x = complex(rng.uniform(-1, .5), rng.uniform(-1, 1))
        for abc in ((3, 4, 8), (2, 3, 6), (1, 4, 8), (3, 6, 10), (4, 3, 10)):
            a, b, c = (v * S for v in abc)
            worst = max(worst, abs(complex(mp.hyp2f1(a, b, c, x)) - complex(hyp2f1(a, b, c, x))))
    print("2F1 against mpmath, worst error", worst)
    t = np.linspace(0, PI / 7, 41)
    side = np.tanh(np.arctanh(np.tanh(AP) / np.cos(t - PI / 14)) / 2) * np.exp(1j * t)
    x, res = x_of_w(side)
    z = z_of(x) * np.exp(-1j * PI / 14)
    print("Newton residual", res, " image of the hyperbolic side is straight to",
          np.abs(z.real - math.cos(PI / 14)).max())
    x = rng.normal(size=6) * 2 + 1j * (.1 + np.abs(rng.normal(size=6)))
    print("quartic relation", np.abs(quartic(x)[0]).max())

    def curvature(f, h=1e-3):
        g = [np.log(f(x + d)) for d in (h, -h, 1j * h, -1j * h, 0)]
        return -(sum(g[:4]) - 4 * g[4]) / h ** 2 / f(x) ** 2
    print("curvature: hyperbolic", curvature(hyperbolic).round(5), " Calabi",
          curvature(calabi).round(5), "\n   Bergman (k=5)",
          curvature(lambda y: bergman(y, 5)).round(3))
    print("Bergman density at the centre", {k: round(bergman_at_centre(k), 7) for k in FORMS})
