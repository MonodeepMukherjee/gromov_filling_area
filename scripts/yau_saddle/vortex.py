"""Embedded minimal surfaces isotopic to {Re f(z, w) = 0} in S^3, for complex polynomials f.

f is quasi-homogeneous with simple zeros, so {Re f = 0} is a smooth embedded surface: two Milnor
fibres of f glued along the link {f = 0}. Its genus is the Milnor number of f. For a homogeneous f
of degree N the link is N Hopf circles, that is N points of S^2, and the genus is (N - 1)^2.
"""
from __future__ import annotations

import math

import numpy as np

from levelset import extract, project
from remesh import quality, remesh, smooth
from s3 import flat_areas, genus, newton, residual, squared_gradient


def _pack(fz, fw, n):
    fz, fw = np.broadcast_to(fz, n), np.broadcast_to(fw, n)
    return np.stack([fz.real, -fz.imag, fw.real, -fw.imag], 1)


def homogeneous(points):
    """Re of prod_i (b_i z - a_i w), where [a_i : b_i] are given points of S^2, and its gradient."""
    p = np.asarray(points, float)
    a = np.sqrt(np.maximum((1 + p[:, 2]) / 2, 0))
    b = np.where(a > 1e-6, (p[:, 0] + 1j * p[:, 1]) / (2 * np.maximum(a, 1e-6)), 1.0)
    n = len(p)

    def parts(X):
        z, w = X[:, 0] + 1j * X[:, 1], X[:, 2] + 1j * X[:, 3]
        q = [bi * z - ai * w for ai, bi in zip(a, b)]
        pre, suf = [np.ones_like(z)], [np.ones_like(z)]
        for k in range(n):
            pre.append(pre[-1] * q[k])
            suf.append(suf[-1] * q[n - 1 - k])
        return pre, suf

    def grad(X):
        pre, suf = parts(X)
        t = [pre[i] * suf[n - 1 - i] for i in range(n)]
        return _pack(sum(b[i] * t[i] for i in range(n)), sum(-a[i] * t[i] for i in range(n)),
                     len(X))
    return (lambda X: parts(X)[0][-1].real), grad


def numeric_gradient(fun, e=1e-5):
    I = np.eye(4) * e
    return lambda X: np.stack([(fun(X + I[k]) - fun(X - I[k])) / (2 * e) for k in range(4)], 1)


def weighted(a, b, p, q, R, grow=True):
    """Re of z^a w^b (w^q - R z^p), a, b in {0, 1}, and its gradient.

    With `grow`, w^q is multiplied by a Bessel factor that is 1 on the circle w = 0 and grows like
    exp(p |w|). The sheets then flatten exponentially away from the circle, as minimal ones do."""
    from scipy.special import ive

    def fun(X):
        z, w = X[:, 0] + 1j * X[:, 1], X[:, 2] + 1j * X[:, 3]
        g, m = w ** q, z ** a * w ** b
        if not grow:
            return (m * (g - R * z ** p)).real
        x = p * np.arcsin(np.minimum(np.abs(w), 1.0)) + 1e-9
        lift = math.factorial(q) * ive(q, x) * (2 / x) ** q       # times exp(x), split evenly
        return (m * (g * lift - R * z ** p * np.exp(-x))).real
    return fun, numeric_gradient(fun)


def milnor(a, b, p, q):
    d = a * q + b * p + p * q
    return round((d / q - 1) * (d / p - 1))


def graded(hmin, hmax=.13, slope=.35, axes='w'):
    """Edge length that grows from hmin on the circle w = 0 (or z = 0, or both) up to hmax."""
    def size(X):
        rz, rw = np.hypot(X[:, 0], X[:, 1]), np.hypot(X[:, 2], X[:, 3])
        d = dict(w=rw, z=rz, both=np.minimum(rz, rw))[axes]
        return np.minimum(hmax, hmin + slope * d)
    return size


def _size(h, X):
    return h(X) if callable(h) else h


def start(fg, h, n=44):
    fun, grad = fg
    X, F = extract(fun, n)
    for _ in range(2 if callable(h) else 1):
        X, F = remesh(X, F, _size(h, X))
        X = project(X, fun, grad)
    return X, F


def relax(X, F, h, soft=0.0, verbose=False):
    """From a rough surface to a minimal one: Newton, with least squares and remeshing between
    the attempts. The topology must not change."""
    g = genus(F)
    for sweep in range(5):
        try:
            X, _ = newton(X, F, 25, soft=soft)
            break
        except FloatingPointError:
            X, res = squared_gradient(X, F, 14, .15)
            X, F = remesh(X, F, _size(h, X), 4)
            if verbose:
                print('   sweep', sweep, 'residual', round(res, 4), 'V', len(X), quality(X, F))
            if genus(F) != g:
                raise FloatingPointError('the topology changed') from None
    else:
        raise FloatingPointError('no minimal surface was reached')
    for _ in range(3):
        X, F = remesh(X, F, _size(h, X), 5)
        X, hist = newton(X, F, soft=soft)
        if quality(X, F)[0] > 22:
            break
    if genus(F) != g:
        raise FloatingPointError('the topology changed')
    return X, F, hist


def scale(a, b, p, q, h, grid=None):
    """Starting functions sorted by the mean curvature of their level sets: (|2H|, R, grow)."""
    best = []
    for grow in (False, True):
        for R in (np.geomspace(.3, 30, 7) / p ** q if grid is None else grid):
            try:
                X, F = start(weighted(a, b, p, q, R, grow), h, 36)
                if genus(F) == milnor(a, b, p, q):
                    best.append((residual(X, F)[0], R, grow))
            except (AssertionError, ValueError):
                pass
    return sorted(best)


def refine(X, F, h, soft=0.0):
    """The same minimal surface on a finer mesh."""
    X, F = remesh(X, F, _size(h, X), 6)
    X, hist = newton(X, F, soft=soft)
    return X, F, hist


def polygon(n, z=0.0, turn=0.0):
    t = 2 * math.pi * np.arange(n) / n + turn
    r = math.sqrt(1 - z * z)
    return np.c_[r * np.cos(t), r * np.sin(t), np.full(n, z)]


def summary(X, F):
    from s3 import jacobi, laplace
    s, j = laplace(X, F), jacobi(X, F)
    return dict(genus=genus(F), vertices=len(X), area=float(flat_areas(X, F).sum()),
                perp=float(s['perp']), coord=[float(c) for c in s['coord']],
                violations=s['violations'], **j, residual=residual(X, F)[0],
                drift=residual(X, F)[1], min_angle=quality(X, F)[0])
