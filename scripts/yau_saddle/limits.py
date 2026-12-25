"""Limits of high genus: the singular minimal surfaces W(a, b) = {Re(z^a w^b) = 0}.

W(a, b) crosses itself along the circles w = 0 and z = 0. Opening up those circles by towers of
many small handles gives embedded minimal surfaces whose spectrum tends to that of W(a, b): an
eigenvalue below 2 here would produce counterexamples to Yau's conjecture of large genus.

W(a, b) is ruled by great circle arcs from one circle to the other. In the coordinates r (along
the arcs) and t its metric is dr^2 + rho^2 dt^2, rho^2 = b^2 cos^2 r + a^2 sin^2 r, and
eigenfunctions separate as g(r) e^{ikt}. At a circle all sheets meet: g is either common to the
sheets (Neumann) or vanishes (Dirichlet).
"""
from __future__ import annotations

import math

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh

PI = math.pi


def radial(k, a, b, left, right, n=200, count=3):
    """Lowest eigenvalues of -(rho g')'/rho + (k / rho)^2 g on [0, pi/2] with boundary conditions
    N or D, by quadratic finite elements on a grid refined towards both ends."""
    x = np.linspace(0, 1, n + 1)
    e = np.minimum(1.0, 3 * min(a, b) / max(a, b))         # rho varies on this scale near an end
    s = np.sinh(np.linspace(-1, 1, n + 1) * math.asinh(1 / e)) * e if a == b else None
    if s is None:                                          # refine at the end where rho is small
        s = np.sinh(x * math.asinh(1 / e)) * e
        r = s / s[-1] * PI / 2
        r = r if b <= a else PI / 2 - r[::-1]
    else:
        r = x * PI / 2
    h = np.diff(r)
    g, w = np.polynomial.legendre.leggauss(5)
    g, w = (g + 1) / 2, w / 2
    P = np.array([(2 * g - 1) * (g - 1), 4 * g * (1 - g), g * (2 * g - 1)])
    D = np.array([4 * g - 3, 4 - 8 * g, 4 * g - 1])
    rho = np.hypot(b * np.cos(r[:-1, None] + g * h[:, None]), a * np.sin(r[:-1, None] + g * h[:, None]))
    K = np.einsum('ig,jg,eg->eij', D, D, w * rho / h[:, None]) \
        + np.einsum('ig,jg,eg->eij', P, P, w * k * k / rho * h[:, None])
    M = np.einsum('ig,jg,eg->eij', P, P, w * rho * h[:, None])
    I = 2 * np.arange(n)[:, None] + np.arange(3)
    ij = np.repeat(I, 3, 1).ravel(), np.tile(I, 3).ravel()
    keep = np.arange(left == 'D', 2 * n + 1 - (right == 'D'))
    K, M = (coo_matrix((A.ravel(), ij)).tocsc()[keep][:, keep] for A in (K, M))
    return np.sort(eigsh(K, count, M, sigma=-.1, which='LM')[0])


def spectrum(a, b, top=4.5, n=200):
    """Eigenvalues of W(a, b) up to `top`, as (value, k, conditions); gcd(a, b) = 1."""
    out = []
    for k in range(int(math.sqrt(top) * max(a, b)) + 2):
        at0, at1 = k % b == 0, k % a == 0                  # can g be nonzero on the circles?
        if at0 and at1:
            same = (k // (a * b)) % 2 == 0
            cond = ['NN', 'DD'] if same else ['ND', 'DN']
        elif at0:
            cond = ['ND', 'DD']
        elif at1:
            cond = ['DN', 'DD']
        else:
            cond = ['DD', 'DD']
        for c in cond:
            for v in radial(k, a, b, *c, n=n):
                if v < top:
                    out += [(float(v), k, c)] * (1 if k == 0 else 2)
    return sorted(out)


def summary(a, b):
    """Number of eigenvalues below 2, multiplicity of 2, and the first one above."""
    s = [v for v, _, _ in spectrum(a, b)]
    below = [v for v in s if v < 2 - 1e-6]
    at = [v for v in s if abs(v - 2) <= 1e-6]
    return dict(a=a, b=b, below=len(below), at_two=len(at),
                next=min((v for v in s if v > 2 + 1e-6), default=None))
