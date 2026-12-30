#!/usr/bin/env python3
"""The dual inversion formula behind step 4 of the neighbourhood theorem.

Find nu with int_x^X nu(B) T_m(x/B) / sqrt(B^2 - x^2) dB = G(x) for G orthogonal on [0, X] to x^k,
k < m, k = m mod 2. Cormack's inversion, with its growing part removed by orthogonality, is
  (pi/2) nu(r) = G(X) e^{-m a} / sinh a + m G(r) - int_0^1 G(r y) U'_{m-1}(y) dy
                 - int_r^X G'(p) e^{-m u} / sinh u dp,     cosh u = p/r,  cosh a = X/r.
"""
import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial import Polynomial as P
from numpy.polynomial import chebyshev as Ch

ROOT = Path(__file__).resolve().parents[1]
OUT, VIS = ROOT / "results/collar_area", ROOT / "visualizations/collar_area"
X = 0.12
NODE, WT = np.polynomial.legendre.leggauss(80)


def quad(f, a, b):
    return (b - a) / 2 * (f((a + b) / 2 + (b - a) / 2 * NODE) @ WT)


def test_function(m, rim_zero, seed=0, deg=7):
    """Random polynomial G on [0, X], orthogonal to the invisible powers (and G(0) = 0 if asked)."""
    ks = list(range(m % 2, m, 2)) if m else []
    n = deg + len(ks) + 2
    # conditions on coefficients c_j of (x/X)^j
    A = [[1 / (j + k + 1) for j in range(n)] for k in ks] + ([[1.0] + [0.0] * (n - 1)] if rim_zero else [])
    c = np.random.default_rng(seed).normal(size=n)
    if A:
        A = np.array(A)
        c = c - np.linalg.pinv(A) @ (A @ c)
    G = P(c)
    y = np.linspace(0, 1, 400)
    return P(c / max(np.abs(G(y)).max(), np.abs(G.deriv()(y)).max())), ks


def nu(G, m, r):
    """nu(r) for G given as a polynomial in x / X."""
    a = math.acosh(X / r)
    dG = G.deriv()
    v = G(1.0) * math.exp(-m * a) / math.sinh(a) if a > 0 else math.inf
    if m:
        # U'_{m-1} = T''_m / m
        d = Ch.chebder([0] * m + [1], 2) / m if m > 1 else np.zeros(1)
        v += m * G(r / X) - quad(lambda y: G(r * y / X) * Ch.chebval(y, d), 0, 1)
    # p = r cosh u, dp / sinh u = r du
    v -= quad(lambda u: dG(r * np.cosh(u) / X) / X * np.exp(-m * u) * r, 0, a)
    return 2 / math.pi * v


def residual(G, m, x):
    """Relative error of the integral equation at x."""
    # B^2 = x^2 + (X^2 - x^2) sin^2 w removes both square-root singularities
    def f(w):
        B = np.sqrt(x * x + (X * X - x * x) * np.sin(w) ** 2)
        return np.array([nu(G, m, b) * math.cos(m * math.acos(x / b)) / b for b in B]) \
            * math.sqrt(X * X - x * x) * np.cos(w)
    return abs(quad(f, 0, math.pi / 2) - G(x / X))


def ratio(G, m, r):
    """|nu| / mu with mu = r / sqrt(X^2 - r^2)."""
    return abs(nu(G, m, r)) * math.sqrt(X * X - r * r) / r


def symmetric_constant(n=400, seed=0):
    """Largest int u^2 / (e int mu |I_u|) found over u with u(0) = 0 and C^1 size e, over many scales."""
    rng = np.random.default_rng(seed)
    x = np.geomspace(1e-7, 1, 1400)                    # x / X
    B = np.geomspace(1e-6, 0.9999, 260)
    t = (np.arange(200) + 0.5) * math.pi / 400
    best = 0
    for i in range(n):
        y = np.log(x)
        c, w = rng.uniform(-13, 0), rng.uniform(0.3, 4)
        s = 1 / (1 + np.exp((y - c) / w * 4))          # cut-off in scale
        u = x * s * (1 + rng.normal() * np.cos(rng.uniform(0, 5) * y + rng.uniform(0, 6)))
        if i % 2:
            u = u - x * rng.uniform(0, 1) * np.exp(2 * np.minimum(c - y, 0))
        e = np.abs(np.gradient(u, x)).max()
        I = 2 * np.interp(np.outer(B, np.sin(t)), x, u, left=0).sum(1) * (math.pi / 400)
        J = np.trapezoid(B / np.sqrt(1 - B * B) * np.abs(I), B)
        best = max(best, np.trapezoid(u * u, x) / (e * J))
    return float(best)


def main():
    res = dict(residual=0.0, rows=[])
    r = np.geomspace(1e-5, 0.999, 60) * X
    curves = {}
    for m in (0, 1, 2, 3, 4, 5, 8, 9):
        for rim_zero in (True, False):
            top, prof = 0, 0
            for seed in range(20):
                G, _ = test_function(m, rim_zero, seed)
                if seed < 2:
                    res["residual"] = max(res["residual"], *(residual(G, m, x * X)
                                                             for x in (0.05, 0.4, 0.9)))
                q = np.array([ratio(G, m, v) for v in r])
                top, prof = max(top, q.max()), np.maximum(prof, q)
            curves[m, rim_zero] = prof
            res["rows"].append(dict(m=m, rim_zero=rim_zero, largest=float(top)))
            print(m, rim_zero, f"{top:.4g}")
    res["symmetric_constant"] = symmetric_constant()
    print("residual", res["residual"], "symmetric constant", res["symmetric_constant"])
    (OUT / "inversion.json").write_text(json.dumps(res, indent=1))

    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 11, "axes.spines.top": False, "axes.spines.right": False,
                         "axes.titlelocation": "left", "axes.grid": True, "grid.color": "#ececec",
                         "axes.axisbelow": True, "axes.titlesize": 12})
    fig, ax = plt.subplots(figsize=(8.4, 5))
    for key, c, lab in (((3, False), "#f47230", "3 waves, not zero on the rim: unbounded"),
                        ((3, True), "#257de0", "3 waves, zero on the rim: bounded"),
                        ((0, True), "#00b894", "symmetric part: grows like a logarithm")):
        ax.loglog(r / X, curves[key], color=c, lw=2, label=lab)
    ax.set(xlabel="depth / largest depth", ylabel=r"largest $|\nu|/\mu$ over 20 test functions",
           title="Where the bound in step 4 holds")
    ax.legend(frameon=False)
    fig.savefig(VIS / "04_inversion.png", dpi=200, bbox_inches="tight", facecolor="white")


if __name__ == "__main__":
    main()
