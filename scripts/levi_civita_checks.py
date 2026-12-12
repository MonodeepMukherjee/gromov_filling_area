"""Levi-Civita checks for conformal disk fillings e^{2u}(dx^2+dy^2).

1. Symbolic: Christoffel symbols from the metric, compared with the closed form proved in
   GromovFillingArea/LeviCivitaFilling.lean; Gaussian curvature K = -e^{-2u} Δu.
2. Hemisphere (u = log(2/(1+r^2)) on the unit disk): K = 1, boundary geodesic, area 2π,
   Gauss-Bonnet ∫K + ∮k_g = 2π.
3. Jacobi fields J'' + K J = 0 along boundary-to-boundary geodesics: first conjugate point
   at length π, so boundary distances are realised (the filling condition).
4. Spherical caps of angular radius θ: area, boundary length, and the normalised area
   A·(2π/L)^2 vs 2π, plus whether the cap is an isometric filling (needs θ ≤ π/2 test).
"""
import json
import math
import sys

import numpy as np
import sympy as sp

x, y = sp.symbols("x y", real=True)


def christoffel(u):
    g = sp.exp(2 * u) * sp.eye(2)
    ginv = g.inv()
    X = [x, y]
    G = [[[sp.simplify(sum(ginv[i, l] * (sp.diff(g[l, j], X[k]) + sp.diff(g[l, k], X[j])
                                          - sp.diff(g[j, k], X[l])) for l in range(2)) / 2)
           for k in range(2)] for j in range(2)] for i in range(2)]
    return G


def closed_form(u, i, j, k):
    p = [sp.diff(u, x), sp.diff(u, y)]
    d = lambda a, b: 1 if a == b else 0
    return d(i, j) * p[k] + d(i, k) * p[j] - d(j, k) * p[i]


def gauss_curv(u):
    return sp.simplify(-sp.exp(-2 * u) * (sp.diff(u, x, 2) + sp.diff(u, y, 2)))


def jacobi_conjugate(K, L=4.0, n=40000):
    """First zero t>0 of J''+K J=0, J(0)=0, J'(0)=1 (RK4)."""
    h = L / n
    J, dJ, t = 0.0, 1.0, 0.0
    f = lambda J, dJ: (dJ, -K * J)
    for _ in range(n):
        k1 = f(J, dJ); k2 = f(J + h / 2 * k1[0], dJ + h / 2 * k1[1])
        k3 = f(J + h / 2 * k2[0], dJ + h / 2 * k2[1]); k4 = f(J + h * k3[0], dJ + h * k3[1])
        Jn = J + h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        dJ += h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        t += h
        if t > 0.1 and J > 0 >= Jn:
            return t - h * Jn / (Jn - J)
        J = Jn
    return math.inf


def main():
    out = {}
    tests = {"hemisphere": sp.log(2 / (1 + x**2 + y**2)),
             "generic": sp.sin(x) * y + x**2 / 3}
    for name, u in tests.items():
        G = christoffel(u)
        ok = all(sp.simplify(G[i][j][k] - closed_form(u, i, j, k)) == 0
                 for i in range(2) for j in range(2) for k in range(2))
        out[f"christoffel_closed_form_{name}"] = ok
    u = tests["hemisphere"]
    out["hemisphere_K"] = str(gauss_curv(u))
    r, th = sp.symbols("r theta", positive=True)
    area = sp.integrate(sp.integrate((2 / (1 + r**2))**2 * r, (r, 0, 1)), (th, 0, 2 * sp.pi))
    out["hemisphere_area"] = str(sp.simplify(area))
    # geodesic curvature of the circle r=1: k_g = e^{-u}(1/r + ∂_r u) at r=1
    ur = sp.diff(sp.log(2 / (1 + r**2)), r)
    kg = sp.simplify((sp.exp(-sp.log(2 / (1 + r**2))) * (1 / r + ur)).subs(r, 1))
    out["hemisphere_boundary_kg"] = str(kg)
    out["gauss_bonnet_hemisphere"] = str(sp.simplify(area * 1 + kg * 2 * sp.pi))
    out["jacobi_first_conjugate_K1"] = jacobi_conjugate(1.0)
    caps = []
    for th0 in sorted(set(np.linspace(0.2, math.pi / 2, 12)) | {math.pi / 2}):
        A = 2 * math.pi * (1 - math.cos(th0)); Lb = 2 * math.pi * math.sin(th0)
        Anorm = A * (2 * math.pi / Lb) ** 2
        # filling iff boundary distance (intrinsic, through cap) >= half boundary length:
        # antipodal boundary points at cap distance 2θ0 (θ0 ≤ π/2) vs L/2 = π sin θ0
        dist = 2 * th0  # antipodal boundary points: great circle through the pole
        caps.append({"theta": th0, "area_norm": Anorm, "dist_minus_half_L": dist - Lb / 2,
                     "filling": bool(dist >= Lb / 2 - 1e-12)})
    out["caps"] = caps
    out["caps_min_area_norm_among_fillings"] = min(c["area_norm"] for c in caps
                                                   if c["filling"])
    json.dump(out, sys.stdout, indent=1, default=str)


if __name__ == "__main__":
    main()
