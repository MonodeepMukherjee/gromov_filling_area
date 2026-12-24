"""Six prices for one patch: area densities of a normed plane, and how far apart they can be.

A norm on the plane is given by its unit ball B, a convex polygon with 0 inside. B° is the dual
ball {xi : xi(v) <= 1 on B}. Densities are with respect to Lebesgue measure; all equal 1 for the
Euclidean disk.

    gromov_mass   1 / max |v ^ w|, v, w in B       (largest inscribed parallelogram)
    holmes        |B°| / pi                        (Holmes-Thompson, symplectic)
    busemann      pi / |B|                         (Busemann-Hausdorff)
    mass_star     max |xi ^ eta|, xi, eta in B°    (smallest circumscribed parallelogram)
    riemannian    |Loewner ellipse of B°| / pi     (cheapest Euclidean metric >= the norm)

The last one is what a Riemannian surface of any genus has to pay to imitate the norm. The
certificate is a John decomposition: contact points xi_i of B° with its Loewner ellipse and
weights c_i > 0 with sum c_i xi_i xi_i^T = (matrix of the ellipse)^-1. ``certificate`` finds it.

    .venv/bin/python3 scripts/finsler_areas/densities.py
"""

from __future__ import annotations

import json
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.optimize import minimize, nnls
from scipy.spatial import ConvexHull

ROOT = Path(__file__).resolve().parents[2]
RES = ROOT / "results" / "finsler_areas"
NAMES = ("gromov_mass", "holmes", "busemann", "mass_star", "riemannian")

# Exact extreme values of density / holmes over all symmetric norms, with the extremal balls.
RANGES = {
    "gromov_mass": (np.pi / 4, np.pi / 3, "parallelogram", "affine regular hexagon"),
    "busemann": (1.0, np.pi**2 / 8, "ellipse", "parallelogram"),
    "mass_star": (1.0, np.pi / 2, "ellipse", "parallelogram"),
    "riemannian": (1.0, np.pi / 2, "ellipse", "parallelogram"),
}


def hull(P):
    """Vertices of the convex hull, counter-clockwise."""
    P = np.asarray(P, float)
    return P[ConvexHull(P).vertices]


def area(P):
    x, y = P[:, 0], P[:, 1]
    return 0.5 * float(np.dot(x, np.roll(y, -1)) - np.dot(y, np.roll(x, -1)))


def dual(P):
    """One-sided polar of a convex polygon with 0 inside: one dual vertex per edge."""
    Q = np.roll(P, -1, axis=0)
    d = P[:, 0] * Q[:, 1] - P[:, 1] * Q[:, 0]
    if (d <= 0).any():
        raise ValueError("0 is not an interior point")
    return hull(np.column_stack([Q[:, 1] - P[:, 1], P[:, 0] - Q[:, 0]]) / d[:, None])


def max_det(P):
    """max |v ^ w| over the polygon; a bilinear form is maximal at vertices."""
    return float(np.abs(np.outer(P[:, 0], P[:, 1]) - np.outer(P[:, 1], P[:, 0])).max())


def _smallest_on(P):
    """Smallest centred ellipse around +-P for a handful of points: try every contact set."""
    best, M_best = np.inf, None
    V = np.column_stack([P[:, 0] ** 2, 2 * P[:, 0] * P[:, 1], P[:, 1] ** 2])
    cand = []
    for i, j in combinations(range(len(P)), 2):
        S = np.outer(P[i], P[i]) + np.outer(P[j], P[j])
        if np.linalg.det(S) > 1e-14 * np.trace(S) ** 2:
            cand.append(np.linalg.inv(S))
    for t in combinations(range(len(P)), 3):
        A = V[list(t)]
        if abs(np.linalg.det(A)) > 1e-14 * np.abs(A).max() ** 3:
            a, b, c = np.linalg.solve(A, np.ones(3))
            cand.append(np.array([[a, b], [b, c]]))
    for M in cand:
        d = np.linalg.det(M)
        if d > 0 and M[0, 0] > 0 and 1 / d < best:
            if (V @ [M[0, 0], M[0, 1], M[1, 1]]).max() <= 1 + 1e-10:
                best, M_best = 1 / d, M
    return M_best


def loewner(P, tol=1e-10):
    """Matrix M of the smallest centred ellipse {x : x^T M x <= 1} around +-P.

    The ellipse is determined by at most three pairs of contact points, so keep a small working
    set and add the most violated point until none is left.
    """
    P = np.asarray(P, float)
    scale = np.abs(P).max()
    P = P / scale
    i = int(np.argmax((P**2).sum(1)))
    j = int(np.argmax(np.abs(P[:, 0] * P[i, 1] - P[:, 1] * P[i, 0])))
    W = [i, j]
    for _ in range(200):
        M = _smallest_on(P[W])
        k = np.einsum("ij,jk,ik->i", P, M, P)
        worst = int(np.argmax(k))
        if k[worst] <= 1 + tol:
            return M / k[worst] / scale**2
        W = [w for w in W if k[w] > 1 - 1e-7][-6:] + [worst]
    raise RuntimeError("no convergence")


def certificate(D, M):
    """John decomposition of the ellipse x^T M x <= 1 around D: contact points, weights, error."""
    P = D[np.einsum("ij,jk,ik->i", D, M, D) > 1 - 1e-6]
    T = np.linalg.cholesky(M)
    Q = P @ T  # now the ellipse is the unit disk
    c, err = nnls(np.array([Q[:, 0] ** 2, Q[:, 1] ** 2, Q[:, 0] * Q[:, 1]]), np.array([1.0, 1, 0]))
    return P, c, err


def densities(B, symmetric=True):
    B = hull(B)
    D = dual(B)
    out = {"holmes": area(D) / np.pi, "busemann": np.pi / area(B)}
    if symmetric:
        M = loewner(D)
        out |= {"gromov_mass": 1 / max_det(B), "mass_star": max_det(D),
                "riemannian": 1 / np.sqrt(np.linalg.det(M))}
    return out


def lp_ball(p, m=1440):
    t = 2 * np.pi * np.arange(m) / m
    c, s = np.cos(t), np.sin(t)
    if np.isinf(p):
        r = np.maximum(abs(c), abs(s))
    else:
        r = (abs(c) ** p + abs(s) ** p) ** (1 / p)
    return np.column_stack([c, s]) / r[:, None]


def regular(m, phase=0.0):
    t = 2 * np.pi * np.arange(m) / m + phase
    return np.column_stack([np.cos(t), np.sin(t)])


def random_norm(rng):
    """Random centrally symmetric polygon: hull of points, a zonogon, or a cut-off polygon."""
    k = int(rng.integers(2, 9))
    kind = rng.integers(3)
    if kind == 0:
        P = rng.normal(size=(k, 2))
    elif kind == 1:
        g = rng.normal(size=(k, 2)) * rng.exponential(size=(k, 1))
        s = np.array(np.meshgrid(*[[-1, 1]] * k)).reshape(k, -1).T
        P = s @ g
    else:
        P = dual(hull(np.vstack([(q := rng.normal(size=(k, 2))), -q])))
    return hull(np.vstack([P, -P]))


def census(N=6000, seed=0):
    """Ratios density / Holmes-Thompson for random symmetric norms."""
    rng = np.random.default_rng(seed)
    rows, worst = [], 0.0
    while len(rows) < N:
        B = random_norm(rng)
        if len(B) < 4 or area(B) < 1e-3 * np.ptp(B, axis=0).prod():
            continue
        d = densities(B)
        rows.append([d[k] / d["holmes"] for k in NAMES])
        D = dual(hull(B))
        worst = max(worst, certificate(D, loewner(D))[2])
    return np.array(rows), worst


def census_one_way(N=6000, seed=0):
    """Busemann / Holmes-Thompson for random norms that need not be reversible."""
    rng = np.random.default_rng(seed)
    out = []
    while len(out) < N:
        P = hull(rng.normal(size=(int(rng.integers(3, 9)), 2)))
        lam = rng.dirichlet(np.full(len(P), rng.choice([0.4, 1.0, 4.0, 30.0])))
        P = P - lam @ P  # a random interior point becomes the origin
        try:
            out.append(np.pi**2 / area(P) / area(dual(P)))
        except ValueError:
            continue
    return np.array(out)


def push_to_extreme(name, sign, k=5, starts=5, seed=1):
    """Local search for the extreme ratio over symmetric 2k-gons (an independent check)."""
    rng = np.random.default_rng(seed)

    def f(x):
        try:
            d = densities(np.vstack([(P := x.reshape(-1, 2)), -P]))
        except Exception:
            return 10.0
        return sign * d[name] / d["holmes"]

    best = min((minimize(f, rng.normal(size=2 * k), method="Nelder-Mead",
                         options={"maxiter": 1500, "xatol": 1e-9, "fatol": 1e-11})
                for _ in range(starts)), key=lambda r: r.fun)
    return sign * best.fun


def main():
    RES.mkdir(parents=True, exist_ok=True)
    R, worst = census()
    assert worst < 1e-5
    print(f"{len(R)} random norms; John certificates exact up to {worst:.1e}")
    out = {"examples": {}, "ranges": {},
           "census": {"norms": len(R), "john_certificate_error": worst}}
    for label, B in {"l1": lp_ball(1), "euclidean": regular(3600), "hexagon": regular(6)}.items():
        out["examples"][label] = {k: round(v, 6) for k, v in densities(B).items()}
    print("examples", json.dumps(out["examples"], indent=1))
    for j, k in enumerate(NAMES):
        if k == "holmes":
            continue
        lo, hi, blo, bhi = RANGES[k]
        a, b = R[:, j].min(), R[:, j].max()
        slo, shi = push_to_extreme(k, 1), push_to_extreme(k, -1)
        assert lo - 1e-6 <= min(a, slo) and max(b, shi) <= hi + 1e-6, (k, a, b, slo, shi)
        out["ranges"][k] = {"exact": [lo, hi], "extremal_balls": [blo, bhi],
                            "random_norms": [a, b], "local_search": [slo, shi]}
        print(f"{k:12s} / HT in [{lo:.6f}, {hi:.6f}]  random [{a:.6f}, {b:.6f}]  "
              f"searched [{slo:.6f}, {shi:.6f}]", flush=True)
    W = census_one_way()
    top = np.pi**2 / 6.75
    T = regular(3)
    assert abs(np.pi**2 / area(T) / area(dual(T)) - top) < 1e-12 and W.max() <= top + 1e-9
    out["one_way_busemann"] = {"exact": [0, top], "extremal_ball": "triangle about its centroid",
                               "random_norms": [W.min(), W.max()]}
    print(f"one-way norms: busemann / HT in (0, {top:.6f}]  random [{W.min():.6f}, {W.max():.6f}]")
    np.save(RES / "census.npy", np.column_stack([R, W]).astype(np.float32))
    (RES / "densities.json").write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
