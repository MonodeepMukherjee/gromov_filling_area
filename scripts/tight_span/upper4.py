"""Step 3 for n = 4: upper bounds for the least filling area of the octagon in E(X_8).

Boundary: the eight anchors, f(i)_j = d(i, j). Fillings: triangulated discs with the octagon as
boundary and interior vertices free (cone from an interior point, then optimised).
Each triangle has Busemann-Hausdorff area from dim4.bh4, so every value is a genuine filling
area (an upper bound for the least area), up to the numerical quadrature of the density.
"""
import time

import numpy as np
from dim4 import bh4, from_l, to_l
from scipy.optimize import minimize

PI = np.pi


def anchors():
    i = np.arange(8)
    d = np.minimum(np.abs(i[:, None] - i[None]), 8 - np.abs(i[:, None] - i[None])) * PI / 4
    return d  # row i is the point f(i) in l^infty^8; first four coordinates determine it


def octagon():
    d = anchors()
    return to_l(d[:, :4] * 0 + d[:, :4])  # l-coordinates of the eight anchors


def tri_area(P, T):
    return sum(bh4(P[b] - P[a], P[c] - P[a]) for a, b, c in T)


if __name__ == "__main__":
    O = octagon()
    print("octagon l-coords:\n", np.round(O, 4))
    print("in cube? max |l|/(pi/4):", np.abs(O).max() / (PI / 4))
    c = np.zeros(4)
    t = time.time()
    T = [(k, (k + 1) % 8, 8) for k in range(8)]
    P = np.vstack([O, c])
    A = tri_area(P, T)
    print("cone from the centre:", A, "time", time.time() - t)


def layered_disc(m):
    """Octagon with 8 m boundary points, m-1 interior rings and a centre; returns points, faces,
    and the index of the boundary points. Rings are radially placed in l-coordinates."""
    O = octagon()
    B = np.array([(1 - s / m) * O[k // m] + (s / m) * O[(k // m + 1) % 8] * 0
                  + 0 * O[0] for k in range(0)])  # placeholder, replaced below
    pts = []
    for r in range(m + 1):
        for k in range(8 * m):
            if r == 0:
                pts.append(O[k // m] + (O[(k // m + 1) % 8] - O[k // m]) * (k % m) / m)
            else:
                pts.append(None)
    # boundary ring
    Bd = np.array([O[k // m] + (O[(k // m + 1) % 8] - O[k // m]) * (k % m) / m
                   for k in range(8 * m)])
    c = np.zeros(4)
    rings = [Bd]
    for r in range(1, m):
        rings.append((1 - r / m) * Bd + (r / m) * c)
    P = np.vstack(rings + [c[None]])
    n = 8 * m
    F = []
    for r in range(m - 1):
        a, b = r * n, (r + 1) * n
        for k in range(n):
            k2 = (k + 1) % n
            F.append((a + k, a + k2, b + k))
            F.append((a + k2, b + k2, b + k))
    cen = (m - 1) * n + n
    base = (m - 1) * n
    for k in range(n):
        F.append((base + k, base + (k + 1) % n, cen))
    return P, F, n, cen


def minimise_layers(m, iters=200):
    P, F, n, cen = layered_disc(m)
    free = np.arange(n, cen + 1)     # rings 1.. and the centre move; boundary stays fixed
    x0 = P[free].ravel()

    def f(x):
        Q = P.copy()
        Q[free] = x.reshape(-1, 4)
        return tri_area(Q, F)

    r = minimize(f, x0, method="Powell", options=dict(maxfev=iters * len(x0), xtol=1e-4,
                                                      ftol=1e-9))
    return r.fun, r.nfev, P, F


if __name__ == "__main__":
    for m in (1, 2):
        t = time.time()
        v, nfev, P, F = minimise_layers(m, iters=20)
        print("m", m, "triangles", len(F), "area", v, "evals", nfev,
              "time", round(time.time() - t, 1), flush=True)
