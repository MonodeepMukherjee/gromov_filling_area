"""Upper bound: least-area graph over the hexagon spanning the boundary of E(X_6).

Every triangulated surface is a genuine filling, so its area bounds the calibration value above.
Over the plane orthogonal to (1,1,1) the area is a convex function of the heights.
"""
import numpy as np
from scipy.optimize import minimize
from common import HEXAGON, grad_phi, phi

AXIS = np.ones(3) / 3**0.5


def hex_mesh(m):
    """Triangular grid of the regular hexagon |i|, |j|, |i+j| <= m (6 m^2 triangles)."""
    c = HEXAGON - np.outer(HEXAGON @ AXIS, AXIS)
    R = range(-m - 1, m + 1)
    P = [(i, j) for i in R for j in range(-m, m + 1) if abs(i) <= m and abs(i + j) <= m]
    P += [(m, j) for j in range(-m, 1) if (m, j) not in P]
    idx = {p: k for k, p in enumerate(P)}
    T = [[idx[t] for t in tri] for i in R for j in R
         for tri in (((i, j), (i + 1, j), (i, j + 1)), ((i + 1, j), (i + 1, j + 1), (i, j + 1)))
         if all(t in idx for t in tri)]
    assert len(T) == 6 * m * m
    return np.array(P) @ c[:2] / m, np.array(T)


def boundary_height(X):
    """Height of the hexagon above each boundary point, by projection to the six edges."""
    c = HEXAGON - np.outer(HEXAGON @ AXIS, AXIS)
    h = HEXAGON @ AXIS
    best, out = np.full(len(X), np.inf), np.zeros(len(X))
    for k in range(6):
        d = c[(k + 1) % 6] - c[k]
        t = np.clip((X - c[k]) @ d / (d @ d), 0, 1)
        r = np.linalg.norm(X - c[k] - t[:, None] * d, axis=1)
        q = r < best
        best[q], out[q] = r[q], ((1 - t) * h[k] + t * h[(k + 1) % 6])[q]
    return best < 1e-9, out


def solve(m, start=None):
    X, T = hex_mesh(m)
    bd, h = boundary_height(X)
    free = np.flatnonzero(~bd)
    if start is not None:
        h[free] = start(X[free])

    def area(w):
        g = np.zeros(len(X))
        H = h.copy()
        H[free] = w
        P = X + H[:, None] * AXIS
        a, b, c = P[T[:, 0]], P[T[:, 1]], P[T[:, 2]]
        n = 0.5 * np.cross(b - a, c - a)
        G = grad_phi(n)
        for k, e in enumerate((c - b, a - c, b - a)):
            np.add.at(g, T[:, k], 0.5 * np.einsum("ij,ij->i", G, np.cross(e, AXIS[None])))
        return phi(n).sum(), g[free]

    r = minimize(area, h[free], jac=True, method="L-BFGS-B",
                 options=dict(maxiter=1500, maxfun=1800, ftol=1e-11, gtol=1e-7, maxcor=40))
    H = h.copy()
    H[free] = r.x
    return r.fun, X + H[:, None] * AXIS, T, area, r


def refine(m_list):
    """Coarse-to-fine solves; yields (m, area, vertices, triangles)."""
    from scipy.interpolate import LinearNDInterpolator
    start = None
    for m in m_list:
        v, P, T, area, r = solve(m, start)
        yield m, v, P, T
        base = P - np.outer(P @ AXIS, AXIS)
        e1 = HEXAGON[0] - (HEXAGON[0] @ AXIS) * AXIS
        e1 /= np.linalg.norm(e1)
        F = np.stack([e1, np.cross(AXIS, e1)], 1)
        f = LinearNDInterpolator(base @ F, P @ AXIS)
        start = lambda X, f=f, F=F: np.nan_to_num(f(X @ F))


if __name__ == "__main__":
    from scipy.optimize import check_grad
    v, P, T, area, r = solve(4)
    w = r.x + 0.1 * np.random.default_rng(0).normal(size=len(r.x))
    print("grad err", check_grad(lambda w: area(w)[0], lambda w: area(w)[1], w))
    for m, v, P, T in refine((1, 2, 4, 8, 16, 32)):
        print(m, len(T), v, "max|z|", abs(P).max(), flush=True)
