"""Step 1 and 2 for n = 4: the tight span E(X_8) and Busemann-Hausdorff area in l_inf^4.

Points are f_0..f_7 on the circle, f_{i+4} = pi - f_i, with consecutive gaps pi/4 (1-Lipschitz on
the 8-cycle). Free coordinates f_0..f_3 give the four linear forms
  l = (f0-f1, f1-f2, f2-f3, f0+f3-pi),  each in [-pi/4, pi/4],
so E(X_8) = { f : l in [-pi/4, pi/4]^4 } is a cube in the l-coordinates.

Busemann-Hausdorff density of a 2-plane P in l_inf^4, for a parallelogram u, v:
  area = |u ^ v|_Euclid * pi / A(P),  A(P) = Euclidean area of the unit ball of l_inf^4 cut by P,
where the norm is the sup norm in the f-coordinates (see bh4).
"""
import numpy as np
from scipy.spatial import HalfspaceIntersection

L = np.array([[1, -1, 0, 0], [0, 1, -1, 0], [0, 0, 1, -1], [1, 0, 0, 1]], float)
OFF = np.array([0, 0, 0, -np.pi])  # l = L f + OFF


def to_l(f):
    return f @ L.T + OFF


def from_l(l):
    return np.linalg.solve(L, (l - OFF).T).T


def cube_halfspaces():
    """Halfspaces A x + b <= 0 of the cube in l coordinates, scaled so |l|_inf <= 1."""
    s = np.pi / 4
    A = np.vstack([np.eye(4), -np.eye(4)])
    b = -np.r_[np.ones(4), np.ones(4)]
    return A / s, b / s


def section_area(Q):
    """Euclidean area of {x in span(Q): |x|_inf <= 1} for Q (4 x 2) with orthonormal columns."""
    A = np.vstack([np.eye(4), -np.eye(4)]) @ Q            # |Q_i . x| <= 1 for coordinates i
    H = np.hstack([A, -np.ones((8, 1))])                  # A y - 1 <= 0 : halfspace form
    hs = HalfspaceIntersection(H, np.zeros(2))
    return ConvexArea(hs.intersections)


def ConvexArea(pts):
    from scipy.spatial import ConvexHull
    return ConvexHull(pts).volume


def bh4(u, v):
    """Busemann-Hausdorff area of the parallelogram spanned by u, v, given in l-coordinates.

    The metric of E(X_8) is the sup norm in the free coordinates f_0..f_3 (the distance is
    max_j |f_j - g_j|, and antipodal coordinates repeat the same differences), so the tangent
    vectors are first mapped to f-coordinates. Both the parallelogram's area and the section of
    the unit ball use the same Euclidean structure on f-coordinates, so the ratio is independent
    of that choice.
    """
    u, v = np.linalg.solve(L, u), np.linalg.solve(L, v)
    G = np.array([[u @ u, u @ v], [u @ v, v @ v]])
    eucl = np.sqrt(np.linalg.det(G))
    Q, _ = np.linalg.qr(np.stack([u, v], 1))
    return eucl * np.pi / section_area(Q)


if __name__ == "__main__":
    I = np.eye(4)
    print("coordinate plane", bh4(I[0], I[1]), "expected pi/4 =", np.pi / 4)
    print("cell check: vertices of E(X_8) in f-coords")
    V = np.array([[a, b, c, d] for a in (-1, 1) for b in (-1, 1) for c in (-1, 1) for d in (-1, 1)])
    print(np.round(from_l(np.pi / 4 * V)[:3], 4))
