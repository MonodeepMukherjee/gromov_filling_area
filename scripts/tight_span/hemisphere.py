"""Area H_n of the round hemisphere seen through n antipodal pairs of boundary points.

p -> (d(p, x_0), ..., d(p, x_{n-1})) puts the hemisphere in E(X_2n), inside l_inf^n.  At p the
unit ball is the polygon {|<v, e_i>| <= 1}, e_i the unit gradients of the distances, so the
density is pi / (2 sum tan(gap / 2)) over the n gaps between the directions e_i modulo pi.
H_n is an upper bound for the least filling area F_n in E(X_2n).
"""
import numpy as np


def density(n, r, t):
    D = np.pi * np.arange(n) / n - t[..., None]
    a = np.arctan2(np.sin(D), np.cos(r)[..., None] * np.cos(D))
    a = np.sort(np.mod(a, np.pi), -1)
    gap = np.diff(a, axis=-1, append=a[..., :1] + np.pi)
    return np.pi / (2 * np.tan(np.minimum(gap, np.pi - 1e-15) / 2).sum(-1))


def area(n, k=400):
    """Gauss rule on 0 <= t <= pi/n; r = pi/2 - s^2-type grading towards the rim."""
    g, w = np.polynomial.legendre.leggauss(k)
    s, ws = (g + 1) / 2, w / 2
    r = np.pi / 2 * (1 - s**3)
    wr = np.pi / 2 * 3 * s**2 * ws
    h, wh = np.polynomial.legendre.leggauss(60)
    t, wt = (h + 1) * np.pi / (4 * n), wh * np.pi / (4 * n)  # t and pi/n - t are mirror images
    R, T = np.meshgrid(r, t, indexing="ij")
    return 4 * n * (density(n, R, T) * np.sin(R) * wr[:, None] * wt).sum()


if __name__ == "__main__":
    for n in (2, 3, 4, 5, 6, 8, 12, 16, 24, 32, 64, 128):
        v = area(n)
        print(n, v, abs(v - area(n, 250)), 2 * np.pi - v, (2 * np.pi - v) * n, (2*np.pi-v)*n*n)
