"""Shared geometry for the tight span E(X_6) of six equidistant points on the circle.

E(X_6) = {f : f_i + f_{i+3} = pi, |f_i - f_{i+1}| <= pi/3} is ONE parallelepiped in l_inf^3.
Coordinates z in [-1,1]^3 make it a cube with f = (pi/3)(3/2 + M z).  The boundary circle becomes
the hexagon through the six vertices other than +-(1,1,1).  Area is normalised so that a flat
Riemannian plane has its usual area (Busemann-Hausdorff density pi / |unit ball|).
"""
import numpy as np

M = 0.5 * np.array([[1, -1, 1], [-1, -1, 1], [-1, 1, 1]], float)
S = np.pi / 3
COF = S**2 * np.linalg.det(M) * np.linalg.inv(M).T  # area vector in z -> area vector in f
HEXAGON = np.array([[-1, 1, -1], [1, 1, -1], [1, -1, -1], [1, -1, 1], [-1, -1, 1], [-1, 1, 1]],
                   float)


def phi_linf(n):
    """Busemann-Hausdorff area in l_inf^3 of a flat piece with area vector n (rows)."""
    s = np.sort(np.abs(n), axis=-1)
    c, b, a = s[..., 0], s[..., 1], s[..., 2]
    t = np.maximum(b + c - a, 0.0)
    q = np.divide(t * t, b * c, out=np.zeros_like(a), where=(t > 0) & (b * c > 0))
    return np.pi * a / (4.0 - q)


def grad_phi_linf(n):
    idx = np.argsort(np.abs(n), axis=-1)
    s = np.take_along_axis(np.abs(n), idx, -1)
    c, b, a = s[..., 0], s[..., 1], s[..., 2]
    t = np.maximum(b + c - a, 0.0)
    on = (t > 0) & (b * c > 0)
    bc = np.where(on, b * c, 1.0)
    d = 4.0 - np.where(on, t * t / bc, 0)
    k = np.where(on, np.pi * a / d**2, 0.0)
    ga = np.pi / d - k * 2 * t / bc
    gb = k * (2 * t / bc - t * t / (bc * np.where(on, b, 1)))
    gc = k * (2 * t / bc - t * t / (bc * np.where(on, c, 1)))
    g = np.empty_like(n)
    np.put_along_axis(g, idx, np.stack([gc, gb, ga], -1), -1)
    return g * np.sign(n)


def phi(n):
    """Same area, for an area vector measured in the z coordinates."""
    return phi_linf(n @ COF.T)


def grad_phi(n):
    return grad_phi_linf(n @ COF.T) @ COF


def sphere(k):
    i = np.arange(k) + 0.5
    z = 1 - 2 * i / k
    t = np.pi * (1 + 5**0.5) * i
    r = np.sqrt(1 - z * z)
    return np.stack([r * np.cos(t), r * np.sin(t), z], 1)


def comass(B, k=6000, polish=40):
    """Comass of constant 2-forms B (rows): max_n B.n / phi(n), and the maximising n.

    n -> B.n / phi(n) is quasi-concave where positive (phi is a norm), so a sample followed by
    a shrinking local search finds the global maximum.
    """
    N = sphere(k)
    U = N / phi(N)[:, None]
    val = np.empty(len(B))
    arg = np.empty((len(B), 3))
    for s in range(0, len(B), 2000):
        V = B[s:s + 2000] @ U.T
        j = V.argmax(1)
        val[s:s + 2000] = V[np.arange(len(j)), j]
        arg[s:s + 2000] = N[j]
    dirs = np.vstack([sphere(24)])
    h = np.full(len(B), 0.04)
    for _ in range(polish):
        T = arg[:, None] + h[:, None, None] * dirs[None]
        T /= np.linalg.norm(T, axis=2, keepdims=True)
        v = np.einsum("ijk,ik->ij", T, B) / phi(T)
        j = v.argmax(1)
        r = np.arange(len(B))
        up = v[r, j] > val
        val = np.where(up, v[r, j], val)
        arg = np.where(up[:, None], T[r, j], arg)
        h = np.where(up, h, h * 0.6)
    return val, arg
