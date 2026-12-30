"""Upper bounds: small surfaces in the cube over the rim polygon, for any n.

A triangulated disc whose rim is the image of the circle bounds the flux of every admissible
closed 2-form.  Start: the image of the round hemisphere.  Then move the vertices (inside the
cube) to reduce the area.  The area is the least Riemannian area with all |dg_k| <= 1.
"""
import argparse
import json
import os

import numpy as np
from scipy.optimize import minimize

from flux_core import PI, bivector, gauge, rim_w, skew, w_to_g

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../results/equivariant_flux")


def disc(n, m):
    """Rings j = 0..m with 2 n j points each (rim corners are vertices): polar angle, longitude."""
    P, T, first = [(0., 0.)], [], [0]
    for j in range(1, m + 1):
        first.append(len(P))
        k = 2 * n * j
        P += [(PI / 2 * np.sin(PI / 2 * j / m), 2 * PI * i / k) for i in range(k)]
    for j in range(1, m + 1):
        for s in range(2 * n):
            for i in range(j):
                a = first[j] + (s * j + i) % (2 * n * j)
                b = first[j] + (s * j + i + 1) % (2 * n * j)
                q = max(j - 1, 1)
                c = first[j - 1] + (s * (j - 1) + i) % (2 * n * q) if j > 1 else 0
                T.append((a, b, c))
                if i < j - 1:
                    d = first[j - 1] + (s * (j - 1) + i + 1) % (2 * n * q)
                    T.append((b, d, c))
    return np.array(P), np.array(T), first[-1]


def hemisphere_w(n, P):
    r, t = P[:, :1], P[:, 1:]
    p = PI * np.arange(n) / n
    g = np.arccos(np.clip(np.sin(r) * np.cos(t - p), -1, 1))
    w = n / PI * (g - np.concatenate([g[:, 1:], PI - g[:, :1]], 1))
    w[P[:, 0] == PI / 2] = rim_w(n, P[P[:, 0] == PI / 2, 1])
    return w


def area(w, T, n, grad=False):
    """Area of every triangle, and the gradient of the total in w."""
    g = w_to_g(w)
    a, b, c = g[T[:, 0]], g[T[:, 1]], g[T[:, 2]]
    A = bivector(np.stack([b - a, c - a], -1))
    if not grad:
        return gauge(A, n) / 2
    v, G = gauge(A, n, True)
    G = skew(G, n) / 2
    d = np.zeros_like(g)
    # A_ij = x_i y_j - x_j y_i with x = b - a, y = c - a
    x, y = np.einsum("mij,mj->mi", G, c - a), -np.einsum("mij,mj->mi", G, b - a)
    np.add.at(d, T[:, 1], x)
    np.add.at(d, T[:, 2], y)
    np.add.at(d, T[:, 0], -x - y)
    return v / 2, d @ (w_to_g(np.eye(n)) - w_to_g(np.zeros(n))).T


def prolong(n, m, w):
    """Values on disc(n, 2 m) from values on disc(n, m), by linear interpolation in the disc."""
    from scipy.interpolate import LinearNDInterpolator
    P, _, _ = disc(n, m)
    Q, _, nf = disc(n, 2 * m)
    xy = lambda P, s=1: s * np.stack([P[:, 0] * np.cos(P[:, 1]), P[:, 0] * np.sin(P[:, 1])], 1)
    h, H = hemisphere_w(n, P), hemisphere_w(n, Q)
    out = H + np.nan_to_num(LinearNDInterpolator(xy(P), w - h)(xy(Q, 1 - 1e-9)))
    out[nf:] = H[nf:]
    return np.clip(out, -1, 1)


def solve(n, m, w=None, iters=3000):
    P, T, nf = disc(n, m)
    h = hemisphere_w(n, P)
    w0 = h if w is None else w

    def f(z):
        w = w0.copy()
        w[:nf] = z.reshape(nf, n)
        v, g = area(w, T, n, True)
        return v.sum(), g[:nf].ravel()
    x = w0[:nf].ravel()
    for _ in range(4):               # restarts help at the kinks of the density
        r = minimize(f, x, jac=True, method="L-BFGS-B", bounds=[(-1, 1)] * (nf * n),
                     options=dict(maxiter=iters, maxfun=2 * iters, ftol=1e-12, gtol=1e-9,
                                  maxcor=40))
        x = r.x
    w = w0.copy()
    w[:nf] = x.reshape(nf, n)
    return dict(n=n, m=m, triangles=len(T), hemisphere_mesh=float(area(h, T, n).sum()),
                value=float(area(w, T, n).sum())), w, T


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("m", type=int, nargs="+")
    ap.add_argument("--iters", type=int, default=1500)
    ap.add_argument("--save", action="store_true")
    a = ap.parse_args()
    w = last = None
    for m in a.m:
        w = prolong(a.n, last, w) if last and m == 2 * last else None
        r, w, T = solve(a.n, m, w, a.iters)
        last = m
        print(r, flush=True)
        if a.save:
            f = os.path.join(OUT, f"upper_n{a.n}_m{m}")
            json.dump(r, open(f + ".json", "w"), indent=1)
            np.savez_compressed(f + ".npz", w=w, T=T.astype(np.int32))
