#!/usr/bin/env python3
"""Hemispheres with g small handles: a genuine filling, its area and its curvature.

The solid is a smooth union of the unit ball with g half-buried tori of scale s, so the surface
lies outside the open unit ball. Radial projection to the sphere is then 1-Lipschitz, so no path
is shorter than the rim arc: every surface here IS an isometric filling, with area >= 2 pi.
Only a box around one handle differs from the sphere. We mesh that box, subtract the sphere
meshed on the same grid, and integrate area and Gauss curvature.
"""
import json
import pathlib

import numpy as np
from skimage.measure import marching_cubes

OUT = pathlib.Path(__file__).resolve().parents[2] / "results/throats/concentrated_handles.json"
MINOR, BLEND = 0.33, 0.35     # tube radius and blending width, in units of s


def smin(a, b, k):
    """C^2 smooth minimum; never larger than min(a, b), so it only adds material."""
    h = np.maximum(k - np.abs(a - b), 0) / k
    return np.minimum(a, b) - k * h ** 3 / 6


def frame(u):
    u = np.asarray(u, float) / np.linalg.norm(u)
    a = np.array([0.0, 0, 1]) if abs(u[2]) < 0.9 else np.array([1.0, 0, 0])
    v = np.cross(a, u)
    v /= np.linalg.norm(v)
    return u, v, np.cross(u, v)


def field(P, feet, s):
    """Implicit function of the solid at points P (..., 3)."""
    F = np.linalg.norm(P, axis=-1) - 1
    for d in feet:
        u, v, w = frame(d)
        Q = P - u
        ring = np.hypot(Q @ u, Q @ v) - s
        F = smin(F, np.hypot(ring, Q @ w) - MINOR * s, BLEND * s)
    return F


def gauss(P, feet, s, h):
    """Gauss curvature of the level set at P, by central differences of the field."""
    E = np.eye(3) * h
    f0 = field(P, feet, s)
    fp = [field(P + e, feet, s) for e in E]
    fm = [field(P - e, feet, s) for e in E]
    G = np.stack([(a - b) / (2 * h) for a, b in zip(fp, fm)], -1)
    H = np.zeros(P.shape[:-1] + (3, 3))
    for i in range(3):
        H[..., i, i] = (fp[i] - 2 * f0 + fm[i]) / h ** 2
        for j in range(i):
            H[..., i, j] = H[..., j, i] = (
                field(P + E[i] + E[j], feet, s) - field(P + E[i] - E[j], feet, s)
                - field(P - E[i] + E[j], feet, s) + field(P - E[i] - E[j], feet, s)) / (4 * h * h)
    # K = g^T adj(H) g / |g|^4
    adj = np.stack([np.cross(H[..., 1, :], H[..., 2, :]), np.cross(H[..., 2, :], H[..., 0, :]),
                    np.cross(H[..., 0, :], H[..., 1, :])], -1)
    return np.einsum("...i,...ij,...j", G, adj, G) / np.sum(G * G, -1) ** 2


def mesh(axes, feet, s):
    P = np.stack(np.meshgrid(*axes, indexing="ij"), -1)
    V, T, _, _ = marching_cubes(field(P, feet, s), 0.0)
    return np.array([a[0] for a in axes]) + V * np.array([a[1] - a[0] for a in axes]), T


def tri_area(V, T):
    a, b, c = V[T[:, 0]], V[T[:, 1]], V[T[:, 2]]
    return np.linalg.norm(np.cross(b - a, c - a), axis=1) / 2


def one_handle(s, n):
    """Extra area and extra total curvature of one handle at the pole."""
    pole = [(0.0, 0, 1)]
    ext = 1.6 * s
    ax = np.linspace(-ext, ext, n)
    az = np.linspace(min(1 - 1.0 * s, np.sqrt(max(1 - 2 * ext ** 2, 0)) - 0.05 * s),
                     1 + 1.5 * s, n)
    got = []
    for feet in (pole, []):
        V, T = mesh((ax, ax, az), feet, s)
        A = tri_area(V, T)
        K = gauss(V, feet, s, 1e-3 * s)
        hit = np.abs(K[T].mean(1)) * A
        far = np.linalg.norm(V[T].mean(1) - [0, 0, 1], axis=1)
        got.append((A.sum(), (K[T].mean(1) * A).sum(), hit, far))
    return got[0][0] - got[1][0], got[0][1] - got[1][1]


def main():
    rows = []
    for s in (0.4, 0.3, 0.2, 0.1, 0.05, 0.025):
        coarse, fine = one_handle(s, 90), one_handle(s, 150)
        rows.append(dict(s=s, extra_area=fine[0], extra_area_coarse=coarse[0],
                         extra_curvature_over_pi=fine[1] / np.pi,
                         extra_curvature_over_pi_coarse=coarse[1] / np.pi))
        print(f"s={s:5.3f} dA={fine[0]:.6f} ({coarse[0]:.6f}) dA/s^2={fine[0] / s**2:.4f} "
              f"dK/pi={fine[1] / np.pi:.4f} ({coarse[1] / np.pi:.4f})")
    OUT.write_text(json.dumps(rows, indent=1))


if __name__ == "__main__":
    main()
