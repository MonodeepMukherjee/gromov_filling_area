"""M2 scoping numerics: does the odd-mode Jacobian bound survive non-Euclidean norms?

At a point x with pulled-back norm n, the gradients v(θ) = ∇u_θ(x) lie in the dual ball
K = B_{n*}. Since the sum over orthogonal rows is U-invariant, the pointwise Jacobian sum is

    T(v) = Σ_{m odd > 0} Im(conj â_m · b̂_m),   v = (a, b),

and the area element is the Busemann–Hausdorff density π / λ(B_n). We report

    R(n) = sup_v T(v) · λ(B_n) / (sup_v T(v) for the disk · π),

so the Euclidean-calibrated M2 bound holds for n iff R(n) ≤ 1. T is linear in each v(θ_i)
separately (no diagonal term), so its maximum is attained at vertices of K; we use
coordinate ascent over vertices with random restarts.
"""
import argparse
import json

import numpy as np


def kernel(N):
    th = 2 * np.pi * np.arange(N) / N
    d = th[:, None] - th[None, :]
    H = np.zeros((N, N))
    for m in range(1, N // 2, 2):
        H += np.sin(m * d)
    return H / N**2


def sup_T(H, verts, restarts, rng, sweeps=60):
    N = H.shape[0]
    best = -np.inf
    for r in range(restarts):
        if r == 0:  # traverse the boundary once (the disk optimum)
            ang = np.arctan2(verts[:, 1], verts[:, 0])
            th = 2 * np.pi * np.arange(N) / N
            idx = np.argmin(np.abs(np.angle(np.exp(1j * (th[:, None] - ang[None, :])))), 1)
        else:
            idx = rng.integers(len(verts), size=N)
        v = verts[idx].copy()
        for _ in range(sweeps):
            changed = False
            for i in rng.permutation(N):
                a, b = v[:, 0], v[:, 1]
                g = np.array([H[i] @ b, -(H[i] @ a)])
                j = int(np.argmax(verts @ g))
                if not np.allclose(verts[j], v[i]):
                    v[i] = verts[j]
                    changed = True
            if not changed:
                break
        a, b = v[:, 0], v[:, 1]
        best = max(best, max(a @ H @ b, -(a @ H @ b)))
    return best


def polygon_area(P):
    ang = np.arctan2(P[:, 1], P[:, 0])
    P = P[np.argsort(ang)]
    x, y = P[:, 0], P[:, 1]
    return 0.5 * abs(x @ np.roll(y, -1) - y @ np.roll(x, -1))


def polar_area(verts, M=4000):
    """Area of B_n = {x : max_k <verts_k, x> ≤ 1} via radial function."""
    phi = 2 * np.pi * np.arange(M) / M
    u = np.stack([np.cos(phi), np.sin(phi)], 1)
    rho = 1.0 / np.max(u @ verts.T, 1)
    return 0.5 * np.sum(rho**2) * 2 * np.pi / M


def lp_ball(p, V=200):
    t = 2 * np.pi * np.arange(V) / V
    c, s = np.cos(t), np.sin(t)
    r = (np.abs(c) ** p + np.abs(s) ** p) ** (-1 / p)
    return np.stack([r * c, r * s], 1)


def random_sym_polygon(rng, k):
    P = rng.normal(size=(k, 2)) * rng.uniform(0.3, 1.5, size=(1, 2))
    P = np.vstack([P, -P])
    from scipy.spatial import ConvexHull
    return P[ConvexHull(P).vertices]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, default=128)
    ap.add_argument("--restarts", type=int, default=8)
    ap.add_argument("--random", type=int, default=40)
    ap.add_argument("--out", default="benchmarks/m2_random_norms.jsonl")
    args = ap.parse_args()
    rng = np.random.default_rng(0)
    H = kernel(args.N)
    disk = lp_ball(2, 400)
    t_disk = sup_T(H, disk, args.restarts, rng)

    shapes = {f"dual_l{p}": lp_ball(p) for p in (1, 1.25, 1.5, 3, 4, 8)}
    shapes["dual_square"] = np.array([[1, 1], [-1, 1], [-1, -1], [1, -1.0]])
    shapes["dual_hexagon"] = lp_ball(2, 6)
    for k in range(args.random):
        shapes[f"random{k}"] = random_sym_polygon(rng, int(rng.integers(2, 7)))
    worst = ("disk", 1.0)
    with open(args.out, "w") as f:
        for name, K in shapes.items():
            T = sup_T(H, K, args.restarts, rng)
            R = T * polar_area(K) / np.pi / t_disk
            rec = {"shape": name, "verts": len(K), "supT": T, "R": R}
            f.write(json.dumps(rec) + "\n")
            print(f"{name:14s} verts={len(K):4d}  R={R:.4f}")
            if R > worst[1]:
                worst = (name, R)
    print(f"disk supT={t_disk:.6f}; worst R = {worst[1]:.4f} ({worst[0]})")


if __name__ == "__main__":
    main()
