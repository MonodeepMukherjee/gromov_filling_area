#!/usr/bin/env python3
"""Limit of the two-pencil bound when both handles of a genus-2 filling are pinched to points.

The double cover tends to a round sphere with torus tails at +-p, +-q.  The two antipodal
degree-3 pencils tend to the two cubic maps with critical points +-p, +-q,
    f_b(u) = u (u^2 + b)/(1 + b u^2),   b^2 - s b - 3 = 0,   s = a^2 + a^-2,   p, q = +-a.
Weak duality: if phi >= 0 is an even density on S^2 for which every odd component of
f_b^{-1}(line), for both b, has length >= pi, then NO weights on those curves can prove more than
Area(phi)/2pi.  We minimise that area over polynomials of degree <= L (a convex QP)
and rescale by the shortest curve in a separate, denser sample.  So the values are upper bounds
for the limit of the joint bound, up to quadrature and to the sampling of lines.
"""
import argparse
import json
import math
from multiprocessing import Pool

import brill_noether_monodromy as bn  # sets the BLAS thread limits before numpy
import numpy as np
from brill_noether_two_pencils import SIGN, homog, joint_bound, match, real_form, to_sphere


def cubics(delta):
    """The parameters (a, b_1, b_2) when p and q are at angle delta in RP^2 (0 < delta <= pi/2)."""
    a = math.tan((math.pi - delta) / 4)  # p, q = +-a are 2 * 2 atan(a) = pi - delta apart
    s = a * a + 1 / (a * a)
    r = math.sqrt(s * s + 12)
    return a, (s - r) / 2, (s + r) / 2


def preimages(b, x):
    """The three u with f_b(u) = x, as unit vectors (n, 3, 3)."""
    p, q = homog(x)
    # q (u^3 + b u) = p (1 + b u^2); p/q ranges over the closed sphere, so use 1/u if q is small
    c = np.stack([-p, b * q, -b * p, q], 1)
    flip = np.abs(c[:, 0]) > np.abs(c[:, 3])
    c = np.where(flip[:, None], c[:, ::-1], c)
    M = np.zeros((len(c), 3, 3), complex)
    M[:, 1, 0] = M[:, 2, 1] = 1
    M[:, :, 2] = -c[:, :3] / c[:, 3:]
    r = np.linalg.eigvals(M)
    f, one = flip[:, None], np.ones_like(r)
    return to_sphere(np.where(f, one, r), np.where(f, r, one))


def basis(x, L):
    """X^2i Y^2j Z^2k with i + j + k = L/2: every polynomial of degree <= L on S^2 that is even in
    each coordinate.  The configuration has these reflection symmetries and the problem is convex,
    so an optimal density can be taken of this form."""
    h = L // 2
    X, Y, Z = (np.stack([(x[..., i] ** 2) ** k for k in range(h + 1)], -1) for i in range(3))
    return np.stack([X[..., i] * Y[..., j] * Z[..., h - i - j]
                     for i in range(h + 1) for j in range(h + 1 - i)], -1)


def gram(L):
    """Mean over S^2 of products of basis functions, from the exact monomial integrals."""
    h = L // 2
    ex = [(i, j, h - i - j) for i in range(h + 1) for j in range(h + 1 - i)]

    def mean(e):  # mean of X^2a Y^2b Z^2c
        return math.exp(sum(math.lgamma(k + 0.5) for k in e) - math.lgamma(sum(e) + 1.5)
                        - 3 * math.lgamma(0.5) + math.lgamma(1.5))
    return np.array([[mean([p + q for p, q in zip(u, v)]) for v in ex] for u in ex])


def curve_rows(b, normals, L, M=200):
    """For every odd component of f_b^{-1}(line): the integrals of the harmonics along it."""
    rows, skipped = [], 0
    t = np.linspace(0, math.pi, M + 1)
    for n in np.array_split(normals, max(1, len(normals) // 60)):
        e = np.cross(n, [0.3, 0.5, 0.81])
        e /= np.linalg.norm(e, axis=1)[:, None]
        g = np.cross(n, e)
        x = np.cos(t)[None, :, None] * e[:, None] + np.sin(t)[None, :, None] * g[:, None]
        f = preimages(b, x.reshape(-1, 3)).reshape(len(n), M + 1, 3, 3)
        good = np.ones(len(n), bool)
        lab = np.tile(np.arange(3), (len(n), 1))
        tr = [f[:, 0]]
        for k in range(M):
            P, bad = match(f[:, k], f[:, k + 1])
            good &= bad < 0.6
            lab = np.take_along_axis(P, lab, 1)
            tr.append(np.take_along_axis(f[:, k + 1], lab[..., None], 1))
        tr = np.stack(tr, 1)  # (lines, time, label, 3), continuous in time
        back, _ = match(-tr[:, -1], tr[:, 0])
        k = bn.cycle_lengths(back)
        d = np.diff(tr, axis=1)
        ds = 2 * np.arcsin(np.minimum(np.linalg.norm(d, axis=-1) / 2, 1))
        mid = tr[:, 1:] + tr[:, :-1]
        mid /= np.linalg.norm(mid, axis=-1)[..., None]
        I = np.einsum("lts,ltsh->lsh", ds, basis(mid, L))
        skipped += int((~good).sum())
        for i in np.flatnonzero(good):
            for s in range(3):
                if k[i, s] == 1:
                    rows.append(I[i, s])
            if (k[i] == 3).all():
                rows.append(I[i].sum(0))
    return np.array(rows), skipped


def dual_metric(job):
    """An explicit density and the bound Area(phi)/2pi it gives, for the pencils in `use`."""
    from scipy.optimize import nnls
    delta, L, use, nfit, ntest = job
    bs = [cubics(delta)[1 + i] for i in use]
    rng = np.random.default_rng(1)
    A = np.concatenate([curve_rows(b, bn.random_points(nfit, rng), L)[0] for b in bs]) / math.pi
    root = np.linalg.cholesky(gram(L))  # mean phi^2 = |root^T c|^2
    B = np.linalg.solve(root, A.T).T
    act = np.argsort(B @ B.T.mean(1))[:200]
    for _ in range(60):  # least |y| with B y >= 1 (Lawson-Hanson LDP) on a growing active set
        E = np.vstack([B[act].T, np.ones(len(act))])
        r = E @ nnls(E, np.r_[np.zeros(B.shape[1]), 1.0], maxiter=100000)[0]
        y = r[:-1] / (1 - r[-1])
        v = B @ y
        new = np.setdiff1d(np.argsort(v)[:60], act)
        if v.min() > 1 - 1e-4 or not len(new):
            break
        act = np.concatenate([act, new])
    c = np.linalg.solve(root.T, y)
    T, skipped = zip(*(curve_rows(b, bn.random_points(ntest, rng), L) for b in bs))
    T = np.concatenate(T) / math.pi
    low = float((T @ c).min())
    phi = basis(bn.random_points(50000, rng), L) @ c
    one = np.array(
        [math.factorial(L // 2) / (math.factorial(i) * math.factorial(j)
                                   * math.factorial(L // 2 - i - j))
         for i in range(L // 2 + 1) for j in range(L // 2 + 1 - i)])  # (X^2+Y^2+Z^2)^(L/2)
    length = T @ one
    return dict(delta=delta, L=L, pencils=list(use), bound=float(y @ y / low ** 2),
                before_rescaling=float(y @ y), shortest_before_rescaling=low,
                phi_min=float(phi.min()), phi_max=float(phi.max()),
                shortest_round=float(length.min()), median_round=float(np.median(length)),
                skipped_lines=int(sum(skipped)), coefficients=c.tolist())


def cuspidal_form(delta):
    """The real (3,3) form of the image of u -> (f_b1(u), f_b2(u)); it has cusps at +-p, +-q."""
    _, b1, b2 = cubics(delta)
    rng = np.random.default_rng(0)
    u = rng.normal(size=60) + 1j * rng.normal(size=60)

    def f(b):
        v = np.stack([u * (u * u + b), 1 + b * u * u])
        return v / np.linalg.norm(v, axis=0)
    z, w = f(b1), f(b2)
    A = np.stack([z[0] ** i * z[1] ** (3 - i) * w[0] ** j * w[1] ** (3 - j)
                  for i in range(4) for j in range(4)], 1)
    sv = np.linalg.svd(A)
    a = sv[2][-1].conj().reshape(4, 4)
    refl = (SIGN * a.conj())[::-1, ::-1]
    a = a * np.sqrt(np.vdot(a, refl) / abs(np.vdot(a, refl)))  # fix the phase
    assert sv[1][-1] < 1e-10 < 1e-3 < sv[1][-2]
    assert np.allclose(a, (SIGN * a.conj())[::-1, ::-1], atol=1e-8)
    return a / np.linalg.norm(a)


def smoothing_job(job):
    """Joint bound (cell weights) on the smooth genus-4 curve F_0 + t G, G a random real form."""
    delta, t, seed = job
    a = cuspidal_form(delta) + t * real_form(np.random.default_rng(seed).normal(size=32))
    try:
        return dict(delta=delta, t=t, seed=seed, bounds=joint_bound(a, seed, 600))
    except ArithmeticError as e:
        return dict(delta=delta, t=t, seed=seed, error=str(e))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("stage", choices=("dual", "smooth"))
    ap.add_argument("--workers", type=int, default=2)
    a = ap.parse_args()
    deg = math.pi / 180
    if a.stage == "smooth":
        jobs = [(90 * deg, 10.0 ** -k, s) for k in (1, 2, 3, 4, 5) for s in (1, 2, 3)]
        with Pool(a.workers) as pool:
            res = pool.map(smoothing_job, jobs, 1)
        json.dump(res, open(bn.OUT / "smoothing.json", "w"), indent=1)
        for r in res:
            print(f"{r['t']:.0e}", r["seed"], r.get("error") or np.round(r["bounds"], 3).tolist())
        return
    jobs = [(d * deg, 8, (0, 1), 1500, 3000) for d in (10, 20, 35, 50, 70, 90)]
    jobs += [(d * deg, 8, (i,), 1500, 3000) for d in (10, 50, 90) for i in (0, 1)]
    jobs += [(90 * deg, L, (0, 1), 1500, 3000) for L in (2, 4, 12, 16)]
    with Pool(a.workers) as pool:
        res = pool.map(dual_metric, jobs, 1)
    json.dump(res, open(bn.OUT / "degeneration.json", "w"), indent=1)
    for r in res:
        print(round(r["delta"] / deg), "L", r["L"], r["pencils"],
              *(f"{k}={r[k]:.4f}" for k in ("bound", "shortest_before_rescaling", "phi_min",
                                            "phi_max", "shortest_round", "median_round")),
              r["skipped_lines"])


if __name__ == "__main__":
    main()
