#!/usr/bin/env python3
"""Try to beat the hemisphere with throats that REMOVE area.

Cut 2g round discs of angular radius eps out of the hemisphere and join them in pairs by flat
cylinders of length h. Short necks save area but open shortcuts. Let delta be the largest
shortcut, max(arc(x, y) - d(x, y)) over rim points. Gluing a flat collar of height delta/2 to the
rim removes every shortcut and costs pi * delta. So

    A = 2 pi - 4 pi g (1 - cos eps) + 2 pi sin(eps) sum(h_i) + pi delta

is the area of a genuine genus-g filling, up to discretisation: distances come from a visibility
graph on rim and mouth points, which over-estimates them, so A is slightly under-estimated.
"""
import argparse
import json
import pathlib
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from scipy.optimize import differential_evolution
from scipy.sparse.csgraph import shortest_path

OUT = pathlib.Path(__file__).resolve().parents[2] / "results/throats/shortcut_search.json"


def graph(centres, eps, hs, twists, k, n):
    """Dense length matrix on n rim points and k points on each of the 2g mouths."""
    a = 2 * np.pi * np.arange(n) / n
    pts = [np.stack([np.cos(a), np.sin(a), 0 * a], 1)]
    phi = 2 * np.pi * np.arange(k) / k
    for c in centres:
        e = np.array([-c[1], c[0], 0.0])
        e = e / np.linalg.norm(e) if np.hypot(c[0], c[1]) > 1e-9 else np.array([1.0, 0, 0])
        f = np.cross(c, e)
        pts.append(np.cos(eps) * c + np.sin(eps) * (np.outer(np.cos(phi), e)
                                                    + np.outer(np.sin(phi), f)))
    P = np.concatenate(pts)
    G = np.clip(P @ P.T, -1, 1)
    W = np.arccos(G)
    # An edge is blocked when its great arc enters a mouth: the largest inner product of the
    # centre c with the arc exceeds cos(eps).
    S = np.sqrt(np.maximum(1 - G * G, 1e-18))
    blocked = np.zeros(W.shape, bool)
    for c in centres:
        p = P @ c
        A, B = p[:, None], p[None, :]
        t = (B - A * G) / S                       # derivative at the start of the arc
        inner = (t > 0) & ((A - B * G) / S > 0)   # the maximum is interior
        blocked |= inner & (np.sqrt(A * A + t * t) > np.cos(eps) + 1e-9)
    W[blocked] = np.inf
    r = np.sin(eps)
    gap = np.abs(phi[:, None] - phi[None, :])
    gap = np.minimum(gap, 2 * np.pi - gap)
    for i in range(len(hs)):
        p, q = n + 2 * i * k, n + (2 * i + 1) * k
        for z in (p, q):
            W[z:z + k, z:z + k] = np.minimum(W[z:z + k, z:z + k], r * gap)
        d = np.abs((phi[:, None] + phi[None, :] + twists[i] + np.pi) % (2 * np.pi) - np.pi)
        C = np.maximum(np.hypot(hs[i], r * d), 1e-12)
        W[p:p + k, q:q + k] = np.minimum(W[p:p + k, q:q + k], C)
        W[q:q + k, p:p + k] = W[p:p + k, q:q + k].T
    return W


def evaluate(centres, eps, hs, twists, k=24, n=72):
    """Return (repaired area, shortcut delta)."""
    W = graph(centres, eps, hs, twists, k, n)
    D = shortest_path(W, method="D", directed=False, indices=np.arange(n))[:, :n]
    j = np.arange(n)
    arc = np.abs(j[:, None] - j[None, :])
    arc = np.minimum(arc, n - arc) * 2 * np.pi / n
    delta = max(0.0, float((arc - D).max()))
    g = len(hs)
    area = (2 * np.pi - 4 * np.pi * g * (1 - np.cos(eps))
            + 2 * np.pi * np.sin(eps) * float(np.sum(hs)) + np.pi * delta)
    return area, delta


def decode(x, g, eps):
    """Parameters: for each handle z1, a1, bearing, separation, h, twist (z = height)."""
    C, hs, tw = [], [], []
    for i in range(g):
        z, a, b, sep, h, t = x[6 * i:6 * i + 6]
        c = np.array([np.sqrt(1 - z * z) * np.cos(a), np.sqrt(1 - z * z) * np.sin(a), z])
        e = np.array([-np.sin(a), np.cos(a), 0.0])
        f = np.cross(c, e)
        C += [c, np.cos(sep) * c + np.sin(sep) * (np.cos(b) * e + np.sin(b) * f)]
        hs.append(h)
        tw.append(t)
    return np.array(C), np.array(hs), np.array(tw)


def valid(C, eps):
    if C[:, 2].min() < np.sin(eps):
        return False
    G = C @ C.T - 2 * np.eye(len(C))
    return G.max() <= np.cos(2 * eps) + 1e-12


def objective(x, g, eps):
    C, hs, tw = decode(x, g, eps)
    if not valid(C, eps):
        return 50.0
    return evaluate(C, eps, hs, tw)[0]


def search(job):
    g, eps, h_max, seed, maxiter = job
    zmin = np.sin(eps)
    box = [(zmin, 1), (0, 2 * np.pi), (0, 2 * np.pi), (2 * eps, 2.6), (0, h_max),
           (0, 2 * np.pi)] * g
    res = differential_evolution(objective, box, args=(g, eps), seed=seed, popsize=6,
                                 maxiter=maxiter, tol=1e-9, polish=False)
    C, hs, tw = decode(res.x, g, eps)
    if not valid(C, eps):
        return dict(genus=g, eps=eps, h_max=h_max, seed=seed, feasible=False)
    area, delta = evaluate(C, eps, hs, tw, k=64, n=240)
    sep = [float(np.arccos(np.clip(C[2 * i] @ C[2 * i + 1], -1, 1))) for i in range(g)]
    return dict(genus=g, eps=eps, h_max=h_max, seed=seed, feasible=True, area_search=res.fun,
                area=area, delta=delta, h=hs.tolist(), sep=sep, evals=int(res.nfev),
                removed=4 * np.pi * g * (1 - np.cos(eps)),
                floor=2 * np.pi - g * (2 * np.pi * np.sin(eps)) ** 2 / np.pi)


def slice_grid(eps=0.15, ns=22, nh=22):
    """Genus 1, mouths symmetric about the pole: excess area against separation and h."""
    seps = np.linspace(2 * eps, 2.4, ns)
    hs = np.linspace(0, 2.4, nh)
    Z, D = np.zeros((nh, ns)), np.zeros((nh, ns))
    for j, s in enumerate(seps):
        C = np.array([[np.sin(s / 2), 0, np.cos(s / 2)], [-np.sin(s / 2), 0, np.cos(s / 2)]])
        for i, h in enumerate(hs):
            Z[i, j], D[i, j] = evaluate(C, eps, [h], [np.pi], k=32, n=96)
    return dict(eps=eps, sep=seps.tolist(), h=hs.tolist(), area=Z.tolist(), delta=D.tolist())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--iters", type=int, default=30)
    a = ap.parse_args()
    # h_max = 0 forces zero-length necks; h_max = 2.6 leaves the length free.
    jobs = [(1, e, h, sd, a.iters) for e in (0.05, 0.1, 0.2, 0.3) for h in (0.0, 2.6)
            for sd in (0, 1)]
    jobs += [(2, 0.1, 2.6, 0, a.iters), (2, 0.2, 2.6, 0, a.iters), (3, 0.1, 2.6, 0, a.iters),
             (3, 0.2, 2.6, 0, a.iters)]
    with ProcessPoolExecutor(a.workers) as ex:
        grid = ex.submit(slice_grid)
        runs = list(ex.map(search, jobs))
        grid = grid.result()
    for r in runs:
        if r["feasible"]:
            print(f"g={r['genus']} eps={r['eps']:.2f} hmax={r['h_max']} A-2pi="
                  f"{r['area'] - 2 * np.pi:+.5f} (search {r['area_search'] - 2 * np.pi:+.5f}) "
                  f"delta={r['delta']:.4f} saved={r['removed']:.4f} "
                  f"h={np.round(r['h'], 3)} sep={np.round(r['sep'], 3)} n={r['evals']}")
        else:
            print("infeasible", r)
    print("grid min excess", np.min(grid["area"]) - 2 * np.pi)
    OUT.write_text(json.dumps(dict(runs=runs, slice=grid), indent=1))


if __name__ == "__main__":
    main()
