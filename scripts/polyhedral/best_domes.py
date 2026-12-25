#!/usr/bin/env python3
"""Search for the best polyhedral dome with 2m cone points.

Minimises rho = pi Area / (4 D^2) over centrally symmetric convex polyhedra conv(+-v_1, ..., +-v_m).
Each step lists all antipodal closed geodesics within a few percent of the shortest one,
linearises their lengths and the area in the vertices, and solves a linear program in a trust
region.  The first variation of a closed geodesic does not see its own crossing points move, so
the length of a corridor has the exact gradient  sum (unit segment) x (barycentric weights).

    python3 scripts/memguard.py --max-gb 3 -- python3 scripts/polyhedral/best_domes.py 3 12 --starts 16
"""
from __future__ import annotations

import argparse
import json
import math
import time
from concurrent.futures import ProcessPoolExecutor

import highspy
import numpy as np

from domes import OUT, crossing_points, hull_faces, loops, mesh, solids


def area_grad(X, org):
    T = org.reshape(-1, 3)
    a, b, c = X[T[:, 0]], X[T[:, 1]], X[T[:, 2]]
    N = np.cross(b - a, c - a)
    s = np.linalg.norm(N, axis=1)
    n = N / s[:, None]
    G = np.zeros_like(X)
    for i, (p, q) in enumerate(((b, c), (c, a), (a, b))):
        np.add.at(G, T[:, i], 0.5 * np.cross(n, q - p))
    return s.sum() / 2, G


def loop_grad(X, org, twin, anti, corridor):
    P, w, G = crossing_points(X, org, twin, anti, corridor)
    end = org[3 * (np.array(G) // 3) + (np.array(G) + 1) % 3]
    seg = np.diff(P, axis=0)
    ln = np.linalg.norm(seg, axis=1)
    u = seg / np.maximum(ln, 1e-300)[:, None]
    dp = np.zeros((len(P), 3))
    dp[1:] += u
    dp[:-1] -= u
    g = np.zeros_like(X)
    np.add.at(g, org[G], (1 - np.array(w))[:, None] * dp)
    np.add.at(g, end, np.array(w)[:, None] * dp)
    return ln.sum(), g


def evaluate(P, spread):
    X = np.vstack([P, -P])
    faces = hull_faces(X)
    if len({v for f in faces for v in f}) < len(X):
        return None
    org, twin, anti = mesh(faces, len(X))
    D, L = loops(X, faces, spread)
    A, gA = area_grad(X, org)
    m = len(P)
    fold = lambda g: g[:m] - g[m:]
    rows = [(ln, fold(loop_grad(X, org, twin, anti, c)[1])) for ln, c in L[:400]]
    return math.pi * A / (4 * D * D), D, A, fold(gA), rows


def step(rows, D, A, gA, r):
    """max 2 t / D - gA.d / A  subject to  t <= length_c + grad_c . d,  |d| <= r."""
    nv = gA.size + 1
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 1)
    h.addVars(nv, np.r_[np.full(nv - 1, -r), 0.0], np.r_[np.full(nv - 1, r), 10 * D])
    h.changeColsCost(nv, np.arange(nv, dtype=np.int32), np.r_[gA.ravel() / A, -2 / D])
    R = np.array([np.r_[-g.ravel(), 1.0] for _, g in rows])
    b = np.array([ln for ln, _ in rows])
    k = len(b)
    h.addRows(k, np.full(k, -highspy.kHighsInf), b, R.size,
              (np.arange(k) * nv).astype(np.int32),
              np.tile(np.arange(nv, dtype=np.int32), k), R.ravel())
    h.run()
    return np.array(h.getSolution().col_value)[:-1].reshape(gA.shape)


def descend(P, iters=150, r=0.05, spread=0.04):
    P = P / math.sqrt((P ** 2).sum(1).mean())
    cur = evaluate(P, spread)
    if cur is None:
        return math.inf, P
    for _ in range(iters):
        rho, D, A, gA, rows = cur
        d = step(rows, D, A, gA, r)
        new = evaluate(P + d, spread)
        if new is not None and new[0] < rho - 1e-10:
            gain = rho - new[0]
            P, cur = P + d, new
            s = math.sqrt((P ** 2).sum(1).mean())
            r = min(r * 1.4, 0.2)
            if gain < 1e-9 and r < 1e-5:
                break
            if abs(s - 1) > 0.05:
                P = P / s
                cur = evaluate(P, spread)
        else:
            r *= 0.4
            if r < 1e-7:
                break
    return cur[0], P


def spread_points(m, rng, steps=60):
    """Random +-points pushed apart, as a start."""
    P = rng.normal(size=(m, 3))
    P /= np.linalg.norm(P, axis=1)[:, None]
    for _ in range(steps):
        X = np.vstack([P, -P])
        d = P[:, None] - X[None]
        q = (d ** 2).sum(2)
        q[np.arange(m), np.arange(m)] = np.inf
        P = P + 0.3 / m * (d / q[..., None] ** 1.5).sum(1) / 2
        P /= np.linalg.norm(P, axis=1)[:, None]
    return P


def job(arg):
    m, seed = arg
    rng = np.random.default_rng(1000 * m + seed)
    P = spread_points(m, rng, int(rng.integers(0, 80)))
    P = P * rng.uniform(0.95, 1.05, (m, 1))
    try:
        return (*descend(P), seed)
    except (AssertionError, ValueError, KeyError, ZeroDivisionError) as e:
        return math.inf, P, seed


def solid_job(arg):
    """Descent from a classical solid, or from a slightly deformed copy (seed > 0)."""
    name, seed = arg
    P = solids()[name]
    P = P[:len(P) // 2]
    P = P / math.sqrt((P ** 2).sum(1).mean())
    P = P + 0.01 * seed * np.random.default_rng(seed).normal(size=P.shape)
    try:
        return (*descend(P), name)
    except (AssertionError, ValueError, KeyError, ZeroDivisionError):
        return math.inf, P, name


def from_solids(ex, best, path, limit=62):
    names = [k for k, X in solids().items() if len(X) <= limit]
    for rho, P, name in ex.map(solid_job, [(k, s) for k in names for s in range(5)]):
        v = str(2 * len(P))
        if rho < best.get(v, {"rho": math.inf})["rho"] - 1e-9:
            print(f"V {v}: {rho:.6f} from {name}", flush=True)
            best[v] = dict(rho=rho, points=P.tolist(), seed=name)
    path.write_text(json.dumps(best))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("lo", type=int)
    ap.add_argument("hi", type=int)
    ap.add_argument("--starts", type=int, default=16)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--solids", action="store_true", help="start from the classical solids")
    a = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    path = OUT / "best_domes.json"
    best = json.loads(path.read_text()) if path.exists() else {}
    with ProcessPoolExecutor(a.workers) as ex:
        if a.solids:
            from_solids(ex, best, path)
            return
        for m in range(a.lo, a.hi + 1):
            t0 = time.time()
            res = sorted(ex.map(job, [(m, s) for s in range(a.starts)]), key=lambda q: q[0])
            old = best.get(str(2 * m), {"rho": math.inf})
            if res[0][0] < old["rho"]:
                best[str(2 * m)] = dict(rho=res[0][0], points=res[0][1].tolist(), seed=res[0][2])
                path.write_text(json.dumps(best))
            print(f"V {2 * m:3d}: best {res[0][0]:.6f}  next "
                  + " ".join(f"{q[0]:.5f}" for q in res[1:5]) + f"  ({time.time() - t0:.0f} s)",
                  flush=True)


if __name__ == "__main__":
    main()
