"""Dehn constants against shortcut factors: data for visualizations/dehn.

A loop of length l has a filling of area C l^2 and shortcut factor
delta = min d(a, b) / d_loop(a, b).  Gromov's conjecture, relaxed to shortcuts, is C >= delta^2 / 2pi.

A rotationally symmetric disc with rim radius function f increasing from 0 to 1 is described by the
weights w = dr/df on a grid of f.  With Clairaut constant c, a geodesic between rim points has
  swept angle  phi(c) = 2 sum w [arccos(c/f)],   length  L(c) = 2 sum w [sqrt(f^2 - c^2)],
exact when f is piecewise linear, and area = 2pi sum w (f1^2 - f0^2)/2.  All are linear in w, so the
least area at a given delta is a linear program.
"""
import json
import os

import numpy as np
from scipy.optimize import linprog

OUT = os.path.join(os.path.dirname(__file__), "..", "..", "results", "dehn")
PROVED = 6.0289 / (4 * np.pi**2)   # any genus, oriented, DeltaSurfaceBound.riemannianArea_ge
SHARP = 1 / (2 * np.pi)            # hemisphere; proved for discs and genus 1
EUCLID = 1 / (4 * np.pi)


def kernels(f, c):
    """Rows: Clairaut constants c. Columns: cells of the grid f."""
    fc = np.maximum(f[None, :], c[:, None])
    ang = np.arccos(np.clip(c[:, None] / np.maximum(fc, 1e-300), -1, 1))
    length = np.sqrt(np.maximum(fc**2 - c[:, None] ** 2, 0))
    return 2 * np.diff(ang, axis=1), 2 * np.diff(length, axis=1)


def sample_c(f, k=8):
    """Clairaut constants inside every cell, clustered at the nodes, where phi(c) turns fastest."""
    t = (1 - np.cos(np.pi * (np.arange(k) + .5) / k)) / 2
    t = np.concatenate([[1e-6, 1e-4], t, [1 - 1e-4, 1 - 1e-6]])
    return (f[:-1, None] + np.diff(f)[:, None] * t).ravel()


def evaluate(f, w, K=None):
    """(C, delta) of the disc with weights w.

    Every shortest path between rim points is a Clairaut geodesic with phi <= pi, a diameter or a rim
    arc.  Where phi(c) crosses pi between two samples, L is interpolated (dL = c dphi).
    """
    A, B = K if K is not None else kernels(f, sample_c(f))
    phi, length = A @ w, B @ w
    ok = (phi <= np.pi + 1e-12) & (phi > 1e-9)
    ratio = np.min(length[ok] / phi[ok]) if ok.any() else np.inf
    i = np.flatnonzero((phi[:-1] - np.pi) * (phi[1:] - np.pi) < 0)
    if len(i):
        t = (np.pi - phi[i]) / (phi[i + 1] - phi[i])
        ratio = min(ratio, np.min(length[i] + t * (length[i + 1] - length[i])) / np.pi)
    delta = min(1.0, 2 * np.sum(w * np.diff(f)) / np.pi, ratio)
    area = np.pi * np.sum(w * np.diff(f**2))
    return area / (4 * np.pi**2), float(delta)


def lp(delta, n=300, m=300):
    """Least area with L(c) >= delta phi(c) for all c and diameter 2R >= delta pi.

    Needs delta < 1: near the rim L/phi = sin(t)/t < 1 for every finite slope, so delta = 1 is only a
    limit of piecewise linear profiles.
    """
    # The optimal profile has a vertical tangent at f = delta, so the grid is refined there.
    t = np.linspace(0, np.pi / 2, n + 1)
    f = np.unique(np.concatenate([delta * np.sin(t), np.linspace(delta, 1, 60)]))
    f = f[np.concatenate([[True], np.diff(f) > 1e-12])]
    c = np.concatenate([delta * np.sin((np.arange(m) + .5) * np.pi / 2 / m),
                        delta + (1 - delta) * (np.arange(40) + .5) / 40])
    A, B = kernels(f, c)
    cost = np.pi * np.diff(f**2)
    G = np.vstack([B - delta * A, 2 * np.diff(f)[None, :]])
    h = np.zeros(len(c) + 1)
    h[-1] = delta * np.pi
    sc = np.maximum(np.diff(f), 1e-12)
    res = linprog(cost / sc, A_ub=-G / sc, b_ub=-h, bounds=(0, None), method="highs")
    assert res.status == 0, res.message
    w = res.x / sc
    y = np.maximum(-res.ineqlin.marginals, 0)
    # A dual point rescaled to exact feasibility gives a certified lower bound on the grid.
    slack = np.max((G.T @ y) / cost)
    return f, w, c, y, dict(delta=delta, area=float(res.fun), dual=float(y @ h / max(slack, 1)),
                            predicted=2 * np.pi * delta**2)


def constant_curvature():
    rows = []
    for th in np.linspace(.02, np.pi / 2, 60):
        rows.append(("sphere", th, 1 / (2 * np.pi * (1 + np.cos(th))), 2 * th / (np.pi * np.sin(th))))
    for r in np.geomspace(.02, 12, 90):
        rows.append(("hyperbolic", r, 1 / (2 * np.pi * (1 + np.cosh(r))), 2 * r / (np.pi * np.sinh(r))))
    for a in np.linspace(.35, 6, 120) * 2 * np.pi:
        d = 4 / a if a >= 2 * np.pi else 4 * np.sin(a / 4) / a
        rows.append(("cone", a, 1 / (2 * a), d))
    return rows


def check_families(rows):
    """Recompute some closed forms with the Clairaut code."""
    f, worst = np.sin(np.linspace(0, np.pi / 2, 1500)), 0
    for kind, p, C, d in rows[::7]:
        if kind == "sphere" and p < 1.5:
            r = np.arcsin(f * np.sin(p)) / np.sin(p)
        elif kind == "hyperbolic" and p < 4:
            r = np.arcsinh(f * np.sinh(p)) / np.sinh(p)
        elif kind == "cone":
            r = f * 2 * np.pi / p
        else:
            continue
        C2, d2 = evaluate(f, np.diff(r) / np.diff(f))
        worst = max(worst, abs(C2 - C), abs(d2 - d))
    return worst


def random_discs(num=6000, seed=1):
    rng = np.random.default_rng(seed)
    f = np.concatenate([np.linspace(0, .9, 60), 1 - np.geomspace(.1, 1e-4, 40)[1:], [1.0]])
    mid = (f[1:] + f[:-1]) / 2
    K = kernels(f, sample_c(f))
    pts = []
    for _ in range(num):
        lw = rng.normal(0, .7) + sum(rng.normal(0, .8 / k) * np.cos(k * np.pi * mid) for k in (1, 2, 3, 4))
        if rng.random() < .6:          # vertical tangent somewhere, as for a dome, then a flare
            b = rng.uniform(.3, 1)
            lw = lw - .5 * np.log(np.abs(1 - (mid / b) ** 2) + 1e-3) - 3 * rng.random() * (mid > b)
        pts.append(evaluate(f, np.exp(lw), K))
    return np.array(pts)


def lattice_polygons(nmax=8):
    """Self-avoiding polygons in Z^2 up to translation: (half length, area, shortcut factor)."""
    out, best, paths = {}, {}, {}
    steps = ((1, 0), (0, 1), (-1, 0), (0, -1))
    for n in range(2, nmax + 1):
        seen, N = [], 2 * n
        path = [(0, 0), (1, 0)]
        used = set(path)

        def rec():
            x, y = path[-1]
            if len(path) == N:
                if abs(x) + abs(y) == 1:
                    P = np.array(path)
                    Q = np.roll(P, -1, 0)
                    area = np.sum(P[:, 0] * Q[:, 1] - Q[:, 0] * P[:, 1]) / 2
                    if area > 0:
                        seen.append((int(area), tuple(path)))
                return
            for dx, dy in steps:
                q = (x + dx, y + dy)
                # (0, 0) is the lowest, then leftmost vertex: each polygon is found once.
                if q in used or q[1] < 0 or (q[1] == 0 and q[0] < 0):
                    continue
                if abs(q[0]) + abs(q[1]) > N - len(path):
                    continue
                path.append(q)
                used.add(q)
                rec()
                used.discard(q)
                path.pop()

        rec()
        i = np.arange(N)
        arc = np.abs(i[:, None] - i[None, :])
        arc = np.minimum(arc, N - arc)
        rows = []
        for area, p in seen:
            P = np.array(p)
            d = np.abs(P[:, None] - P[None]).sum(-1)
            rows.append((area, float(np.min(d[arc > 0] / arc[arc > 0]))))
        out[n] = rows
        k = max(range(len(seen)), key=lambda j: (rows[j][0], rows[j][1]))
        best[n] = seen[k][1]
        paths[n] = [q for _, q in seen]
    return out, best, paths


def main():
    os.makedirs(OUT, exist_ok=True)
    fam = constant_curvature()
    err = check_families(fam)
    print("closed forms against Clairaut code, worst difference", err)
    lps, prof = [], {}
    for d in np.round(np.append(np.linspace(.2, .95, 16), .99), 3):
        f, w, c, y, s = lp(float(d))
        s["C_check"], s["delta_check"] = evaluate(f, w)
        lps.append(s)
        prof[f"f_{d}"], prof[f"w_{d}"], prof[f"c_{d}"], prof[f"y_{d}"] = f, w, c, y
        print({k: round(v, 5) for k, v in s.items()})
    R = random_discs()
    q = R[:, 1] ** 2 * SHARP / R[:, 0]
    print("random discs", len(R), "max delta^2/(2 pi C)", q.max())
    polys, best, _ = lattice_polygons()
    table = []
    for n, rows in polys.items():
        a = np.array(rows)
        table.append(dict(n=n, polygons=len(a), max_area=int(a[:, 0].max()), dehn_formula=n * n // 4,
                          isometric_floor=n * (n - 1) // 2, max_shortcut_factor=float(a[:, 1].max()),
                          isometric=int((a[:, 1] == 1).sum())))
        print(table[-1])
    np.savez_compressed(os.path.join(OUT, "dehn_data.npz"), random=R, **prof,
                        **{f"poly_{n}": np.array(r) for n, r in polys.items()},
                        **{f"best_{n}": np.array(p) for n, p in best.items()})
    json.dump(dict(constants=dict(euclid=EUCLID, proved_any_genus=PROVED, sharp=SHARP),
                   closed_form_check=err, families=[[k, float(p), float(C), float(d)] for k, p, C, d in fam],
                   lp=lps, random_discs=dict(count=len(R), max_ratio=float(q.max())),
                   lattice=table), open(os.path.join(OUT, "dehn_data.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
