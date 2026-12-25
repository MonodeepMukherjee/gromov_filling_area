#!/usr/bin/env python3
"""Polyhedral domes: halves of centrally symmetric convex polyhedra as fillings of the circle.

Let P be a centrally symmetric convex polyhedron and D = min_x d(x, -x), measured along its
surface.  A shortest antipodal path and its mirror image form a closed geodesic of length 2D.
It cuts P into two congruent discs, and each disc fills its rim without shortcuts.  Relative to
the hemisphere with the same rim the area is
    rho(P) = (Area(P)/2) / (2 D^2 / pi) = pi Area(P) / (4 D^2) >= 1      (Pu's inequality).

D is exact up to rounding: a shortest loop is straight in the unfolding of the triangles it
crosses, and it is the axis of the glide reflection that carries the first edge to its antipode.
`loops` enumerates every such edge corridor up to a length bound.

    python3 scripts/polyhedral/domes.py table       # classical solids
"""
from __future__ import annotations

import itertools
import json
import math
import sys
from pathlib import Path

import numba as nb
import numpy as np
from scipy.spatial import ConvexHull

OUT = Path(__file__).resolve().parents[2] / "results" / "polyhedral"
PHI = (1 + math.sqrt(5)) / 2


# ---------------------------------------------------------------- symmetric triangulated hulls
def hull_faces(X, tol=1e-7):
    """Faces of conv(X) as vertex cycles, counterclockwise from outside.  X[i + m] = -X[i]."""
    m = len(X) // 2
    H = ConvexHull(X)
    groups = {}
    for tri, eq in zip(H.simplices, H.equations):
        key = next((k for k in groups if np.abs(np.array(k) - eq).max() < tol), tuple(eq))
        groups.setdefault(key, set()).update(int(v) for v in tri)
    faces = {}
    for eq, vs in groups.items():
        vs = sorted(vs)
        nrm = np.array(eq[:3])
        c = X[vs].mean(0)
        e = X[vs[0]] - c
        f = np.cross(nrm, e)
        vs.sort(key=lambda v: math.atan2((X[v] - c) @ f, (X[v] - c) @ e))
        faces[frozenset(vs)] = vs
    # use the mirror image of one representative for each antipodal pair of faces
    out, done = [], set()
    anti = lambda v: (v + m) % (2 * m)
    for key in sorted(faces, key=sorted):
        if key in done:
            continue
        cyc = faces[key]
        k = cyc.index(min(cyc))
        cyc = cyc[k:] + cyc[:k]
        mate = [anti(v) for v in cyc]
        assert frozenset(mate) in faces, "not centrally symmetric"
        out += [cyc, [mate[0]] + mate[:0:-1]]
        done |= {key, frozenset(mate)}
    return out


def mesh(faces, nv):
    """Half-edge arrays (org, twin, anti) of the fan triangulation of the faces."""
    m = nv // 2
    tris = [(f[0], f[i], f[i + 1]) for f in faces for i in range(1, len(f) - 1)]
    org = np.array(tris, np.int64).ravel()
    end = np.array([(b, c, a) for a, b, c in tris], np.int64).ravel()
    at = {(a, b): h for h, (a, b) in enumerate(zip(org.tolist(), end.tolist()))}
    twin = np.array([at[b, a] for a, b in zip(org.tolist(), end.tolist())])
    anti = np.array([at[(b + m) % nv, (a + m) % nv] for a, b in zip(org.tolist(), end.tolist())])
    return org, twin, anti


def area(X, org):
    T = X[org.reshape(-1, 3)]
    u, v = T[:, 1] - T[:, 0], T[:, 2] - T[:, 0]  # any dimension
    return 0.5 * np.sqrt((u ** 2).sum(1) * (v ** 2).sum(1) - (u * v).sum(1) ** 2).sum()


# ---------------------------------------------------------------- closed geodesics
@nb.njit(cache=True)
def _clip(P, k, a, b, c, Q):
    """Clip the convex polygon P[:k] by a u + b t + c >= 0 into Q; returns the new size."""
    m = 0
    for i in range(k):
        x0, y0 = P[i]
        x1, y1 = P[(i + 1) % k]
        f0, f1 = a * x0 + b * y0 + c, a * x1 + b * y1 + c
        if f0 >= 0:
            Q[m, 0], Q[m, 1] = x0, y0
            m += 1
        if (f0 > 0 and f1 < 0) or (f0 < 0 and f1 > 0):
            s = f0 / (f0 - f1)
            Q[m, 0], Q[m, 1] = x0 + s * (x1 - x0), y0 + s * (y1 - y0)
            m += 1
    return m


@nb.njit(cache=True)
def _gap(p, q, r, s):
    """Distance of the segments pq and rs (which do not cross)."""
    best = 1e300
    for a, b, c in ((p, r, s), (q, r, s), (r, p, q), (s, p, q)):
        d0, d1 = c[0] - b[0], c[1] - b[1]
        t = ((a[0] - b[0]) * d0 + (a[1] - b[1]) * d1) / (d0 * d0 + d1 * d1)
        t = min(1.0, max(0.0, t))
        best = min(best, math.hypot(b[0] + t * d0 - a[0], b[1] + t * d1 - a[1]))
    return best


@nb.njit(cache=True)
def _loops(X, org, twin, anti, bound, shrink, cap, depth_cap):
    """Antipodal closed geodesics of half length <= bound.  With shrink > 0 the bound follows the
    best value found, times (1 + shrink).  Returns lengths, corridor sizes and corridors."""
    H = len(org)
    L = np.empty(H)
    for h in range(H):
        n = 3 * (h // 3) + (h + 1) % 3
        L[h] = math.sqrt(((X[org[n]] - X[org[h]]) ** 2).sum())
    key = np.empty(H, np.int64)
    for h in range(H):
        key[h] = min(h, twin[h], anti[h], twin[anti[h]])
    val, size = np.empty(cap), np.empty(cap, np.int64)
    way = np.empty((cap, depth_cap), np.int32)
    found = 0
    gate = np.empty(depth_cap + 1, np.int64)
    lp, rp = np.empty((depth_cap + 1, 2)), np.empty((depth_cap + 1, 2))
    ap = np.empty((depth_cap + 1, 2))
    poly = np.empty((depth_cap + 1, 4 * depth_cap + 16, 2))
    tmp = np.empty((4 * depth_cap + 16, 2))
    npoly = np.empty(depth_cap + 1, np.int64)
    state = np.empty(depth_cap + 1, np.int64)
    for h0 in range(H):
        if key[h0] != h0:
            continue
        gate[0] = h0
        lp[0], rp[0] = (0.0, 0.0), (L[h0], 0.0)
        poly[0, 0], poly[0, 1] = (0.0, -1e4), (1.0, -1e4)
        poly[0, 2], poly[0, 3] = (1.0, 1e4), (0.0, 1e4)
        npoly[0] = 4
        d, state[0] = 0, -1
        while d >= 0:
            t = gate[d]
            if state[d] == -1:  # place the apex of the triangle behind the gate
                f = 3 * (t // 3)
                a, b = f + (t + 1) % 3, f + (t + 2) % 3  # right side, left side
                ex, ey = rp[d, 0] - lp[d, 0], rp[d, 1] - lp[d, 1]
                q = ex * ex + ey * ey
                s = (L[b] ** 2 - L[a] ** 2 + q) / (2 * q)
                k = math.sqrt(max(L[b] ** 2 / q - s * s, 0.0))
                ap[d, 0] = lp[d, 0] + s * ex - k * ey
                ap[d, 1] = lp[d, 1] + s * ey + k * ex
                state[d] = 0
            if state[d] == 2 or d + 1 > depth_cap - 1:
                d -= 1
                continue
            side = state[d]
            state[d] += 1
            f = 3 * (t // 3)
            g = twin[f + (t + 2) % 3] if side == 0 else twin[f + (t + 1) % 3]
            if key[g] < h0:
                continue
            e = d + 1
            if side == 0:
                lp[e], rp[e] = lp[d], ap[d]
            else:
                lp[e], rp[e] = ap[d], rp[d]
            if g == anti[h0]:  # the corridor closes up: glide reflection with a -> R', b -> L'
                # the linear part is the reflection that takes (1, 0) to (L' - R') / |L' - R'|
                phi = math.atan2(lp[e, 1] - rp[e, 1], lp[e, 0] - rp[e, 0]) / 2
                ux, uy = math.cos(phi), math.sin(phi)
                glide = ux * rp[e, 0] + uy * rp[e, 1]
                if glide < 0:
                    ux, uy, glide = -ux, -uy, -glide
                if glide > 1e-9:
                    mx, my = rp[e, 0] / 2, rp[e, 1] / 2
                    ok = glide <= bound + 1e-12
                    for i in range(e + 1):
                        if ux * (lp[i, 1] - my) - uy * (lp[i, 0] - mx) < -1e-9 or \
                                ux * (rp[i, 1] - my) - uy * (rp[i, 0] - mx) > 1e-9:
                            ok = False
                            break
                    if ok:
                        if found == cap:
                            return val, size, way, -1
                        val[found], size[found] = glide, e
                        for i in range(e):
                            way[found, i] = gate[i]
                        found += 1
                        if shrink >= 0 and glide * (1 + shrink) < bound:
                            bound = glide * (1 + shrink)
                continue
            if _gap(lp[0], rp[0], lp[e], rp[e]) > bound:
                continue
            # lines through all gates so far: f(L1) = u, f(R1) = u - 1, f(first apex) = t
            m = npoly[d]
            cx, cy = ap[0, 0], ap[0, 1]
            n1 = 0
            for i in range(m):
                tmp[i] = poly[d, i]
            for which in range(2):
                px, py = (lp[e, 0], lp[e, 1]) if which == 0 else (rp[e, 0], rp[e, 1])
                be = py / cy
                al = (px - be * cx) / L[h0]
                sg = 1.0 if which == 0 else -1.0
                n1 = _clip(tmp, m, sg * (1 - be), sg * be, -sg * al, poly[e])
                m = n1
                if m == 0:
                    break
                if which == 0:
                    for i in range(m):
                        tmp[i] = poly[e, i]
            if m == 0:
                continue
            npoly[e] = m
            gate[e] = g
            state[e] = -1
            d = e
    return val, size, way, found


def section_bound(X, faces, trials=400, seed=0):
    """Half the least perimeter of a random central plane section: an upper bound for D."""
    rng = np.random.default_rng(seed)
    E = np.array(sorted({(min(a, b), max(a, b)) for f in faces for a, b in zip(f, f[1:] + f[:1])}))
    best = math.inf
    for nrm in rng.normal(size=(trials, 3)):
        s = X @ nrm
        a, b = s[E[:, 0]], s[E[:, 1]]
        cut = a * b < 0
        p = X[E[cut, 0]] + (a / (a - b))[cut, None] * (X[E[cut, 1]] - X[E[cut, 0]])
        e1 = np.cross(nrm, [1.0, 0.3, 0.2])
        e2 = np.cross(nrm, e1) / np.linalg.norm(nrm)
        p = p[np.argsort(np.arctan2(p @ e2, p @ e1))]
        best = min(best, np.linalg.norm(p - np.roll(p, 1, 0), axis=1).sum() / 2)
    return best


def loops(X, faces=None, spread=0.0, bound=None, cap=4000):
    """(D, list of (length, corridor)) for all antipodal closed geodesics up to (1 + spread) D."""
    faces = hull_faces(X) if faces is None else faces
    org, twin, anti = mesh(faces, len(X))
    bound = section_bound(X, faces) if bound is None else bound
    depth = 60
    while True:
        val, size, way, k = _loops(X, org, twin, anti, bound * (1 + spread) + 1e-9, spread, cap,
                                   depth)
        if k >= 0:
            break
        cap *= 8
    assert k > 0, "no closed geodesic below the bound"
    val, size, way = val[:k], size[:k], way[:k]
    D = val.min()
    keep = np.flatnonzero(val <= D * (1 + spread) + 1e-9)
    keep = keep[np.argsort(val[keep])]
    return D, [(float(val[i]), way[i, :size[i]].copy()) for i in keep]


def ratio(X, faces=None):
    faces = hull_faces(X) if faces is None else faces
    D, L = loops(X, faces)
    return math.pi * area(X, mesh(faces, len(X))[0]) / (4 * D * D), D, L


def crossing_points(X, org, twin, anti, corridor):
    """Points where the closed geodesic of a corridor meets its edges, and the bary weights."""
    G = [int(h) for h in corridor] + [int(anti[corridor[0]])]
    end = lambda h: org[3 * (h // 3) + (h + 1) % 3]
    l0 = np.linalg.norm(X[end(G[0])] - X[org[G[0]]])
    P = [(np.zeros(2), np.array([l0, 0.0]))]
    for a, b in zip(G, G[1:]):
        lp, rp = P[-1]
        f = 3 * (a // 3)
        c = org[f + (a + 2) % 3]
        lb, la = np.linalg.norm(X[c] - X[org[a]]), np.linalg.norm(X[c] - X[end(a)])
        e = rp - lp
        q = e @ e
        s = (lb ** 2 - la ** 2 + q) / (2 * q)
        k = math.sqrt(max(lb ** 2 / q - s * s, 0))
        C = lp + s * e + k * np.array([-e[1], e[0]])
        P.append((lp, C) if twin[f + (a + 2) % 3] == b else (C, rp))
    L1, R1 = P[-1]
    phi = math.atan2(*(L1 - R1)[::-1]) / 2
    u = np.array([math.cos(phi), math.sin(phi)])
    if u @ R1 < 0:
        u = -u
    mid = R1 / 2
    f = lambda y: u[0] * (y[1] - mid[1]) - u[1] * (y[0] - mid[0])
    w = [f(l) / (f(l) - f(r)) for l, r in P]  # crossing = (1 - w) left + w right
    pts = [(1 - s) * X[org[h]] + s * X[end(h)] for s, h in zip(w, G)]
    return np.array(pts), w, G


# ---------------------------------------------------------------- classical solids
def signs(v):
    return {tuple(s * x for s, x in zip(sg, v)) for sg in itertools.product((1, -1), repeat=3)}


def perms(v, even=False):
    ps = [(0, 1, 2), (1, 2, 0), (2, 0, 1)] + ([] if even else [(0, 2, 1), (2, 1, 0), (1, 0, 2)])
    return {q for p in ps for q in signs([v[i] for i in p])}


def pair_up(pts):
    P = []
    for p in sorted(pts):
        p = np.array(p, float)
        if all(np.abs(p - q).max() > 1e-9 and np.abs(p + q).max() > 1e-9 for q in P):
            P.append(p)
    P = np.array(P)
    return np.vstack([P, -P])


def dual(X):
    faces = hull_faces(X)
    N = []
    for f in faces:
        n = np.cross(X[f[1]] - X[f[0]], X[f[2]] - X[f[0]])
        N.append(tuple(np.round(n / (n @ X[f[0]]), 12)))
    return pair_up(N)


def solids():
    s2, p, p2, p3 = math.sqrt(2), PHI, PHI ** 2, PHI ** 3
    A = {
        "octahedron": perms((1, 0, 0)),
        "cube": signs((1, 1, 1)),
        "icosahedron": perms((0, 1, p), True),
        "dodecahedron": signs((1, 1, 1)) | perms((0, 1 / p, p), True),
        "cuboctahedron": perms((1, 1, 0)),
        "truncated cube": perms((s2 - 1, 1, 1)),
        "truncated octahedron": perms((0, 1, 2)),
        "rhombicuboctahedron": perms((1, 1, 1 + s2)),
        "truncated cuboctahedron": perms((1, 1 + s2, 1 + 2 * s2)),
        "icosidodecahedron": perms((0, 0, p)) | perms((0.5, p / 2, p2 / 2), True),
        "truncated dodecahedron": perms((0, 1 / p, 2 + p), True) | perms((1 / p, p, 2 * p), True)
        | perms((p, 2, p + 1), True),
        "truncated icosahedron": perms((0, 1, 3 * p), True) | perms((1, 2 + p, 2 * p), True)
        | perms((p, 2, p3), True),
        "rhombicosidodecahedron": perms((1, 1, p3), True) | perms((p2, p, 2 * p), True)
        | perms((2 + p, 0, p2), True),
        "truncated icosidodecahedron": perms((1 / p, 1 / p, 3 + p), True)
        | perms((2 / p, p, 1 + 2 * p), True) | perms((1 / p, p2, 3 * p - 1), True)
        | perms((2 * p - 1, 2, 2 + p), True) | perms((p, 3, 2 * p), True),
    }
    S = {k: pair_up(v) for k, v in A.items()}
    for k, name in {
        "cuboctahedron": "rhombic dodecahedron", "truncated cube": "triakis octahedron",
        "truncated octahedron": "tetrakis hexahedron",
        "rhombicuboctahedron": "deltoidal icositetrahedron",
        "truncated cuboctahedron": "disdyakis dodecahedron",
        "icosidodecahedron": "rhombic triacontahedron",
        "truncated dodecahedron": "triakis icosahedron",
        "truncated icosahedron": "pentakis dodecahedron",
        "rhombicosidodecahedron": "deltoidal hexecontahedron",
        "truncated icosidodecahedron": "disdyakis triacontahedron",
    }.items():
        S[name] = dual(S[k])
    return S


def table():
    rows = []
    for name, X in solids().items():
        faces = hull_faces(X)
        rho, D, L = ratio(X, faces)
        A = area(X, mesh(faces, len(X))[0])
        rows.append(dict(solid=name, vertices=len(X), faces=len(faces), area=A, D=D, rho=rho,
                         loops=len(L)))
    return sorted(rows, key=lambda r: r["rho"])


if __name__ == "__main__":
    if sys.argv[1:] == ["table"]:
        T = table()
        for r in T:
            print(f"{r['solid']:30s} V {r['vertices']:4d} F {r['faces']:4d}  D {r['D']:.6f}  "
                  f"rho {r['rho']:.6f}  shortest loops {r['loops']}")
        OUT.mkdir(parents=True, exist_ok=True)
        (OUT / "solids.json").write_text(json.dumps(T, indent=1))
