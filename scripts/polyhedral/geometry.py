"""Geometry shared by the figures and the 3D models: cut domes, cube cells, the hemisphere."""
from __future__ import annotations

import itertools
import json
import math

import numpy as np

from domes import OUT, crossing_points, hull_faces, loops, mesh

# categorical colours of the dark theme, and a warm-to-cool set for surfaces
HUES = ["#338ced", "#e76624", "#00a888", "#d28e05", "#e24d8b", "#0aac23", "#9887ef", "#eb6263"]


def rgb(h):
    return np.array([int(h[i:i + 2], 16) for i in (1, 3, 5)]) / 255


def best_dome(V):
    P = np.array(json.loads((OUT / "best_domes.json").read_text())[str(V)]["points"])
    return np.vstack([P, -P])


def dome(X):
    """Cut the polyhedron along a shortest antipodal loop.

    Returns dict(points, half=[(polygon, face)], other=[...], rim=closed polyline, D, faces)."""
    faces = hull_faces(X)
    org, twin, anti = mesh(faces, len(X))
    tri_face = np.repeat(np.arange(len(faces)), [len(f) - 2 for f in faces])
    D, L = loops(X, faces, 1e-9)

    def margin(c):
        w = np.array(crossing_points(X, org, twin, anti, c)[1])
        return min(w.min(), 1 - w.max())
    c = max((c for _, c in L), key=margin)
    P, w, G = crossing_points(X, org, twin, anti, c)
    pts, cut, rim = [*X], {}, []
    for s in (1, -1):
        for p, h in zip(P[:-1], G[:-1]):
            h = h if s == 1 else int(anti[h])
            cut[h] = cut[int(twin[h])] = len(pts)
            rim.append(len(pts))
            pts.append(s * p)
    side, pieces = {}, {}
    for t in range(len(org) // 3):
        ring, breaks = [], []
        for h in range(3 * t, 3 * t + 3):
            ring.append(("v", int(org[h]), h))
            if h in cut:
                breaks.append(len(ring))
                ring.append(("c", cut[h], h))
        if not breaks:
            pieces[t] = [[r[1] for r in ring]]
        else:
            assert len(breaks) == 2, "loop meets a triangle more than once"
            a, b = breaks
            r = [q[1] for q in ring]
            pieces[t] = [r[a:b + 1], r[b:] + r[:a + 1]]
    # two pieces lie on the same side when they share a corner of the polyhedron
    piece = [(t, i) for t in pieces for i in range(len(pieces[t]))]
    at = {}
    for q in piece:
        for v in pieces[q[0]][q[1]]:
            if v < len(X):
                at.setdefault(v, []).append(q)
    side, stack = {piece[0]}, [piece[0]]
    while stack:
        q = stack.pop()
        for v in pieces[q[0]][q[1]]:
            for r in at.get(v, []):
                if r not in side:
                    side.add(r)
                    stack.append(r)
    half = [(pieces[t][i], int(tri_face[t])) for t, i in piece if (t, i) in side]
    other = [(pieces[t][i], int(tri_face[t])) for t, i in piece if (t, i) not in side]
    assert other, "the loop does not separate"
    return dict(points=np.array(pts), half=half, other=other, rim=rim, D=D, faces=faces)


def upright(d):
    """Rotation that puts the rim near z = 0 and the half dome above it."""
    R = d["points"][d["rim"]]
    n = np.linalg.svd(R)[2][2]
    c = np.mean([d["points"][p].mean(0) for p, _ in d["half"]], axis=0)
    n = n if n @ c > 0 else -n
    a = np.cross(n, [0.3, 1, 0.2])
    a /= np.linalg.norm(a)
    return np.array([a, np.cross(n, a), n])


# ---------------------------------------------------------------- the cube
def rim_to_cube(n, u):
    """Edge coordinates w_i = u_i - u_{i+1}, u_n = -u_0 (last axis)."""
    return u - np.concatenate([u[..., 1:], -u[..., :1]], -1)


def petrie(n):
    """The 2n corners of the Petrie polygon, the images of the anchors p_0, p_1, ..."""
    m = np.arange(2 * n)[:, None]
    q = (m - np.arange(n)) % (2 * n)
    return rim_to_cube(n, np.minimum(q, 2 * n - q) - n / 2)


def hemisphere(n, k=400):
    """Grid of the upper hemisphere: points and u_i = (n/pi)(d(., p_i) - pi/2)."""
    r, a = np.meshgrid(np.linspace(0, math.pi / 2, k), np.linspace(0, 2 * math.pi, 2 * k + 1),
                       indexing="ij")
    x = np.stack([np.sin(r) * np.cos(a), np.sin(r) * np.sin(a), np.cos(r)], -1)
    return x, sphere_u(n, x)


def sphere_u(n, x):
    t = np.arange(n) * math.pi / n
    A = np.stack([np.cos(t), np.sin(t), 0 * t])
    return (n / math.pi) * (np.arccos(np.clip(x @ A, -1, 1)) - math.pi / 2)


def load_weights(path):
    """(n, walls, W normalised by the certified constant)."""
    if str(path).endswith(".npz"):
        z = np.load(path)
        return int(z["n"]), z["walls2"] / 2, z["weights"] / (float(z["twoC"]) / 2)
    s = json.loads(open(path).read())
    B = len(s["walls2"]) - 1
    W = np.zeros((s["n"], B, B))
    for k, i, j, w in s["table"]:
        W[k, i, j] = w
    return s["n"], np.array(s["walls2"]) / 2, W


def density(n, walls, W, x, block=20000):
    """(omega / area form) at points of the round hemisphere, at most 1 for a certificate."""
    t = np.arange(n) * math.pi / n
    p = np.stack([np.cos(t), np.sin(t), 0 * t], 1)
    out = np.empty(len(x))
    iu, ju = np.triu_indices(n, 1)
    for s in range(0, len(x), block):
        y = x[s:s + block]
        c = np.clip(np.searchsorted(walls, sphere_u(n, y)) - 1, 0, len(walls) - 2)
        g = -(p[None] - (y @ p.T)[..., None] * y[:, None])
        g /= np.maximum(np.linalg.norm(g, axis=2), 1e-12)[..., None]
        e = np.cross(y, [0.12, 0.27, 0.95])
        e /= np.linalg.norm(e, axis=1)[:, None]
        f = np.cross(y, e)
        a, b = (g * e[:, None]).sum(2), (g * f[:, None]).sum(2)
        w = W[ju - iu, c[:, iu], c[:, ju]]
        out[s:s + block] = (w * (a[:, iu] * b[:, ju] - b[:, iu] * a[:, ju])).sum(1)
    return out


def cube_cells(n=3):
    """The pieces into which the walls u_i = half-odd distance cut the n-cube: {word: corners}."""
    from scipy.spatial import HalfspaceIntersection
    from scipy.optimize import linprog
    # u_0 = sum w / 2, u_{i+1} = u_i - w_i
    U = np.full((n, n), 0.5)
    for i in range(1, n):
        U[i:, i - 1] -= 1
    walls = [-n / 2] + [-n / 2 + a + 0.5 for a in range(n)] + [n / 2]
    cells = {}
    for c in itertools.product(range(n + 1), repeat=n):
        H = [np.r_[s * np.eye(n)[i], -1] for i in range(n) for s in (1, -1)]
        for i in range(n):
            H += [np.r_[U[i], -walls[c[i] + 1]], np.r_[-U[i], walls[c[i]]]]
        H = np.array(H)
        nr = np.linalg.norm(H[:, :-1], axis=1)
        r = linprog(np.r_[np.zeros(n), -1], np.c_[H[:, :-1], nr], -H[:, -1],
                    bounds=[(None, None)] * n + [(0, None)])
        if r.status == 0 and r.x[-1] > 1e-6:
            P = HalfspaceIntersection(H, r.x[:-1]).intersections
            cells[c] = np.unique(np.round(P, 9), axis=0)
    return cells


# ---------------------------------------------------------------- zonohedra
def spread_axes(n, seed=0, steps=4000):
    """n axes in space pushed apart."""
    x = np.random.default_rng(seed).normal(size=(n, 3))
    x /= np.linalg.norm(x, axis=1)[:, None]
    for k in range(steps):
        d = x[:, None] - np.vstack([x, -x])[None]
        q = (d ** 2).sum(2)
        q[np.arange(n), np.arange(n)] = np.inf
        q = np.maximum(q, 1e-3)
        f = (d / q[..., None] ** 1.5).sum(1)
        f -= (f * x).sum(1)[:, None] * x
        x += 0.2 / n * f / (1 + k / 400)
        x /= np.linalg.norm(x, axis=1)[:, None]
    return x


def zonohedron(g):
    """Rhombi (as corner arrays) of the zonohedron of the generators g, with generator pairs."""
    out = []
    for i, j in itertools.combinations(range(len(g)), 2):
        m = np.cross(g[i], g[j])
        s = np.sign(g @ m)
        s[[i, j]] = 0
        c = s @ g
        for t in (1, -1):
            q = [t * c + a * g[i] + b * g[j] for a, b in ((1, 1), (-1, 1), (-1, -1), (1, -1))]
            out.append((np.array(q), (i, j), t))
    return out
