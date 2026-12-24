"""A smooth genus-3 surface in space that carries the 24 heptagons of the Klein quartic.

Klein's map {3,7} with 24 vertices and 56 triangles is built from a tetrahedron: a triangular
prism at each corner and a square antiprism, twisted by 3/8 of a turn, along each edge.  The
script checks that this map has 168 rotations and 168 reflections and Petrie length 8, so it is
Klein's map.  The surface is then mapped harmonically (for the flat metric with 56 equilateral
triangles) to a smooth tube surface around the tetrahedron's edges, and every heptagon gets the
colour it has in the disc picture of tiling.py.

    python3 sculpture.py [n]       writes results/klein_quartic/sculpture.npz (n = 8 by default)
"""
import math
import sys

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import spsolve

from round_hole import OUT
from surface import PI, mul
from tiling import Tiling, generators

CORNER = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / math.sqrt(3)
EDGES = [(a, b) for a in range(4) for b in range(a + 1, 4)]
TUBE, BLEND = .33, .07


def klein_map(twist=1):
    """Vertices (corner a, gap c, 0 outside / 1 inside), triangles, and arm coordinates."""
    verts = [(a, c, h) for a in range(4) for c in range(4) if c != a for h in (0, 1)]
    num = {v: i for i, v in enumerate(verts)}
    faces, where = [], []
    for a in range(4):
        n = [c for c in range(4) if c != a]
        if np.cross(CORNER[n[1]] - CORNER[n[0]], CORNER[n[2]] - CORNER[n[0]]) @ CORNER[a] < 0:
            n = [n[0], n[2], n[1]]
        faces += [tuple(num[a, c, 0] for c in n), tuple(num[a, c, 1] for c in n[::-1])]
        where += [None, None]
    for a, b in EDGES:
        c, d = (x for x in range(4) if x not in (a, b))
        ends = [[num[e, c, 0], num[e, d, 0], num[e, d, 1], num[e, c, 1]] for e in (a, b)]
        det = np.linalg.det([CORNER[b] - CORNER[a], CORNER[d] - CORNER[c], CORNER[a] + CORNER[b]])
        t = twist if det > 0 else -1 - twist
        for i in range(4):
            for f in (((0, i), (0, i + 1), (1, i + t + 1)), ((0, i), (1, i + t + 1), (1, i + t))):
                f = f if det > 0 else f[::-1]
                faces.append(tuple(ends[e][j % 4] for e, j in f))
                where.append((a, b, c, {ends[e][j % 4]: (PI / 2 * j - PI / 4, e) for e, j in f}))
    return verts, faces, where


def half_edges(faces):
    he = {}
    for f in faces:
        for i in range(3):
            he[f[i], f[(i + 1) % 3]] = f[(i + 2) % 3]
    assert len(he) == 3 * len(faces) and all((b, a) in he for a, b in he)
    return he


def extend(he, hf, dart, image, flip=False):
    """The map isomorphism he -> hf that sends one directed edge to another, or None."""
    m, todo, seen = {dart[0]: image[0], dart[1]: image[1]}, [(dart, image)], {dart}
    while todo:
        (a, b), (p, q) = todo.pop()
        for (x, y), (u, v) in (((a, b), (p, q)), ((b, a), (q, p))):
            c, d = he[x, y], hf[v, u] if flip else hf[u, v]
            if m.setdefault(c, d) != d:
                return None
            for e, f in (((y, c), (v, d)), ((c, x), (d, u))):
                if e not in seen:
                    seen.add(e)
                    todo.append((e, f))
    return m


def map_facts(he):
    """(rotations, reflections, Petrie length)."""
    e0 = next(iter(he))
    sym = [sum(extend(he, he, e0, e, flip) is not None for e in he) for flip in (False, True)]
    (a, b), left, k = e0, True, 0
    while k == 0 or (a, b, left) != (*e0, True):
        a, b, left, k = b, he[(a, b) if left else (b, a)], not left, k + 1
    return sym[0], sym[1], k


def disc_map(tiling):
    """The same map from the group: neighbours of heptagon h(e) are h(e rho^j r3)."""
    r1, r2, r3 = generators()
    from surface import pgl27
    elems = pgl27()
    idx = {m: i for i, m in enumerate(elems)}

    def hep(m):
        return int(tiling.heptagon[idx[m]])
    he = {}
    for m, s in elems.items():
        if s > 0:
            he[hep(m), hep(mul(m, r3))] = hep(mul(mul(mul(m, r2), r1), r3))
    return he, hep((1, 0, 0, 1)), hep(r3)


# ------------------------------------------------------------------------------ the tube surface
def level(p):
    """Smooth-minimum distance to the six great arcs between the corners, minus the tube radius."""
    d = []
    for a, b in EDGES:
        m = (CORNER[a] + CORNER[b]) / np.linalg.norm(CORNER[a] + CORNER[b])
        t = (CORNER[b] - CORNER[a]) / np.linalg.norm(CORNER[b] - CORNER[a])
        half = np.arccos(m @ CORNER[a])
        x, y, z = p @ m, p @ t, p @ np.cross(m, t)
        s = np.clip(np.arctan2(y, x), -half, half)
        d.append(np.sqrt((x - np.cos(s)) ** 2 + (y - np.sin(s)) ** 2 + z ** 2 + 1e-12))
    d = np.array(d)
    return d.min(0) - BLEND * np.log(np.exp((d.min(0) - d) / BLEND).sum(0)) - TUBE


def gradient(p):
    return np.stack([(level(p + e) - level(p - e)) / 2e-4 for e in 1e-4 * np.eye(3)], 1)


def project(p, steps=3):
    for _ in range(steps):
        g = gradient(p)
        p = p - (level(p) / (g ** 2).sum(1))[:, None] * g
    return p


def place(verts, face, wt, arm):
    """First guess for the point with barycentric weights wt on a face."""
    if arm is None:
        out = 0
        for q, x in wt.items():
            a, c, h = verts[q]
            b, d = (y for y in range(4) if y not in (a, c))
            m = CORNER[b] + CORNER[d] - 2 * CORNER[a]
            m = m - (m @ CORNER[a]) * CORNER[a]
            m /= np.linalg.norm(m)
            out = out + x * (CORNER[a] * math.cos(.5) + m * math.sin(.5)) \
                * (1 + (1.2 - 2.4 * h) * TUBE)
        return out
    a, b, c, co = arm
    ph, v = (sum(x * co[q][i] for q, x in wt.items() if x) for i in (0, 1))
    m = (CORNER[a] + CORNER[b]) / np.linalg.norm(CORNER[a] + CORNER[b])
    t = (CORNER[b] - CORNER[a]) / np.linalg.norm(CORNER[b] - CORNER[a])
    n = np.cross(m, t)
    n *= np.sign(n @ CORNER[c])
    s = (2 * v - 1) * np.arccos(m @ CORNER[a]) * .55
    r = math.cos(s) * m + math.sin(s) * t
    return r + TUBE * (math.cos(ph) * r + math.sin(ph) * n)


def refine(verts, faces, where, n):
    """Cut every triangle along its medians into 6 right triangles, each into n^2 pieces."""
    key, pts, wts, tri, cell = {}, [], [], [], []
    for f, arm in zip(faces, where):
        def vid(w):
            k = tuple(sorted((q, round(x * 1e7)) for q, x in w.items() if x > 1e-9))
            if k not in key:
                key[k] = len(pts)
                pts.append(place(verts, f, w, arm))
                wts.append({q: x for q, x in w.items() if x > 1e-9})
            return key[k]
        for i in range(3):
            for sgn in (1, -1):
                v, o, r = f[i], f[(i + sgn) % 3], f[(i - sgn) % 3]

                def pt(a, b):
                    s, t = a / n, (b / a if a else 0)
                    return {v: 1 - s + s * ((1 - t) / 2 + t / 3), o: s * ((1 - t) / 2 + t / 3),
                            r: s * t / 3}
                g = [[vid(pt(a, b)) for b in range(a + 1)] for a in range(n + 1)]
                for a in range(n):
                    for b in range(a + 1):
                        new = [(g[a][b], g[a + 1][b], g[a + 1][b + 1])]
                        if b < a:
                            new.append((g[a][b], g[a + 1][b + 1], g[a][b + 1]))
                        tri += [t if sgn > 0 else t[::-1] for t in new]
                        cell += [v] * len(new)
    seams = []
    for f in faces:
        for i in range(3):
            v, o, r = f[i], f[(i + 1) % 3], f[(i - 1) % 3]
            seams.append([key[tuple(sorted((q, round(x * 1e7)) for q, x in
                                           ((v, .5 - t / 6), (o, .5 - t / 6), (r, t / 3))
                                           if x > 1e-9))] for t in np.arange(n + 1) / n])
    return key, np.array(pts), wts, np.array(tri), np.array(cell), np.array(seams)


def stiffness(wts, tri):
    """Cotangent weights for equilateral faces of side 1."""
    corner = np.array([[0, 0], [1, 0], [.5, math.sqrt(3) / 2]])
    i, j, w = [], [], []
    for t in tri:
        vs = sorted(set().union(*(wts[q] for q in t)))
        x = [sum(wts[q].get(v, 0) * corner[k] for k, v in enumerate(vs)) for q in t]
        for a in range(3):
            u, v = x[(a + 1) % 3] - x[a], x[(a + 2) % 3] - x[a]
            c = (u @ v) / abs(u[0] * v[1] - u[1] * v[0]) / 2
            p, q = t[(a + 1) % 3], t[(a + 2) % 3]
            i += [p, q]
            j += [q, p]
            w += [c, c]
    return sp.csr_matrix((w, (i, j)), shape=(len(wts),) * 2)


def relax(x, w, steps, tol=1e-5):
    d = np.asarray(w.sum(1)).ravel()[:, None]
    for _ in range(steps):
        y = project(w @ x / d, 1)
        change = np.abs(y - x).max()
        x = y
        if change < tol:
            break
    return project(x, 4)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    verts, faces, where = klein_map()
    he = half_edges(faces)
    facts = map_facts(he)
    print("rotations, reflections, Petrie length:", facts)
    assert facts == (168, 168, 8)
    old, x = None, None
    for m in (n // 2, n):
        key, first, wts, tri, cell, seams = refine(verts, faces, where, m)
        w = stiffness(wts, tri)
        if old is None:
            x = relax(project(first, 8), w, 4000)
        else:                                              # extend the coarse map harmonically
            y = np.zeros((len(wts), 3))
            known = np.zeros(len(wts), bool)
            for k, i in key.items():
                if k in old:
                    y[i], known[i] = x[old[k]], True
            lap = (sp.diags(np.asarray(w.sum(1)).ravel()) - w).tocsr()
            y[~known] = spsolve(lap[~known][:, ~known].tocsc(), -(lap[~known][:, known] @ y[known]))
            x = relax(project(y, 8), w, 600)
        old = key
    e = x[tri]
    nor = np.cross(e[:, 1] - e[:, 0], e[:, 2] - e[:, 0])
    print("folded triangles:", int(((nor * gradient(e.mean(1))).sum(1) <= 0).sum()), "of", len(tri))
    tiling = Tiling()
    hd, centre, first = disc_map(tiling)
    hole = 18                                              # the tile shown with the puncture
    start = next(e for e in he if e[0] == hole)
    iso = extend(he, hd, start, (centre, first))
    assert iso is not None and len(set(iso.values())) == 24
    np.savez_compressed(OUT / "sculpture.npz", x=x.astype(np.float32), tri=tri.astype(np.int32),
                        cell=cell.astype(np.int8), seams=seams.astype(np.int32), hole=hole,
                        heptagon=np.array([iso[v] for v in range(24)], np.int8))


if __name__ == "__main__":
    main()
